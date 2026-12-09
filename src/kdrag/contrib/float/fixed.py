"""
Bit-vector fixed-point numbers: an n-bit two's complement integer m read as m * 2^e.

The operations are those of the SMT-LIB fixed-point theory proposal (Baranowski, He, Lechner,
Nguyen, Rakamarić, IJCAR 2020) for signed formats: wrap-around addition, and multiplication
that truncates or rounds to nearest. Each is proved to be the exact operation, a rounding down,
or a rounding to nearest (`rnd`) in `FIX_format(e)`, as long as it does not overflow.
"""

import functools

import kdrag as kd
import kdrag.smt as smt
from kdrag import define, prove
from kdrag.smt import (
    And,
    BitVec,
    BitVecs,
    BitVecVal,
    BVAddNoOverflow,
    BVAddNoUnderflow,
    Extract,
    ForAll,
    Implies,
    Int,
    Ints,
    SignExt,
    ToInt,
    ToReal,
)
from kdrag.contrib.float.bpow import bpow, bpow_val
from kdrag.contrib.float.bv import (
    IntBlastSolver,
    sint,
    sint_add,
    sint_ashr,
    sint_extract,
    sint_mul_wide,
    sint_range,
)
from kdrag.contrib.float.fix import (
    FIX_format,
    fix_floor,
    mul_bpow_mem_fix,
    rnd_dn_pt_fix_floor,
    rnd_n_pt_fix_floor_half,
)
from kdrag.contrib.float.rnd import rnd_dn_pt, rnd_n_pt


@functools.cache
def fx_real(n: int) -> smt.FuncDeclRef:
    """The value of an n-bit fixed-point number v with exponent e: sint(v) * 2^e."""
    v, e = BitVec("v", n), Int("e")
    return define(f"fx{n}_real", [v, e], ToReal(sint(v)) * bpow(e))


def fx_mul_trunc(a: smt.BitVecRef, b: smt.BitVecRef, k: int) -> smt.BitVecRef:
    """
    Exact 2n-bit product, arithmetic shift right by k (round down), keep the low n bits.

    In Q15 (16 bits, k = 15), 0.5 * 0.75 = 0.375 and -0.5 * 0.75 = -0.375 are exact:
    >>> half, three_q = smt.BitVecVal(2**14, 16), smt.BitVecVal(3 * 2**13, 16)
    >>> smt.simplify(fx_mul_trunc(half, three_q, 15)).as_long() == 3 * 2**12
    True
    >>> smt.simplify(fx_mul_trunc(-half, three_q, 15)).as_signed_long() == -3 * 2**12
    True
    """
    n = a.size()
    return Extract(n - 1, 0, (SignExt(n, a) * SignExt(n, b)) >> k)


def fx_mul_round(a: smt.BitVecRef, b: smt.BitVecRef, k: int) -> smt.BitVecRef:
    """
    As `fx_mul_trunc`, but add half a unit before shifting (round to nearest, ties up).

    The smallest Q15 number squared is 2^-30: truncation gives 0, and so does rounding.
    >>> eps = smt.BitVecVal(1, 16)
    >>> smt.simplify(fx_mul_round(eps, eps, 15)).as_long()
    0
    >>> big = smt.BitVecVal(2**15 - 1, 16)  # 1 - 2^-15
    >>> smt.simplify(fx_mul_round(big, big, 15)).as_long() == 2**15 - 2
    True
    """
    n = a.size()
    w = SignExt(n, a) * SignExt(n, b) + BitVecVal(2 ** (k - 1), 2 * n)
    return Extract(n - 1, 0, w >> k)


def fits(s: smt.BitVecRef, n: int) -> smt.BoolRef:
    """The wide value s survives truncation to its low n bits."""
    return SignExt(s.size() - n, Extract(n - 1, 0, s)) == s


@functools.cache
def fx_real_mem_fix(n: int) -> kd.Proof:
    """Every fixed-point value lies in the fixed-point format of its exponent."""
    fx = fx_real(n)
    v, e = BitVec("v", n), Int("e")
    return ForAll([v, e], FIX_format(e)[fx(v, e)]).fun(
        lambda v, e, goal: goal.by(fx.defn(v, e), mul_bpow_mem_fix(e, sint(v)))
    )


_A, _B, _C, _e = Ints("A B C e")
_scale_add = prove(
    ForAll(
        [_A, _B, _C, _e],
        Implies(
            _C == _A + _B,
            ToReal(_C) * bpow(_e) == ToReal(_A) * bpow(_e) + ToReal(_B) * bpow(_e),
        ),
    )
)


@functools.cache
def fx_add_exact(n: int) -> kd.Proof:
    """Wrap-around addition is exact when it does not overflow."""
    fx = fx_real(n)
    a, b = BitVecs("a b", n)
    e = Int("e")
    return ForAll(
        [a, b, e],
        Implies(
            And(BVAddNoOverflow(a, b, True), BVAddNoUnderflow(a, b)),
            fx(a + b, e) == fx(a, e) + fx(b, e),
        ),
    ).fun(
        lambda a, b, e, goal: goal.by(
            sint_add(n)(a, b),
            _scale_add(sint(a), sint(b), sint(a + b), e),
            fx.defn(a + b, e),
            fx.defn(a, e),
            fx.defn(b, e),
        )
    )


@functools.cache
def _floor_scaled(k: int, half: bool) -> kd.Proof:
    """(A*B [+ 2^(k-1)]) div 2^k, read at exponent -k, is fix_floor(-k, (A 2^-k)(B 2^-k) [+ 2^(-k-1)])."""
    A, B, Q = Ints("A B Q")
    c = 2 ** (k - 1) if half else 0

    def num(A, B):
        return A * B + c if half else A * B

    def prod(A, B):
        P = ToReal(A) * bpow(-k) * (ToReal(B) * bpow(-k))
        return P + bpow(-k - 1) if half else P

    l = kd.Lemma(
        ForAll(
            [A, B, Q],
            Implies(
                Q == num(A, B) / 2**k, ToReal(Q) * bpow(-k) == fix_floor(-k, prod(A, B))
            ),
        )
    )
    A, B, Q = l.fixes()
    l.intros()
    # scaling the exact product back by 2^k gives (A*B + c) / 2^k, whose floor is Q
    l.have(
        smt.Eq(prod(A, B) * bpow(k), ToReal(num(A, B)) / 2**k),
        by=[bpow_val(k), bpow_val(-k), bpow_val(-k - 1)],
    )
    l.have(smt.Eq(Q, ToInt(ToReal(num(A, B)) / 2**k)), by=[])
    l.auto(by=[fix_floor.defn(-k, prod(A, B)), bpow_val(k)])
    return l.qed()


@functools.cache
def _rnd_of_div(k: int, half: bool) -> kd.Proof:
    """If Q = (A*B [+ 2^(k-1)]) div 2^k, then Q 2^-k rounds (A 2^-k)(B 2^-k) down [to nearest] in FIX(-k)."""
    A, B, Q = Ints("A B Q")

    def prod(A, B):
        return ToReal(A) * bpow(-k) * (ToReal(B) * bpow(-k))

    if half:
        hyp = Q == (A * B + 2 ** (k - 1)) / 2**k
        concl = rnd_n_pt(FIX_format(-k), prod(A, B), ToReal(Q) * bpow(-k))
        rnd = rnd_n_pt_fix_floor_half
    else:
        hyp = Q == (A * B) / 2**k
        concl = rnd_dn_pt(FIX_format(-k), prod(A, B), ToReal(Q) * bpow(-k))
        rnd = rnd_dn_pt_fix_floor
    return ForAll([A, B, Q], Implies(hyp, concl)).fun(
        lambda A, B, Q, goal: goal.by(
            _floor_scaled(k, half)(A, B, Q), rnd(-k, prod(A, B))
        )
    )


@functools.cache
def _sint_add_const(m: int, c: int) -> kd.Proof:
    (x,) = BitVecs("x", m)
    return prove(
        ForAll([x], Implies(sint(x) < 2 ** (m - 1) - c, sint(x + c) == sint(x) + c)),
        solver=IntBlastSolver,
    )


@functools.cache
def _mul_bound(n: int) -> kd.Proof:
    A, B = Ints("A B")
    rng = And(
        -(2 ** (n - 1)) <= A, A < 2 ** (n - 1), -(2 ** (n - 1)) <= B, B < 2 ** (n - 1)
    )
    return prove(ForAll([A, B], Implies(rng, A * B <= 4 ** (n - 1))))


@functools.cache
def rnd_dn_pt_fx_mul_trunc(n: int, k: int) -> kd.Proof:
    """A truncating fixed-point multiply rounds the exact product down."""
    fx = fx_real(n)
    a, b = BitVecs("a b", n)
    w = SignExt(n, a) * SignExt(n, b)

    def worker(a, b, goal):
        w = SignExt(n, a) * SignExt(n, b)
        r = fx_mul_trunc(a, b, k)
        q = (sint(a) * sint(b)) / 2**k
        # the bits compute (sint a * sint b) div 2^k ...
        bits = prove(
            Implies(fits(w >> k, n), sint(r) == q),
            by=[
                sint_extract(2 * n, n)(w >> k),
                sint_ashr(2 * n, k)(w),
                sint_mul_wide(n)(a, b),
            ],
            solver=IntBlastSolver,
        )
        # ... which rounds the exact product down; unfolding fx exposes exactly that statement
        l = kd.Lemma(goal)
        l.unfold(fx)
        l.auto(
            by=[bits, _rnd_of_div(k, False)(sint(a), sint(b), sint(r))],
            solver=IntBlastSolver,
        )
        return l.qed()

    return ForAll(
        [a, b],
        Implies(
            fits(w >> k, n),
            rnd_dn_pt(
                FIX_format(-k), fx(a, -k) * fx(b, -k), fx(fx_mul_trunc(a, b, k), -k)
            ),
        ),
    ).fun(worker)


@functools.cache
def rnd_n_pt_fx_mul_round(n: int, k: int) -> kd.Proof:
    """A rounding fixed-point multiply rounds the exact product to nearest."""
    assert k >= 1
    fx = fx_real(n)
    a, b = BitVecs("a b", n)
    half = BitVecVal(2 ** (k - 1), 2 * n)
    w = SignExt(n, a) * SignExt(n, b) + half

    def worker(a, b, goal):
        w0 = SignExt(n, a) * SignExt(n, b)
        w = w0 + half
        r = fx_mul_round(a, b, k)
        q = (sint(a) * sint(b) + 2 ** (k - 1)) / 2**k
        # the 2n-bit product is exact and at most 4^(n-1), so adding half a unit cannot overflow
        bound = prove(
            sint(a) * sint(b) <= 4 ** (n - 1),
            by=[_mul_bound(n)(sint(a), sint(b)), sint_range(n)(a), sint_range(n)(b)],
        )
        bits = prove(
            Implies(fits(w >> k, n), sint(r) == q),
            by=[
                bound,
                sint_mul_wide(n)(a, b),
                _sint_add_const(2 * n, 2 ** (k - 1))(w0),
                sint_extract(2 * n, n)(w >> k),
                sint_ashr(2 * n, k)(w),
            ],
            solver=IntBlastSolver,
        )
        l = kd.Lemma(goal)
        l.unfold(fx)
        l.auto(
            by=[bits, _rnd_of_div(k, True)(sint(a), sint(b), sint(r))],
            solver=IntBlastSolver,
        )
        return l.qed()

    return ForAll(
        [a, b],
        Implies(
            fits(w >> k, n),
            rnd_n_pt(
                FIX_format(-k), fx(a, -k) * fx(b, -k), fx(fx_mul_round(a, b, k), -k)
            ),
        ),
    ).fun(worker)
