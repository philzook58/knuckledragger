"""
Two's complement bit-vectors as integers.

Each lemma is a schema over the bit width, proved for each width it is used at.
z3's default solver handles `BV2Int` poorly (signed add at 16 bits times out), so the
bit-level facts go through z3's integer-blasting engine; the one nonlinear fact, the signed
product, is assembled from unsigned facts plus integer algebra.
"""

import functools

import kdrag as kd
import kdrag.smt as smt
from kdrag import prove
from kdrag.smt import (
    And,
    BitVecs,
    BV2Int,
    BVAddNoOverflow,
    BVAddNoUnderflow,
    Extract,
    ForAll,
    If,
    Implies,
    IntVal,
    Ints,
    Or,
    SignExt,
)


class IntBlastSolver(smt.Solver):
    """z3 with its integer-blasting bit-vector engine, switched on only during `check`."""

    def check(self, *assumptions):
        old = smt.get_param("sat.smt"), smt.get_param("smt.bv.solver")
        smt.set_param("sat.smt", True)
        smt.set_param("smt.bv.solver", 2)
        try:
            return super().check(*assumptions)
        finally:
            smt.set_param("sat.smt", old[0])
            smt.set_param("smt.bv.solver", int(old[1]))


def sint(x: smt.BitVecRef) -> smt.ArithRef:
    """The two's complement value of `x`."""
    return BV2Int(x, is_signed=True)


def uint(x: smt.BitVecRef) -> smt.ArithRef:
    """The unsigned value of `x`."""
    return BV2Int(x)


def msb(x: smt.BitVecRef) -> smt.ArithRef:
    """The sign bit of `x` as 0 or 1."""
    n = x.size()
    return If(Extract(n - 1, n - 1, x) == 1, IntVal(1), IntVal(0))


def _blast(thm: smt.BoolRef) -> kd.Proof:
    return prove(thm, solver=IntBlastSolver)


@functools.cache
def sint_range(n: int) -> kd.Proof:
    (a,) = BitVecs("a", n)
    return prove(ForAll([a], And(-(2 ** (n - 1)) <= sint(a), sint(a) < 2 ** (n - 1))))


@functools.cache
def sint_eq_uint(n: int) -> kd.Proof:
    """sint a = uint a - 2^n msb a, and the sign bit is set exactly on the upper half."""
    (a,) = BitVecs("a", n)
    return _blast(
        ForAll(
            [a],
            And(
                sint(a) == uint(a) - 2**n * msb(a),
                (msb(a) == 1) == (uint(a) >= 2 ** (n - 1)),
                0 <= uint(a),
                uint(a) < 2**n,
            ),
        )
    )


@functools.cache
def sint_sign_ext(n: int, k: int) -> kd.Proof:
    (a,) = BitVecs("a", n)
    return _blast(ForAll([a], sint(SignExt(k, a)) == sint(a)))


@functools.cache
def sint_add(n: int) -> kd.Proof:
    """Signed addition is exact when it does not overflow."""
    a, b = BitVecs("a b", n)
    return _blast(
        ForAll(
            [a, b],
            Implies(
                And(BVAddNoOverflow(a, b, True), BVAddNoUnderflow(a, b)),
                sint(a + b) == sint(a) + sint(b),
            ),
        )
    )


@functools.cache
def sint_ashr(n: int, k: int) -> kd.Proof:
    """Arithmetic shift right by k is floor division by 2^k."""
    (a,) = BitVecs("a", n)
    return _blast(ForAll([a], sint(a >> k) == sint(a) / 2**k))


@functools.cache
def sint_extract(n: int, m: int) -> kd.Proof:
    """Keeping the low m bits of an n-bit value keeps its value when it fits in m bits."""
    (a,) = BitVecs("a", n)
    low = Extract(m - 1, 0, a)
    return _blast(ForAll([a], Implies(SignExt(n - m, low) == a, sint(low) == sint(a))))


@functools.cache
def _smul_algebra(n: int) -> kd.Proof:
    """Integer core of the signed product: reduce the unsigned product of the sign extensions mod 4^n."""
    N = 2**n
    ua, ub, sa, sb, w, sw, mw = Ints("ua ub sa sb w sw mw")
    hyps = And(
        0 <= ua,
        ua < N,
        0 <= ub,
        ub < N,
        Or(sa == 0, sa == 1),
        Or(sb == 0, sb == 1),
        (sa == 1) == (ua >= N // 2),
        (sb == 1) == (ub >= N // 2),
        w == ((ua + (N * N - N) * sa) * (ub + (N * N - N) * sb)) % (N * N),
        sw == w - N * N * mw,
        Or(mw == 0, mw == 1),
        -(N * N) // 2 <= sw,
        sw < N * N // 2,
    )
    return prove(
        ForAll(
            [ua, ub, sa, sb, w, sw, mw],
            Implies(hyps, sw == (ua - N * sa) * (ub - N * sb)),
        )
    )


@functools.cache
def sint_mul_wide(n: int) -> kd.Proof:
    """The 2n-bit product of sign extensions is the exact product."""
    a, b = BitVecs("a b", n)
    w = SignExt(n, a) * SignExt(n, b)

    def worker(a, b, goal):
        w = SignExt(n, a) * SignExt(n, b)
        # unsigned facts about the sign extensions and their product, then the integer algebra
        return goal.by(
            _sext_uint(n)(a),
            _sext_uint(n)(b),
            _mul_uint(2 * n)(SignExt(n, a), SignExt(n, b)),
            sint_eq_uint(n)(a),
            sint_eq_uint(n)(b),
            sint_eq_uint(2 * n)(w),
            sint_range(2 * n)(w),
            _smul_algebra(n)(
                uint(a), uint(b), msb(a), msb(b), uint(w), sint(w), msb(w)
            ),
            solver=IntBlastSolver,
        )

    return ForAll([a, b], sint(w) == sint(a) * sint(b)).fun(worker)


@functools.cache
def _sext_uint(n: int) -> kd.Proof:
    (a,) = BitVecs("a", n)
    return _blast(ForAll([a], uint(SignExt(n, a)) == uint(a) + (4**n - 2**n) * msb(a)))


@functools.cache
def _mul_uint(n: int) -> kd.Proof:
    a, b = BitVecs("a b", n)
    return _blast(ForAll([a, b], uint(a * b) == (uint(a) * uint(b)) % 2**n))
