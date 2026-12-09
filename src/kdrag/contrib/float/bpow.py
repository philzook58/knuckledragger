"""
Powers of two with integer exponents, and the magnitude of a real number.

Boldo & Melquiond, *Computer Arithmetic and Formal Proofs*, §3.1.1 (`bpow`, `mag`), radix 2.
"""

import functools

import kdrag as kd
from kdrag import Theorem, define, prove
from kdrag.smt import (
    Abs,
    And,
    Eq,
    Exists,
    ForAll,
    Function,
    If,
    IntSort,
    Ints,
    Not,
    Or,
    RealSort,
    RealVal,
    Reals,
    ToInt,
)

e, f, k, n = Ints("e f k n")
x, y = Reals("x y")

# 2^e for any integer e. The recursion terminates: it moves e toward 0 from either side.
bpow = Function("bpow", IntSort(), RealSort())
bpow = define(
    "bpow", [e], If(e == 0, RealVal(1), If(e > 0, 2 * bpow(e - 1), bpow(e + 1) / 2))
)

bpow_zero = prove(bpow(0) == 1, by=[bpow.defn])
bpow_succ = prove(ForAll([e], bpow(e + 1) == 2 * bpow(e)), by=[bpow.defn])


@Theorem(ForAll([e], bpow(e) > 0))
def bpow_pos(l):
    e = l.fix()
    l.induct(e)
    l.auto(by=[bpow_succ])
    l.auto(by=[bpow_zero])
    l.auto(by=[bpow_succ])


@Theorem(ForAll([e, f], bpow(e + f) == bpow(e) * bpow(f)))
def bpow_add(l):
    e, f = l.fixes()
    l.induct(f)
    l.auto(by=[bpow_succ])
    l.auto(by=[bpow_zero])
    l.auto(by=[bpow_succ])


bpow_neg = prove(ForAll([e], bpow(-e) * bpow(e) == 1), by=[bpow_add, bpow_zero])


@Theorem(ForAll([n], n >= 0, bpow(n) >= n + 1))
def bpow_ge_succ(l):
    n = l.fix()
    l.induct(n)
    l.auto()
    l.auto(by=[bpow_zero])
    l.auto(by=[bpow_succ, bpow_pos])


@Theorem(ForAll([e, f], e < f, bpow(e) < bpow(f)))
def bpow_lt(l):
    e, f = l.fixes()
    l.intros()
    # bpow(f) = bpow(e) * bpow(f - e), and bpow(f - e) >= f - e + 1 >= 2
    l.have(bpow(f) == bpow(e) * bpow(f - e), by=[bpow_add(e, f - e)])
    l.auto(by=[bpow_ge_succ(f - e), bpow_pos(e)])


@functools.cache
def bpow_val(k: int) -> kd.Proof:
    """`bpow(k) == 2^k` for a concrete integer k, in about log2 |k| steps."""
    if k == 0:
        return bpow_zero
    elif k == 1:
        return prove(Eq(bpow(1), RealVal(2)), by=[bpow_succ(0), bpow_zero])
    elif k < 0:
        return prove(
            Eq(bpow(k), RealVal(f"1/{2**-k}")), by=[bpow_val(-k), bpow_neg(-k)]
        )
    h = k // 2
    return prove(
        Eq(bpow(k), RealVal(2**k)),
        by=[bpow_val(h), bpow_val(k - h), bpow_add(h, k - h)],
    )


bpow_le = prove(ForAll([e, f], e <= f, bpow(e) <= bpow(f)), by=[bpow_lt])
bpow_lt_iff = prove(
    ForAll([e, f], (bpow(e) < bpow(f)) == (e < f)), by=[bpow_lt, bpow_le]
)


# Archimedes, via floor: some natural number exceeds both x and 1/x.
@Theorem(ForAll([x], x > 0, Exists([k], And(k >= 0, x < k, 1 < k * x))))
def _exists_int_gt_inv(l):
    x = l.fix()
    l.intros()
    l.exists(ToInt(x) + ToInt(1 / x) + 1)
    l.auto()


@Theorem(
    ForAll(
        [x, n],
        n >= 0,
        bpow(-n) <= x,
        x < bpow(n),
        Exists([e], And(bpow(e - 1) <= x, x < bpow(e))),
    )
)
def _exists_slice_of_bounded(l):
    # x is fixed before inducting on n, so the induction hypothesis is ground in x
    x, n = l.fixes()
    l.induct(n)
    l.auto()
    # n = 0: bpow(0) <= x < bpow(0) is impossible
    l.auto(by=[bpow_zero])
    # n -> n + 1: x is in the top slice, the bottom slice, or the range of the hypothesis
    n = l.fix()
    l.intros()
    top, bot = x >= bpow(n), x < bpow(-n)
    l.cases(top, bot, Not(Or(top, bot)))
    with l.case(top):
        l.exists(n + 1)
        l.auto()
    with l.case(bot):
        l.exists(-n)
        l.auto(by=[bpow_succ(-(n + 1))])
    with l.case(Not(Or(top, bot))):
        l.auto()


@Theorem(ForAll([x], x != 0, Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e)))))
def exists_mag(l):
    """Every nonzero real lies in a slice [2^(e-1), 2^e). Flocq's `mag` record."""
    x = l.fix()
    l.intros()
    # pick n with bpow(-n) <= |x| < bpow(n), then find the slice inside that range
    n, _ = l.obtain(
        Exists([k], And(k >= 0, Abs(x) < k, 1 < k * Abs(x))),
        by=[_exists_int_gt_inv(Abs(x))],
    )
    l.have(bpow(-n) * bpow(n) == 1, by=[bpow_neg(n)])
    l.have(bpow(-n) <= Abs(x), by=[bpow_ge_succ(n), bpow_pos(n), bpow_pos(-n)])
    l.auto(by=[_exists_slice_of_bounded(Abs(x), n), bpow_ge_succ(n)])


# mag(x) is the e of `exists_mag`, chosen; it is unspecified at 0.
_mag_choice, _mag_choice_spec = kd.tactics.choose_fun(
    [x], Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e)))
)
mag = define("mag", [x], _mag_choice[0](x))
mag_spec = ForAll(
    [x], x != 0, And(bpow(mag(x) - 1) <= Abs(x), Abs(x) < bpow(mag(x)))
).fun(lambda x, goal: goal.by(mag.defn(x), _mag_choice_spec(x), exists_mag(x)))


@Theorem(ForAll([x, e], bpow(e - 1) <= Abs(x), Abs(x) < bpow(e), mag(x) == e))
def mag_unique(l):
    x, e = l.fixes()
    l.intros()
    l.have(x != 0, by=[bpow_pos(e - 1)])
    l.have(And(bpow(mag(x) - 1) <= Abs(x), Abs(x) < bpow(mag(x))), by=[mag_spec(x)])
    # a different slice would put |x| on both sides of a power of two
    l.auto(by=[bpow_le(e, mag(x) - 1), bpow_le(mag(x), e - 1)])
