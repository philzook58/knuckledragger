"""
Fixed-point formats: the reals m * 2^e for a fixed exponent e.

Boldo & Melquiond, *Computer Arithmetic and Formal Proofs*, §3.1.2.3 (`FIX_format`) and the
FIX case of §3.2.2: rounding to a fixed-point format is the floor of the scaled number.
"""

from kdrag import Theorem, define, prove
from kdrag.smt import Abs, And, Exists, ForAll, Ints, Lambda, Or, Reals, ToInt, ToReal
from kdrag.contrib.float.bpow import bpow, bpow_neg, bpow_pos, bpow_succ
from kdrag.contrib.float.rnd import (
    F,
    rnd_dn_pt,
    rnd_dn_pt_unique,
    rnd_n_pt,
    rnd_n_pt_of_dn,
    rnd_n_pt_of_up,
    rnd_up_pt,
)

e, m, i, j = Ints("e m i j")
x, y, d, f, s, t = Reals("x y d f s t")

FIX_format = define(
    "FIX_format", [e], Lambda([x], Exists([m], x == ToReal(m) * bpow(e)))
)
fix_floor = define("fix_floor", [e, x], ToReal(ToInt(x * bpow(-e))) * bpow(e))

mul_bpow_mem_fix = prove(
    ForAll([e, m], FIX_format(e)[ToReal(m) * bpow(e)]), by=[FIX_format.defn]
)


@Theorem(ForAll([e, x], And(x * bpow(-e) * bpow(e) == x, bpow(e) > 0)))
def _scale(l):
    e, x = l.fixes()
    l.auto(by=[bpow_neg(e), bpow_pos(e)])


@Theorem(
    ForAll(
        [m, t, s], s > 0, ToReal(m) * s <= t * s, ToReal(m) * s <= ToReal(ToInt(t)) * s
    )
)
def _le_floor_mul(l):
    """m * s <= t * s gives m <= t, so m <= floor(t), so m * s <= floor(t) * s."""
    m, t, s = l.fixes()
    l.intros()
    l.have(ToReal(m) <= t, by=[])
    l.have(m <= ToInt(t), by=[])
    l.auto()


@Theorem(ForAll([e, x], rnd_dn_pt(FIX_format(e), x, fix_floor(e, x))))
def rnd_dn_pt_fix_floor(l):
    """Rounding down to FIX(e) is floor(x / 2^e) * 2^e."""
    e, x = l.fixes()
    l.unfold(rnd_dn_pt, FIX_format, fix_floor)
    l.have(And(x * bpow(-e) * bpow(e) == x, bpow(e) > 0), by=[_scale(e, x)])
    t = x * bpow(-e)
    l.split()
    l.exists(ToInt(t))
    l.auto()
    l.auto()
    # any m * 2^e <= x = t * 2^e is <= floor(t) * 2^e
    _g = l.fix()
    l.intros()
    m, _ = l.obtain(1)
    l.auto(by=[_le_floor_mul(m, t, bpow(e))])


@Theorem(ForAll([e, x], rnd_up_pt(FIX_format(e), x, -fix_floor(e, -x))))
def rnd_up_pt_fix_floor(l):
    """Rounding up to FIX(e) is -floor(-x / 2^e) * 2^e, i.e. the ceiling."""
    e, x = l.fixes()
    l.unfold(rnd_up_pt, FIX_format, fix_floor)
    l.have(And(-x * bpow(-e) * bpow(e) == -x, bpow(e) > 0), by=[_scale(e, -x)])
    t = -x * bpow(-e)
    l.split()
    l.exists(-ToInt(t))
    l.auto()
    l.auto()
    # any m * 2^e >= x has -m * 2^e <= -x = t * 2^e, so -m <= floor(t)
    _g = l.fix()
    l.intros()
    m, _ = l.obtain(1)
    l.auto(by=[_le_floor_mul(-m, t, bpow(e))])


@Theorem(
    ForAll([e, x, f], rnd_dn_pt(FIX_format(e), x, f), And(x - bpow(e) < f, f <= x))
)
def rnd_dn_pt_fix_error(l):
    """Rounding down to FIX(e) loses less than one unit 2^e."""
    e, x, f = l.fixes()
    l.intros()
    # f is the floor rounding, which is within 2^e of x
    l.have(
        f == fix_floor(e, x),
        by=[
            rnd_dn_pt_unique(FIX_format(e), x, f, fix_floor(e, x)),
            rnd_dn_pt_fix_floor(e, x),
        ],
    )
    l.have(And(x * bpow(-e) * bpow(e) == x, bpow(e) > 0), by=[_scale(e, x)])
    l.auto(by=[fix_floor.defn(e, x)])


@Theorem(ForAll([e, x, f], rnd_n_pt(FIX_format(e), x, f), Abs(f - x) <= bpow(e - 1)))
def rnd_n_pt_fix_error(l):
    """Rounding to nearest in FIX(e) loses at most half a unit."""
    e, x, f = l.fixes()
    h = l.intro()
    # the floor d and d + 2^e are both in the format and straddle x
    d = fix_floor(e, x)
    l.have(FIX_format(e)[d], by=[rnd_dn_pt_fix_floor(e, x), rnd_dn_pt.defn])
    n = ToInt(x * bpow(-e))
    l.have(
        FIX_format(e)[d + bpow(e)],
        by=[fix_floor.defn(e, x), mul_bpow_mem_fix(e, n + 1)],
    )
    l.have(
        And(x - bpow(e) < d, d <= x),
        by=[rnd_dn_pt_fix_error(e, x, d), rnd_dn_pt_fix_floor(e, x)],
    )
    # f is at least as close as either of them, and they are 2^e apart
    l.unfold(rnd_n_pt, at=h)
    l.auto(by=[bpow_succ(e - 1)])


@Theorem(ForAll([e, x], Exists([f], rnd_n_pt(FIX_format(e), x, f))))
def exists_rnd_n_pt_fix(l):
    """Every real has a nearest point in FIX(e): the closer of its floor and ceiling."""
    e, x = l.fixes()
    d, u = fix_floor(e, x), -fix_floor(e, -x)
    dn, up = rnd_dn_pt_fix_floor(e, x), rnd_up_pt_fix_floor(e, x)
    l.cases(x - d <= u - x, u - x <= x - d)
    with l.case(x - d <= u - x):
        l.exists(d)
        l.auto(by=[rnd_n_pt_of_dn(FIX_format(e), x, d, u), dn, up])
    with l.case(u - x <= x - d):
        l.exists(u)
        l.auto(by=[rnd_n_pt_of_up(FIX_format(e), x, d, u), dn, up])


@Theorem(ForAll([i, j, s], s > 0, Or(i == j, Abs(ToReal(j) * s - ToReal(i) * s) >= s)))
def _fix_sep(l):
    """Distinct multiples of s are at least s apart."""
    i, j, s = l.fixes()
    l.intros()
    l.cases(j < i, j == i, j > i)
    with l.case(j < i):
        l.have(ToReal(i) - ToReal(j) >= 1, by=[])
        l.auto()
    with l.case(j == i):
        l.auto()
    with l.case(j > i):
        l.have(ToReal(j) - ToReal(i) >= 1, by=[])
        l.auto()


@Theorem(ForAll([e, x], rnd_n_pt(FIX_format(e), x, fix_floor(e, x + bpow(e - 1)))))
def rnd_n_pt_fix_floor_half(l):
    """Adding half a unit and rounding down rounds to nearest (ties upward)."""
    e, x = l.fixes()
    h = bpow(e - 1)
    r = fix_floor(e, x + h)
    l.unfold(rnd_n_pt)
    l.split()
    l.auto(by=[rnd_dn_pt_fix_floor(e, x + h), rnd_dn_pt.defn])
    # r is within half a unit of x, and any other point of the format is a full unit from r
    g = l.fix()
    l.intro()
    l.have(
        And(x + h - bpow(e) < r, r <= x + h),
        by=[rnd_dn_pt_fix_error(e, x + h, r), rnd_dn_pt_fix_floor(e, x + h)],
    )
    l.have(bpow(e) == 2 * h, by=[bpow_succ(e - 1)])
    j, _ = l.obtain(Exists([m], g == ToReal(m) * bpow(e)), by=[FIX_format.defn(e)])
    k = ToInt((x + h) * bpow(-e))
    l.have(r == ToReal(k) * bpow(e), by=[fix_floor.defn(e, x + h)])
    l.auto(by=[_fix_sep(k, j, bpow(e)), bpow_pos(e)])


@Theorem(ForAll([e, x], FIX_format(e + 1)[x], FIX_format(e)[x]))
def fix_format_pred(l):
    """m * 2^(e+1) = (2m) * 2^e."""
    e, x = l.fixes()
    l.intros()
    k, _ = l.obtain(
        Exists([m], x == ToReal(m) * bpow(e + 1)), by=[FIX_format.defn(e + 1)]
    )
    l.auto(by=[mul_bpow_mem_fix(e, 2 * k), bpow_succ(e)])


@Theorem(ForAll([j, e, x], j >= 0, FIX_format(e + j)[x], FIX_format(e)[x]))
def fix_format_mono(l):
    """A coarser fixed-point format is contained in a finer one."""
    j, e, x = l.fixes()
    l.induct(j)
    l.auto()
    l.auto()
    j = l.fix()
    l.auto(by=[fix_format_pred(e + j, x)])


@Theorem(ForAll([e, x], FIX_format(e)[x], FIX_format(e)[-x]))
def fix_format_neg(l):
    e, x = l.fixes()
    l.intros()
    k, _ = l.obtain(Exists([m], x == ToReal(m) * bpow(e)), by=[FIX_format.defn(e)])
    l.auto(by=[mul_bpow_mem_fix(e, -k)])


@Theorem(ForAll([e, x, y], FIX_format(e)[x], FIX_format(e)[y], x < y, x + bpow(e) <= y))
def fix_succ_le(l):
    """Consecutive points of FIX(e) are 2^e apart."""
    e, x, y = l.fixes()
    l.intros()
    i_, _ = l.obtain(Exists([m], x == ToReal(m) * bpow(e)), by=[FIX_format.defn(e)])
    j_, _ = l.obtain(Exists([m], y == ToReal(m) * bpow(e)), by=[FIX_format.defn(e)])
    l.have(i_ < j_, by=[bpow_pos(e)])
    l.auto(by=[_le_floor_mul(i_ + 1, ToReal(j_), bpow(e)), bpow_pos(e)])


@Theorem(
    ForAll(
        [F, e, x, d, f],
        F[d],
        F[d + bpow(e)],
        d <= x,
        x < d + bpow(e),
        rnd_n_pt(F, x, f),
        Abs(f - x) <= bpow(e - 1),
    )
)
def rnd_n_pt_error_of_straddle(l):
    """In any format, a nearest point is within half of a gap 2^e that brackets x."""
    F_, e, x, d, f = l.fixes()
    l.intros()
    l.auto(by=[rnd_n_pt.defn(F_, x, f), bpow_succ(e - 1)])


@Theorem(
    ForAll(
        [e, x, y],
        FIX_format(e)[y],
        Abs(x) < y,
        And(
            -y <= fix_floor(e, x),
            fix_floor(e, x) + bpow(e) <= y,
            fix_floor(e, x) <= x,
            x < fix_floor(e, x) + bpow(e),
        ),
    )
)
def fix_floor_straddle(l):
    """Inside a symmetric range (-y, y) with y in FIX(e), floor and floor + 2^e stay within [-y, y] and bracket x."""
    e, x, y = l.fixes()
    l.intros()
    d = fix_floor(e, x)
    l.have(
        And(x - bpow(e) < d, d <= x),
        by=[rnd_dn_pt_fix_error(e, x, d), rnd_dn_pt_fix_floor(e, x)],
    )
    # -y is a point of the format below x, so the floor is at least -y
    l.have(FIX_format(e)[-y], by=[fix_format_neg(e, y)])
    l.have(-y <= d, by=[rnd_dn_pt_fix_floor(e, x), rnd_dn_pt.defn(FIX_format(e), x, d)])
    # d < y are both in the format, so d + 2^e <= y
    l.have(FIX_format(e)[d], by=[rnd_dn_pt_fix_floor(e, x), rnd_dn_pt.defn])
    l.auto(by=[fix_succ_le(e, d, y)])


@Theorem(ForAll([e, x, y], FIX_format(e)[x], FIX_format(e)[y], FIX_format(e)[x - y]))
def fix_format_sub(l):
    e, x, y = l.fixes()
    l.intros()
    i_, _ = l.obtain(Exists([m], x == ToReal(m) * bpow(e)), by=[FIX_format.defn(e)])
    j_, _ = l.obtain(Exists([m], y == ToReal(m) * bpow(e)), by=[FIX_format.defn(e)])
    l.auto(by=[mul_bpow_mem_fix(e, i_ - j_)])
