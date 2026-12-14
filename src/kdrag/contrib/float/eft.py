"""
Exact additions and the error-free transformation Fast2Sum in FLT formats.

Boldo & Melquiond, *Computer Arithmetic and Formal Proofs*, §5.1: Sterbenz is `flt.sterbenz`;
here are exact addition near zero (Lemmas 5.4, 5.5), representability of the rounding error of
an addition (Flocq `plus_error`), and Fast2Sum (Theorem 5.6).

Rounding to nearest is the relation `rnd_n_pt`, so the results hold for any tie-breaking,
and each operation of an algorithm may break ties its own way.
"""

from kdrag import Theorem
from kdrag.smt import (
    Abs,
    And,
    Exists,
    ForAll,
    If,
    Ints,
    Not,
    Or,
    RealVal,
    Reals,
    ToReal,
)
from kdrag.contrib.float.bpow import (
    bpow,
    bpow_add,
    bpow_ge_succ,
    bpow_le,
    bpow_neg,
    bpow_pos,
    bpow_succ,
    exists_mag,
)
from kdrag.contrib.float.fix import (
    FIX_format,
    fix_floor,
    fix_format_mono,
    fix_format_neg,
    fix_format_sub,
    fix_succ_le,
    mul_bpow_mem_fix,
    rnd_dn_pt_fix_floor,
)
from kdrag.contrib.float.flt import (
    FLT_format,
    FLX_format,
    flx_of_flt,
    rnd_dn_pt_flx,
    rnd_n_pt_flx_error,
    rnd_up_pt_flx,
    cexp,
    flt_mem,
    flt_neg,
    flt_of_fix,
    rnd_dn_pt_flt,
    rnd_up_pt_flt,
    sterbenz,
)
from kdrag.contrib.float.rnd import (
    rnd_dn_pt,
    rnd_dn_pt_unique,
    rnd_n_pt,
    rnd_n_pt_dn_or_up,
    rnd_n_pt_ge_of_mem,
    rnd_n_pt_idempotent,
    rnd_n_pt_le_of_mem,
    rnd_n_pt_neg,
    rnd_up_pt_unique,
)

p, emin, c, e, m = Ints("p emin c e m")
x, y, f, rh, t, re = Reals("x y f rh t re")


def _flt_witness(p, emin, x):
    return Exists(
        [m, e], And(x == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p), emin <= e)
    )


@Theorem(ForAll([p, emin, x], FLT_format(p, emin)[x], FIX_format(emin)[x]))
def fix_of_flt(l):
    """Every FLT number is a multiple of 2^emin."""
    p, emin, x = l.fixes()
    l.intros()
    (m_, e_), _ = l.obtain(_flt_witness(p, emin, x), by=[FLT_format.defn(p, emin)])
    l.auto(by=[mul_bpow_mem_fix(e_, m_), fix_format_mono(e_ - emin, emin, x)])


@Theorem(
    ForAll(
        [p, emin, x, y],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        Abs(x + y) <= bpow(p + emin),
        FLT_format(p, emin)[x + y],
    )
)
def flt_add_small(l):
    """Lemma 5.5 (`FLT_format_plus_small`): a sum below 2^(p+emin) is representable."""
    p, emin, x, y = l.fixes()
    l.intros()
    l.have(
        FIX_format(emin)[x + y],
        by=[
            fix_of_flt(p, emin, x),
            fix_of_flt(p, emin, y),
            fix_format_neg(emin, y),
            fix_format_sub(emin, x, -y),
        ],
    )
    l.auto(by=[flt_of_fix(p, emin, emin, x + y)])


@Theorem(
    ForAll(
        [p, emin, x, y],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        rnd_n_pt(FLT_format(p, emin), x + y, RealVal(0)),
        x + y == 0,
    )
)
def rnd_n_pt_add_eq_zero(l):
    """Lemma 5.4 (`round_plus_eq_zero`): a sum of FLT numbers that rounds to 0 is 0."""
    p, emin, x, y = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    s = x + y
    l.have(
        FIX_format(emin)[s],
        by=[
            fix_of_flt(p, emin, x),
            fix_of_flt(p, emin, y),
            fix_format_neg(emin, y),
            fix_format_sub(emin, x, -y),
        ],
    )
    # a nonzero multiple of 2^emin is at least 2^emin away from 0, and ±2^emin is closer to it than 0
    z = RealVal(0)
    l.have(FIX_format(emin)[z], by=[mul_bpow_mem_fix(emin, 0)])
    l.have(bpow(p) >= 2, by=[bpow_ge_succ(p)])
    l.have(
        And(F[bpow(emin)], F[-bpow(emin)]),
        by=[flt_mem(p, emin, 1, emin), flt_mem(p, emin, -1, emin)],
    )
    l.auto(
        by=[
            fix_succ_le(emin, z, s),
            fix_succ_le(emin, s, z),
            rnd_n_pt.defn(F, s, z),
            bpow_pos(emin),
        ]
    )


@Theorem(
    ForAll(
        [p, emin, c, x, f],
        p >= 1,
        emin <= c,
        FIX_format(c)[x],
        rnd_n_pt(FLT_format(p, emin), x, f),
        FIX_format(c)[f],
    )
)
def rnd_n_pt_flt_mem_fix(l):
    """Rounding a multiple of 2^c (c >= emin) to nearest in FLT gives a multiple of 2^c."""
    p, emin, c, x, f = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        # 0 is in FLT, so it rounds to itself
        l.have(F[x], by=[flt_mem(p, emin, 0, emin), bpow_pos(p)])
        l.auto(by=[rnd_n_pt_idempotent(F, x, f)])
    with l.case(x != 0):
        E_, _ = l.obtain(
            Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e))),
            by=[exists_mag(x)],
        )
        c1 = cexp(p, emin, E_)
        l.cases(c1 <= c, c1 > c)
        with l.case(c1 <= c):
            # x is already representable: a multiple of 2^c1 below 2^(c1 + p)
            l.have(FIX_format(c1)[x], by=[fix_format_mono(c - c1, c1, x)])
            l.have(F[x], by=[flt_of_fix(p, emin, c1, x), bpow_le(E_, c1 + p)])
            l.auto(by=[rnd_n_pt_idempotent(F, x, f)])
        with l.case(c1 > c):
            # f is the FLT floor or ceiling of x, both multiples of 2^c1, hence of 2^c
            d, u = fix_floor(c1, x), -fix_floor(c1, -x)
            l.have(
                Or(f == d, f == u),
                by=[
                    rnd_n_pt_dn_or_up(F, x, f),
                    rnd_dn_pt_flt(p, emin, x, E_),
                    rnd_up_pt_flt(p, emin, x, E_),
                    rnd_dn_pt_unique(F, x, f, d),
                    rnd_up_pt_unique(F, x, f, u),
                ],
            )
            l.have(
                And(FIX_format(c1)[d], FIX_format(c1)[u]),
                by=[
                    rnd_dn_pt_fix_floor(c1, x),
                    rnd_dn_pt_fix_floor(c1, -x),
                    rnd_dn_pt.defn(FIX_format(c1), x, d),
                    rnd_dn_pt.defn(FIX_format(c1), -x, fix_floor(c1, -x)),
                    fix_format_neg(c1, fix_floor(c1, -x)),
                ],
            )
            l.auto(by=[fix_format_mono(c1 - c, c, d), fix_format_mono(c1 - c, c, u)])


@Theorem(
    ForAll(
        [p, emin, x, y, f],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        rnd_n_pt(FLT_format(p, emin), x + y, f),
        FLT_format(p, emin)[x + y - f],
    )
)
def plus_error(l):
    """The rounding error of a nearest addition is representable (Flocq `plus_error`)."""
    p, emin, x, y, f = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    (mx, ex), _ = l.obtain(_flt_witness(p, emin, x), by=[FLT_format.defn(p, emin)])
    (my, ey), _ = l.obtain(_flt_witness(p, emin, y), by=[FLT_format.defn(p, emin)])
    c0 = If(ex <= ey, ex, ey)
    # x, y, x + y, and the rounded sum f are all multiples of 2^c0, so the error is too
    l.have(
        FIX_format(c0)[x],
        by=[mul_bpow_mem_fix(ex, mx), fix_format_mono(ex - c0, c0, x)],
    )
    l.have(
        FIX_format(c0)[y],
        by=[mul_bpow_mem_fix(ey, my), fix_format_mono(ey - c0, c0, y)],
    )
    l.have(FIX_format(c0)[x + y], by=[fix_format_neg(c0, y), fix_format_sub(c0, x, -y)])
    l.have(FIX_format(c0)[f], by=[rnd_n_pt_flt_mem_fix(p, emin, c0, x + y, f)])
    l.have(FIX_format(c0)[x + y - f], by=[fix_format_sub(c0, x + y, f)])
    # f is at least as close as x and as y, so |error| <= min(|x|, |y|) < 2^(c0 + p)
    l.have(Abs(x + y - f) <= Abs(x), by=[rnd_n_pt.defn(F, x + y, f)])
    l.have(Abs(x + y - f) <= Abs(y), by=[rnd_n_pt.defn(F, x + y, f)])
    l.have(Abs(x) < bpow(ex + p), by=[bpow_add(ex, p), bpow_pos(ex)])
    l.have(Abs(y) < bpow(ey + p), by=[bpow_add(ey, p), bpow_pos(ey)])
    l.have(Abs(x + y - f) <= bpow(c0 + p), by=[])
    l.auto(by=[flt_of_fix(p, emin, c0, x + y - f)])


@Theorem(
    ForAll(
        [p, emin, x],
        p >= 1,
        FLT_format(p, emin)[x],
        And(
            FLT_format(p, emin)[2 * x],
            Or(FLT_format(p, emin)[x / 2], Abs(x) < bpow(p + emin)),
        ),
    )
)
def flt_double_half(l):
    """2x is representable, and so is x/2 unless x is in the lowest binade (exponent emin)."""
    p, emin, x = l.fixes()
    l.intros()
    (m_, e_), _ = l.obtain(_flt_witness(p, emin, x), by=[FLT_format.defn(p, emin)])
    # 2x = m 2^(e+1); x/2 = m 2^(e-1) if e > emin, else x = m 2^emin < 2^(p + emin)
    l.have(FLT_format(p, emin)[2 * x], by=[flt_mem(p, emin, m_, e_ + 1), bpow_succ(e_)])
    l.cases(e_ > emin, e_ == emin)
    with l.case(e_ > emin):
        l.auto(by=[flt_mem(p, emin, m_, e_ - 1), bpow_succ(e_ - 1)])
    with l.case(e_ == emin):
        l.auto(by=[bpow_add(p, emin), bpow_pos(emin)])


@Theorem(
    ForAll(
        [p, emin, x, y, rh],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        0 <= x,
        Abs(y) <= x,
        rnd_n_pt(FLT_format(p, emin), x + y, rh),
        FLT_format(p, emin)[x - rh],
    )
)
def _fast2sum_sub_nonneg(l):
    """For x >= |y|, x - RN(x + y) is representable."""
    p, emin, x, y, rh = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    s = x + y
    l.have(F[rh], by=[rnd_n_pt.defn(F, s, rh)])
    l.have(
        And(F[2 * x], Or(F[x / 2], Abs(x) < bpow(p + emin))),
        by=[flt_double_half(p, emin, x)],
    )
    l.cases(y >= 0, And(y < 0, 2 * y >= -x), 2 * y < -x)
    with l.case(y >= 0):
        # x <= rh <= 2x, so Sterbenz applies to rh - x
        l.have(x <= rh, by=[rnd_n_pt_ge_of_mem(F, s, rh, x)])
        l.have(rh <= 2 * x, by=[rnd_n_pt_le_of_mem(F, s, rh, 2 * x)])
        l.auto(by=[sterbenz(p, emin, rh, x), flt_neg(p, emin)])
    with l.case(And(y < 0, 2 * y >= -x)):
        # x/2 <= s < x: either x/2 is representable and Sterbenz applies, or the sum is tiny and exact
        l.cases(F[x / 2], Not(F[x / 2]))
        with l.case(F[x / 2]):
            l.have(x / 2 <= rh, by=[rnd_n_pt_ge_of_mem(F, s, rh, x / 2)])
            l.have(rh <= x, by=[rnd_n_pt_le_of_mem(F, s, rh, x)])
            l.auto(by=[sterbenz(p, emin, x, rh)])
        with l.case(Not(F[x / 2])):
            l.have(F[s], by=[flt_add_small(p, emin, x, y)])
            l.auto(by=[rnd_n_pt_idempotent(F, s, rh), flt_neg(p, emin)])
    with l.case(2 * y < -x):
        # x and -y are within a factor 2, so the sum itself is exact (Sterbenz)
        l.have(F[s], by=[sterbenz(p, emin, x, -y), flt_neg(p, emin)])
        l.auto(by=[rnd_n_pt_idempotent(F, s, rh), flt_neg(p, emin)])


@Theorem(
    ForAll(
        [p, emin, x, y, rh],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        Abs(y) <= Abs(x),
        rnd_n_pt(FLT_format(p, emin), x + y, rh),
        FLT_format(p, emin)[x - rh],
    )
)
def _fast2sum_sub(l):
    """For |y| <= |x|, x - RN(x + y) is representable: negate everything when x < 0."""
    p, emin, x, y, rh = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    l.cases(x >= 0, x < 0)
    with l.case(x >= 0):
        l.auto(by=[_fast2sum_sub_nonneg(p, emin, x, y, rh)])
    with l.case(x < 0):
        l.have(
            rnd_n_pt(F, -x + -y, -rh), by=[rnd_n_pt_neg(F, x + y, rh), flt_neg(p, emin)]
        )
        l.have(
            F[-x - -rh],
            by=[_fast2sum_sub_nonneg(p, emin, -x, -y, -rh), flt_neg(p, emin)],
        )
        l.auto(by=[flt_neg(p, emin)])


@Theorem(
    ForAll(
        [p, emin, x, y, rh, t, re],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        Abs(y) <= Abs(x),
        rnd_n_pt(FLT_format(p, emin), x + y, rh),
        rnd_n_pt(FLT_format(p, emin), x - rh, t),
        rnd_n_pt(FLT_format(p, emin), y + t, re),
        rh + re == x + y,
    )
)
def fast2sum(l):
    """Theorem 5.6 (`Fast2Sum_correct`): rh = RN(x + y), re = RN(y + RN(x - rh)) give rh + re = x + y."""
    p, emin, x, y, rh, t, re = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    # x - rh is exact, so t = x - rh ...
    l.have(F[x - rh], by=[_fast2sum_sub(p, emin, x, y, rh)])
    l.have(t == x - rh, by=[rnd_n_pt_idempotent(F, x - rh, t)])
    # ... and y + t = x + y - rh is the representable error of the first addition, so re is exact
    l.have(F[x + y - rh], by=[plus_error(p, emin, x, y, rh)])
    l.auto(by=[rnd_n_pt_idempotent(F, y + t, re)])


a, b, s, bp, v, dx, dy = Reals("a b s bp v dx dy")


@Theorem(
    ForAll(
        [p, emin, a, b, s, bp],
        p >= 1,
        FLT_format(p, emin)[a],
        FLT_format(p, emin)[b],
        Abs(a) < b,
        rnd_n_pt(FLT_format(p, emin), a + b, s),
        rnd_n_pt(FLT_format(p, emin), s - a, bp),
        And(FLT_format(p, emin)[s - bp], FLT_format(p, emin)[b - bp]),
    )
)
def _twosum_core(l):
    """For 0 <= |a| < b, s = RN(a + b), b' = RN(s - a): both s - b' and b - b' are representable."""
    p, emin, a, b, s, bp = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    l.have(
        And(F[s], F[bp]), by=[rnd_n_pt.defn(F, a + b, s), rnd_n_pt.defn(F, s - a, bp)]
    )
    l.have(F[RealVal(0)], by=[flt_mem(p, emin, 0, emin), bpow_pos(p)])
    l.cases(F[a + b], Not(F[a + b]))
    with l.case(F[a + b]):
        # exact sum: s = a + b, so s - a = b rounds to b
        l.have(s == a + b, by=[rnd_n_pt_idempotent(F, a + b, s)])
        l.have(bp == b, by=[rnd_n_pt_idempotent(F, s - a, bp)])
        l.auto()
    with l.case(Not(F[a + b])):
        # an inexact sum is large: s >= 2^(p+emin), so s/2 and 2s are representable
        l.have(Abs(a + b) > bpow(p + emin), by=[flt_add_small(p, emin, a, b)])
        l.have(F[bpow(p + emin)], by=[flt_mem(p, emin, 1, p + emin), bpow_ge_succ(p)])
        l.have(
            bpow(p + emin) <= s, by=[rnd_n_pt_ge_of_mem(F, a + b, s, bpow(p + emin))]
        )
        l.have(And(F[2 * s], F[s / 2]), by=[flt_double_half(p, emin, s)])
        l.have(F[2 * b], by=[flt_double_half(p, emin, b)])
        l.cases(a >= 0, a < 0)
        with l.case(a >= 0):
            # b <= a + b < 2b, so b <= s <= 2b
            l.have(b <= s, by=[rnd_n_pt_ge_of_mem(F, a + b, s, b)])
            l.have(s <= 2 * b, by=[rnd_n_pt_le_of_mem(F, a + b, s, 2 * b)])
            l.cases(2 * a >= s, 2 * a < s)
            with l.case(2 * a >= s):
                # s - a is exact (Sterbenz), so b' = s - a and b - b' is the rounding error of a + b
                l.have(F[s - a], by=[sterbenz(p, emin, s, a)])
                l.have(bp == s - a, by=[rnd_n_pt_idempotent(F, s - a, bp)])
                l.auto(by=[plus_error(p, emin, a, b, s)])
            with l.case(2 * a < s):
                # s/2 <= s - a <= s, so s/2 <= b' <= s, and Sterbenz applies to s - b' and b - b'
                l.have(s / 2 <= bp, by=[rnd_n_pt_ge_of_mem(F, s - a, bp, s / 2)])
                l.have(bp <= s, by=[rnd_n_pt_le_of_mem(F, s - a, bp, s)])
                l.auto(by=[sterbenz(p, emin, s, bp), sterbenz(p, emin, b, bp)])
        with l.case(a < 0):
            l.cases(-2 * a >= b, -2 * a < b)
            with l.case(-2 * a >= b):
                # a and b are opposite and within a factor 2: the sum would be exact (Sterbenz)
                l.auto(by=[sterbenz(p, emin, b, -a), flt_neg(p, emin)])
            with l.case(-2 * a < b):
                # b/2 < a + b < b, so b/2 <= s <= b; and |a| <= s, so s <= s - a <= 2s
                l.have(s <= b, by=[rnd_n_pt_le_of_mem(F, a + b, s, b)])
                l.have(F[b / 2], by=[flt_double_half(p, emin, b)])
                l.have(b / 2 <= s, by=[rnd_n_pt_ge_of_mem(F, a + b, s, b / 2)])
                l.have(
                    -a <= s, by=[flt_neg(p, emin), rnd_n_pt_ge_of_mem(F, a + b, s, -a)]
                )
                l.have(s <= bp, by=[rnd_n_pt_ge_of_mem(F, s - a, bp, s)])
                l.have(bp <= 2 * s, by=[rnd_n_pt_le_of_mem(F, s - a, bp, 2 * s)])
                l.auto(by=[sterbenz(p, emin, s, bp), sterbenz(p, emin, b, bp)])


@Theorem(
    ForAll(
        [p, emin, a, b, s, bp],
        p >= 1,
        FLT_format(p, emin)[a],
        FLT_format(p, emin)[b],
        rnd_n_pt(FLT_format(p, emin), a + b, s),
        rnd_n_pt(FLT_format(p, emin), s - a, bp),
        And(FLT_format(p, emin)[s - bp], FLT_format(p, emin)[b - bp]),
    )
)
def _twosum_mid(l):
    """s - b' and b - b' are representable, whichever input is larger."""
    p, emin, a, b, s, bp = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    l.cases(Abs(b) <= Abs(a), Abs(a) < b, Abs(a) < -b)
    with l.case(Abs(b) <= Abs(a)):
        # Fast2Sum situation: s - a is exact, so b' = s - a
        l.have(F[a - s], by=[_fast2sum_sub(p, emin, a, b, s)])
        l.have(F[s - a], by=[flt_neg(p, emin)])
        l.have(bp == s - a, by=[rnd_n_pt_idempotent(F, s - a, bp)])
        l.auto(by=[plus_error(p, emin, a, b, s)])
    with l.case(Abs(a) < b):
        l.auto(by=[_twosum_core(p, emin, a, b, s, bp)])
    with l.case(Abs(a) < -b):
        # negate everything and use the positive case
        l.have(
            rnd_n_pt(F, -a + -b, -s), by=[rnd_n_pt_neg(F, a + b, s), flt_neg(p, emin)]
        )
        l.have(
            rnd_n_pt(F, -s - -a, -bp), by=[rnd_n_pt_neg(F, s - a, bp), flt_neg(p, emin)]
        )
        l.have(
            And(F[-s - -bp], F[-b - -bp]),
            by=[_twosum_core(p, emin, -a, -b, -s, -bp), flt_neg(p, emin)],
        )
        l.auto(by=[flt_neg(p, emin)])


@Theorem(
    ForAll(
        [p, emin, x, y, rh, t, v, dx, dy, re],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        rnd_n_pt(FLT_format(p, emin), x + y, rh),
        rnd_n_pt(FLT_format(p, emin), rh - x, t),
        rnd_n_pt(FLT_format(p, emin), rh - t, v),
        rnd_n_pt(FLT_format(p, emin), x - v, dx),
        rnd_n_pt(FLT_format(p, emin), y - t, dy),
        rnd_n_pt(FLT_format(p, emin), dx + dy, re),
        rh + re == x + y,
    )
)
def twosum(l):
    """
    Theorem 5.7 (`TwoSum_correct`), with t for the book's x':
    rh = RN(x + y), t = RN(rh - x), dx = RN(x - RN(rh - t)), dy = RN(y - t), re = RN(dx + dy)
    give rh + re = x + y.
    """
    p, emin, x, y, rh, t, v, dx, dy, re = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    # only t may be inexact: rh - t and y - t are representable ...
    l.have(And(F[rh - t], F[y - t]), by=[_twosum_mid(p, emin, x, y, rh, t)])
    l.have(v == rh - t, by=[rnd_n_pt_idempotent(F, rh - t, v)])
    l.have(dy == y - t, by=[rnd_n_pt_idempotent(F, y - t, dy)])
    # ... x - v = t - (rh - x) is the rounding error of t, hence representable
    l.have(F[rh], by=[rnd_n_pt.defn(F, x + y, rh)])
    l.have(F[rh + -x - t], by=[plus_error(p, emin, rh, -x, t), flt_neg(p, emin)])
    l.have(dx == x - v, by=[flt_neg(p, emin), rnd_n_pt_idempotent(F, x - v, dx)])
    # dx + dy = x + y - rh is the rounding error of rh
    l.have(F[x + y - rh], by=[plus_error(p, emin, x, y, rh)])
    l.auto(by=[rnd_n_pt_idempotent(F, dx + dy, re)])


# Multiplication, in FLX (no underflow).


def _flx_witness(p, x):
    return Exists([m, e], And(x == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p)))


@Theorem(
    ForAll(
        [p, x, y],
        p >= 1,
        FLX_format(p)[x],
        FLX_format(p)[y],
        y / 2 <= x,
        x <= 2 * y,
        FLX_format(p)[x - y],
    )
)
def sterbenz_flx(l):
    """Sterbenz in FLX: both inputs lie in FLT for the smaller of their exponents."""
    p, x, y = l.fixes()
    l.intros()
    (mx, ex), _ = l.obtain(_flx_witness(p, x), by=[FLX_format.defn(p)])
    (my, ey), _ = l.obtain(_flx_witness(p, y), by=[FLX_format.defn(p)])
    lo = If(ex <= ey, ex, ey)
    l.have(FLT_format(p, lo)[x], by=[flt_mem(p, lo, mx, ex)])
    l.have(FLT_format(p, lo)[y], by=[flt_mem(p, lo, my, ey)])
    l.auto(by=[sterbenz(p, lo, x, y), flx_of_flt(p, lo, x - y)])


@Theorem(
    ForAll(
        [p, c, x, f],
        p >= 1,
        FIX_format(c)[x],
        rnd_n_pt(FLX_format(p), x, f),
        FIX_format(c)[f],
    )
)
def rnd_n_pt_flx_mem_fix(l):
    """Rounding a multiple of 2^c to nearest in FLX gives a multiple of 2^c."""
    p, c, x, f = l.fixes()
    l.intros()
    F = FLX_format(p)
    l.have(
        F[RealVal(0)],
        by=[flt_mem(p, 0, 0, 0), bpow_pos(p), flx_of_flt(p, 0, RealVal(0))],
    )
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        l.auto(by=[rnd_n_pt_idempotent(F, x, f), mul_bpow_mem_fix(c, 0)])
    with l.case(x != 0):
        E_, _ = l.obtain(
            Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e))),
            by=[exists_mag(x)],
        )
        c1 = E_ - p
        l.cases(c1 <= c, c1 > c)
        with l.case(c1 <= c):
            # x is a multiple of 2^c1 below 2^(c1 + p), hence representable
            l.have(FIX_format(c1)[x], by=[fix_format_mono(c - c1, c1, x)])
            l.have(F[x], by=[flt_of_fix(p, c1, c1, x), flx_of_flt(p, c1, x)])
            l.auto(by=[rnd_n_pt_idempotent(F, x, f)])
        with l.case(c1 > c):
            # f is the FLX floor or ceiling of x, multiples of 2^c1
            d, u = fix_floor(c1, x), -fix_floor(c1, -x)
            l.have(
                Or(f == d, f == u),
                by=[
                    rnd_n_pt_dn_or_up(F, x, f),
                    rnd_dn_pt_flx(p, x, E_),
                    rnd_up_pt_flx(p, x, E_),
                    rnd_dn_pt_unique(F, x, f, d),
                    rnd_up_pt_unique(F, x, f, u),
                ],
            )
            l.have(
                And(FIX_format(c1)[d], FIX_format(c1)[u]),
                by=[
                    rnd_dn_pt_fix_floor(c1, x),
                    rnd_dn_pt_fix_floor(c1, -x),
                    rnd_dn_pt.defn(FIX_format(c1), x, d),
                    rnd_dn_pt.defn(FIX_format(c1), -x, fix_floor(c1, -x)),
                    fix_format_neg(c1, fix_floor(c1, -x)),
                ],
            )
            l.auto(by=[fix_format_mono(c1 - c, c, d), fix_format_mono(c1 - c, c, u)])


@Theorem(
    ForAll(
        [p, x, y, f],
        p >= 1,
        FLX_format(p)[x],
        FLX_format(p)[y],
        rnd_n_pt(FLX_format(p), x * y, f),
        FLX_format(p)[x * y - f],
    )
)
def mult_error(l):
    """The rounding error of a nearest product is representable (Flocq `mult_error_FLX`)."""
    p, x, y, f = l.fixes()
    l.intros()
    (mx, ex), _ = l.obtain(_flx_witness(p, x), by=[FLX_format.defn(p)])
    (my, ey), _ = l.obtain(_flx_witness(p, y), by=[FLX_format.defn(p)])
    c = ex + ey
    # x y = (mx my) 2^c, so x y, f and the error are multiples of 2^c
    l.have(x * y == ToReal(mx * my) * bpow(c), by=[bpow_add(ex, ey)])
    l.have(FIX_format(c)[x * y], by=[mul_bpow_mem_fix(c, mx * my)])
    l.have(FIX_format(c)[f], by=[rnd_n_pt_flx_mem_fix(p, c, x * y, f)])
    l.have(FIX_format(c)[x * y - f], by=[fix_format_sub(c, x * y, f)])
    # |error| <= 2^-p |x y| < 2^-p 2^p 2^p 2^c = 2^(c + p)
    l.have(
        Abs(x * y - f) <= bpow(-p) * Abs(x * y), by=[rnd_n_pt_flx_error(p, x * y, f)]
    )
    l.have(Abs(ToReal(mx * my)) < bpow(p) * bpow(p), by=[bpow_pos(p)])
    l.have(
        bpow(-p) * (bpow(p) * bpow(p)) * bpow(c) == bpow(c + p),
        by=[bpow_neg(p), bpow_add(c, p)],
    )
    l.have(Abs(x * y - f) <= bpow(c + p), by=[bpow_pos(c), bpow_pos(-p)])
    l.auto(by=[flt_of_fix(p, c, c, x * y - f), flx_of_flt(p, c, x * y - f)])


@Theorem(
    ForAll(
        [p, x, y, rh, re],
        p >= 1,
        FLX_format(p)[x],
        FLX_format(p)[y],
        rnd_n_pt(FLX_format(p), x * y, rh),
        rnd_n_pt(FLX_format(p), x * y - rh, re),
        rh + re == x * y,
    )
)
def two_prod_fma(l):
    """TwoProduct with an FMA: rh = RN(x y), re = RN(fma(x, y, -rh)) give rh + re = x y."""
    p, x, y, rh, re = l.fixes()
    l.intros()
    l.auto(
        by=[mult_error(p, x, y, rh), rnd_n_pt_idempotent(FLX_format(p), x * y - rh, re)]
    )
