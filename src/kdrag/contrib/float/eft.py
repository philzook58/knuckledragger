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
