"""
Floating-point formats with p-bit significands.

Boldo & Melquiond, *Computer Arithmetic and Formal Proofs*:
- §3.1.2.1–2: `FLT_format(p, emin)` (IEEE-style, gradual underflow) and `FLX_format(p)` (no underflow);
- error of rounding to nearest (Flocq `relative_error_N_FLX`; why3 `round_bound_ne` for FLT);
- §5.1.1: Sterbenz's lemma.

As in Flocq, the formats are unbounded above: overflow is not modelled here.
Each proof reduces to fixed point: around x, the format looks like FIX(c) for
c = max(mag(x) - p, emin), the canonical exponent.
"""

from kdrag import Theorem, define, prove
from kdrag.smt import (
    Abs,
    And,
    Exists,
    ForAll,
    If,
    Implies,
    Ints,
    Lambda,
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
    bpow_val,
    exists_mag,
)
from kdrag.contrib.float.fix import (
    FIX_format,
    fix_floor,
    fix_floor_straddle,
    fix_format_mono,
    fix_format_sub,
    mul_bpow_mem_fix,
    rnd_dn_pt_fix_floor,
    rnd_n_pt_error_of_straddle,
)
from kdrag.contrib.float.rnd import (
    exists_rnd_n_pt_of_dn_up,
    rnd_dn_pt,
    rnd_n_pt,
    rnd_n_pt_refl,
    rnd_up_pt,
    rnd_up_pt_of_neg,
)

p, emin, e, m, c, E, k = Ints("p emin e m c E k")
x, y, f, g = Reals("x y f g")

FLX_format = define(
    "FLX_format",
    [p],
    Lambda(
        [x], Exists([m, e], And(x == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p)))
    ),
)
FLT_format = define(
    "FLT_format",
    [p, emin],
    Lambda(
        [x],
        Exists(
            [m, e],
            And(x == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p), emin <= e),
        ),
    ),
)

flt_mem = prove(
    ForAll(
        [p, emin, m, e],
        Abs(ToReal(m)) < bpow(p),
        emin <= e,
        FLT_format(p, emin)[ToReal(m) * bpow(e)],
    ),
    by=[FLT_format.defn],
)
flx_of_flt = prove(
    ForAll([p, emin, x], FLT_format(p, emin)[x], FLX_format(p)[x]),
    by=[FLT_format.defn, FLX_format.defn],
)


@Theorem(
    ForAll(
        [p, emin, c, g],
        p >= 1,
        emin <= c,
        FIX_format(c)[g],
        Abs(g) <= bpow(c + p),
        FLT_format(p, emin)[g],
    )
)
def flt_of_fix(l):
    """A fixed-point number at an exponent c >= emin with at most p + 1 significant bits is in FLT."""
    p, emin, c, g = l.fixes()
    l.intros()
    k_, _ = l.obtain(Exists([m], g == ToReal(m) * bpow(c)), by=[FIX_format.defn(c)])
    # |k| <= 2^p, so either k fits in p bits or g = ±2^(c+p) = ±1 * 2^(c+p)
    l.have(Abs(ToReal(k_)) <= bpow(p), by=[bpow_add(c, p), bpow_pos(c)])
    l.have(bpow(p) >= 2, by=[bpow_ge_succ(p)])
    l.cases(Abs(ToReal(k_)) < bpow(p), Abs(ToReal(k_)) == bpow(p))
    with l.case(Abs(ToReal(k_)) < bpow(p)):
        l.auto(by=[flt_mem(p, emin, k_, c)])
    with l.case(Abs(ToReal(k_)) == bpow(p)):
        l.auto(
            by=[flt_mem(p, emin, 1, c + p), flt_mem(p, emin, -1, c + p), bpow_add(c, p)]
        )


def cexp(p, emin, E):
    """Canonical exponent of the slice [2^(E-1), 2^E) in FLT(p, emin): max(E - p, emin)."""
    return If(E - p > emin, E - p, emin)


@Theorem(
    ForAll(
        [p, emin, x, E],
        p >= 1,
        Abs(x) < bpow(E),
        And(
            FLT_format(p, emin)[fix_floor(cexp(p, emin, E), x)],
            FLT_format(p, emin)[
                fix_floor(cexp(p, emin, E), x) + bpow(cexp(p, emin, E))
            ],
            fix_floor(cexp(p, emin, E), x) <= x,
            x < fix_floor(cexp(p, emin, E), x) + bpow(cexp(p, emin, E)),
        ),
    )
)
def flt_straddle(l):
    """Below 2^E, the two FIX(c) neighbours of x (c the canonical exponent) are in FLT."""
    p, emin, x, E = l.fixes()
    l.intros()
    c = cexp(p, emin, E)
    B = bpow(c + p)
    d = fix_floor(c, x)
    # 2^(c+p) >= 2^E > |x|, and 2^(c+p) is a point of FIX(c)
    l.have(Abs(x) < B, by=[bpow_le(E, c + p)])
    l.have(FIX_format(c)[B], by=[mul_bpow_mem_fix(c + p, 1), fix_format_mono(p, c, B)])
    l.have(
        And(-B <= d, d + bpow(c) <= B, d <= x, x < d + bpow(c)),
        by=[fix_floor_straddle(c, x, B)],
    )
    # both neighbours are FIX(c) points of absolute value at most 2^(c+p)
    l.have(FIX_format(c)[d], by=[rnd_dn_pt_fix_floor(c, x), rnd_dn_pt.defn])
    l.have(
        FIX_format(c)[d + bpow(c)],
        by=[fix_format_sub(c, d, -bpow(c)), mul_bpow_mem_fix(c, -1)],
    )
    l.auto(by=[flt_of_fix(p, emin, c, d), flt_of_fix(p, emin, c, d + bpow(c))])


@Theorem(
    ForAll([p, emin], ForAll([y], FLT_format(p, emin)[y], FLT_format(p, emin)[-y]))
)
def flt_neg(l):
    p, emin = l.fixes()
    y_ = l.fix()
    l.intros()
    (m_, e_), _ = l.obtain(
        Exists(
            [m, e], And(y_ == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p), emin <= e)
        ),
        by=[FLT_format.defn(p, emin)],
    )
    l.auto(by=[flt_mem(p, emin, -m_, e_)])


@Theorem(ForAll([p], ForAll([y], FLX_format(p)[y], FLX_format(p)[-y])))
def flx_neg(l):
    p = l.fix()
    y_ = l.fix()
    l.intros()
    (m_, e_), _ = l.obtain(
        Exists([m, e], And(y_ == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p))),
        by=[FLX_format.defn(p)],
    )
    l.auto(by=[flt_mem(p, e_, -m_, e_), flx_of_flt(p, e_, -y_)])


@Theorem(
    ForAll(
        [p, c, E, m, e],
        p >= 1,
        Abs(ToReal(m)) < bpow(p),
        Or(c <= e, And(e + p <= E - 1, c <= E - 1)),
        Or(
            FIX_format(c)[ToReal(m) * bpow(e)],
            And(Abs(ToReal(m) * bpow(e)) < bpow(E - 1), c <= E - 1),
        ),
    )
)
def _witness_dichotomy(l):
    """m 2^e with |m| < 2^p is either a FIX(c) point or below the slice starting at 2^(E-1)."""
    p, c, E, m, e = l.fixes()
    l.intros()
    l.cases(c <= e, c > e)
    with l.case(c <= e):
        l.auto(
            by=[mul_bpow_mem_fix(e, m), fix_format_mono(e - c, c, ToReal(m) * bpow(e))]
        )
    with l.case(c > e):
        # |m 2^e| < 2^(p+e) <= 2^(E-1)
        l.auto(by=[bpow_add(p, e), bpow_le(p + e, E - 1), bpow_pos(e)])


@Theorem(
    ForAll(
        [c, E, x, g],
        bpow(E - 1) <= Abs(x),
        g <= x,
        Or(FIX_format(c)[g], And(Abs(g) < bpow(E - 1), c <= E - 1)),
        g <= fix_floor(c, x),
    )
)
def _le_fix_floor(l):
    """A point below x that is in FIX(c), or smaller than the slice of x, is below the FIX(c) floor of x."""
    c, E, x, g = l.fixes()
    l.intros()
    d = fix_floor(c, x)
    dn = rnd_dn_pt.defn(FIX_format(c), x, d)
    l.cases(FIX_format(c)[g], Not(FIX_format(c)[g]))
    with l.case(FIX_format(c)[g]):
        l.auto(by=[rnd_dn_pt_fix_floor(c, x), dn])
    with l.case(Not(FIX_format(c)[g])):
        # 2^(E-1) is a FIX(c) point; if x > 0 it is below x, hence below d; if x < 0, g <= x is impossible
        B = bpow(E - 1)
        l.have(
            Implies(c <= E - 1, FIX_format(c)[B]),
            by=[mul_bpow_mem_fix(E - 1, 1), fix_format_mono(E - 1 - c, c, B)],
        )
        l.auto(by=[rnd_dn_pt_fix_floor(c, x), dn, bpow_pos(E - 1)])


@Theorem(
    ForAll(
        [p, emin, x, E],
        p >= 1,
        bpow(E - 1) <= Abs(x),
        Abs(x) < bpow(E),
        rnd_dn_pt(FLT_format(p, emin), x, fix_floor(cexp(p, emin, E), x)),
    )
)
def rnd_dn_pt_flt(l):
    """Rounding down in FLT is rounding down in FIX at the canonical exponent of the slice of x."""
    p, emin, x, E = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    c = cexp(p, emin, E)
    d = fix_floor(c, x)
    l.have(And(F[d], d <= x), by=[flt_straddle(p, emin, x, E)])
    l.unfold(rnd_dn_pt)
    l.split()
    l.auto()
    l.auto()
    g = l.fix()
    l.intros()
    (m_, e_), _ = l.obtain(
        Exists(
            [m, e], And(g == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p), emin <= e)
        ),
        by=[FLT_format.defn(p, emin)],
    )
    # an FLT exponent below the canonical one forces the normal range c = E - p
    l.have(Or(c <= e_, And(e_ + p <= E - 1, c <= E - 1)), by=[])
    l.auto(by=[_witness_dichotomy(p, c, E, m_, e_), _le_fix_floor(c, E, x, g)])


@Theorem(
    ForAll(
        [p, x, E],
        p >= 1,
        bpow(E - 1) <= Abs(x),
        Abs(x) < bpow(E),
        rnd_dn_pt(FLX_format(p), x, fix_floor(E - p, x)),
    )
)
def rnd_dn_pt_flx(l):
    """Rounding down in FLX is rounding down in FIX(mag x - p)."""
    p, x, E = l.fixes()
    l.intros()
    F = FLX_format(p)
    c = E - p
    d = fix_floor(c, x)
    l.have(
        And(
            FLT_format(p, c)[fix_floor(cexp(p, c, E), x)],
            fix_floor(cexp(p, c, E), x) <= x,
        ),
        by=[flt_straddle(p, c, x, E)],
    )
    l.have(And(F[d], d <= x), by=[flx_of_flt(p, c, d)])
    l.unfold(rnd_dn_pt)
    l.split()
    l.auto()
    l.auto()
    g = l.fix()
    l.intros()
    (m_, e_), _ = l.obtain(
        Exists([m, e], And(g == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p))),
        by=[FLX_format.defn(p)],
    )
    l.auto(by=[_witness_dichotomy(p, c, E, m_, e_), _le_fix_floor(c, E, x, g)])


@Theorem(
    ForAll(
        [p, emin, x, E],
        p >= 1,
        bpow(E - 1) <= Abs(x),
        Abs(x) < bpow(E),
        rnd_up_pt(FLT_format(p, emin), x, -fix_floor(cexp(p, emin, E), -x)),
    )
)
def rnd_up_pt_flt(l):
    """Rounding up is minus rounding down of -x, since FLT is symmetric."""
    p, emin, x, E = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    c = cexp(p, emin, E)
    l.auto(
        by=[
            rnd_dn_pt_flt(p, emin, -x, E),
            flt_neg(p, emin),
            rnd_up_pt_of_neg(F, x, fix_floor(c, -x)),
        ]
    )


@Theorem(
    ForAll(
        [p, x, E],
        p >= 1,
        bpow(E - 1) <= Abs(x),
        Abs(x) < bpow(E),
        rnd_up_pt(FLX_format(p), x, -fix_floor(E - p, -x)),
    )
)
def rnd_up_pt_flx(l):
    p, x, E = l.fixes()
    l.intros()
    l.auto(
        by=[
            rnd_dn_pt_flx(p, -x, E),
            flx_neg(p),
            rnd_up_pt_of_neg(FLX_format(p), x, fix_floor(E - p, -x)),
        ]
    )


@Theorem(ForAll([p, emin, x], p >= 1, Exists([f], rnd_n_pt(FLT_format(p, emin), x, f))))
def exists_rnd_n_pt_flt(l):
    """Every real has a nearest point in FLT."""
    p, emin, x = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        l.exists(RealVal(0))
        l.auto(
            by=[flt_mem(p, emin, 0, emin), bpow_pos(p), rnd_n_pt_refl(F, RealVal(0))]
        )
    with l.case(x != 0):
        E_, _ = l.obtain(
            Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e))),
            by=[exists_mag(x)],
        )
        c = cexp(p, emin, E_)
        l.auto(
            by=[
                rnd_dn_pt_flt(p, emin, x, E_),
                rnd_up_pt_flt(p, emin, x, E_),
                exists_rnd_n_pt_of_dn_up(F, x, fix_floor(c, x), -fix_floor(c, -x)),
            ]
        )


@Theorem(ForAll([p, x], p >= 1, Exists([f], rnd_n_pt(FLX_format(p), x, f))))
def exists_rnd_n_pt_flx(l):
    """Every real has a nearest point in FLX."""
    p, x = l.fixes()
    l.intros()
    F = FLX_format(p)
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        l.exists(RealVal(0))
        l.auto(
            by=[
                flt_mem(p, 0, 0, 0),
                bpow_pos(p),
                flx_of_flt(p, 0, RealVal(0)),
                rnd_n_pt_refl(F, RealVal(0)),
            ]
        )
    with l.case(x != 0):
        E_, _ = l.obtain(
            Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e))),
            by=[exists_mag(x)],
        )
        l.auto(
            by=[
                rnd_dn_pt_flx(p, x, E_),
                rnd_up_pt_flx(p, x, E_),
                exists_rnd_n_pt_of_dn_up(
                    F, x, fix_floor(E_ - p, x), -fix_floor(E_ - p, -x)
                ),
            ]
        )


@Theorem(
    ForAll(
        [p, emin, x, f],
        p >= 1,
        rnd_n_pt(FLT_format(p, emin), x, f),
        Abs(f - x) <= bpow(-p) * Abs(x) + bpow(emin - 1),
    )
)
def rnd_n_pt_flt_error(l):
    """Rounding to nearest in FLT(p, emin): |f - x| <= 2^-p |x| + 2^(emin-1). why3 `round_bound_ne`."""
    p, emin, x, f = l.fixes()
    l.intros()
    F = FLT_format(p, emin)
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        # 0 is in the format, so the nearest point to 0 is 0
        l.have(F[RealVal(0)], by=[flt_mem(p, emin, 0, emin), bpow_pos(p)])
        l.auto(by=[rnd_n_pt.defn(F, x, f), bpow_pos(emin - 1)])
    with l.case(x != 0):
        E_, _ = l.obtain(
            Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e))),
            by=[exists_mag(x)],
        )
        c = cexp(p, emin, E_)
        d = fix_floor(c, x)
        l.have(
            And(F[d], F[d + bpow(c)], d <= x, x < d + bpow(c)),
            by=[flt_straddle(p, emin, x, E_)],
        )
        l.have(
            Abs(f - x) <= bpow(c - 1), by=[rnd_n_pt_error_of_straddle(F, c, x, d, f)]
        )
        # normal range: 2^(c-1) = 2^-p 2^(E-1) <= 2^-p |x|; subnormal range: 2^(c-1) = 2^(emin-1)
        l.have(bpow(E_ - p - 1) == bpow(-p) * bpow(E_ - 1), by=[bpow_add(-p, E_ - 1)])
        l.auto(by=[bpow_pos(-p), bpow_pos(emin - 1)])


@Theorem(
    ForAll(
        [p, x, f],
        p >= 1,
        rnd_n_pt(FLX_format(p), x, f),
        Abs(f - x) <= bpow(-p) * Abs(x),
    )
)
def rnd_n_pt_flx_error(l):
    """Rounding to nearest in FLX(p) has relative error at most 2^-p. Flocq `relative_error_N_FLX`."""
    p, x, f = l.fixes()
    l.intros()
    F = FLX_format(p)
    l.cases(x == 0, x != 0)
    with l.case(x == 0):
        l.have(
            F[RealVal(0)],
            by=[flt_mem(p, 0, 0, 0), bpow_pos(p), flx_of_flt(p, 0, RealVal(0))],
        )
        l.auto(by=[rnd_n_pt.defn(F, x, f)])
    with l.case(x != 0):
        E_, _ = l.obtain(
            Exists([e], And(bpow(e - 1) <= Abs(x), Abs(x) < bpow(e))),
            by=[exists_mag(x)],
        )
        # use FLT with emin = E - p: then the canonical exponent is E - p
        c = E_ - p
        d = fix_floor(c, x)
        l.have(
            And(
                FLT_format(p, c)[fix_floor(cexp(p, c, E_), x)],
                FLT_format(p, c)[fix_floor(cexp(p, c, E_), x) + bpow(cexp(p, c, E_))],
                fix_floor(cexp(p, c, E_), x) <= x,
                x < fix_floor(cexp(p, c, E_), x) + bpow(cexp(p, c, E_)),
            ),
            by=[flt_straddle(p, c, x, E_)],
        )
        l.have(
            And(F[d], F[d + bpow(c)], d <= x, x < d + bpow(c)),
            by=[flx_of_flt(p, c, d), flx_of_flt(p, c, d + bpow(c))],
        )
        l.have(
            Abs(f - x) <= bpow(c - 1), by=[rnd_n_pt_error_of_straddle(F, c, x, d, f)]
        )
        l.auto(by=[bpow_add(-p, E_ - 1), bpow_pos(-p)])


@Theorem(
    ForAll(
        [p, emin, x, y],
        p >= 1,
        FLT_format(p, emin)[x],
        FLT_format(p, emin)[y],
        y / 2 <= x,
        x <= 2 * y,
        FLT_format(p, emin)[x - y],
    )
)
def sterbenz(l):
    """Sterbenz: if y/2 <= x <= 2y, then x - y is representable (so subtraction is exact)."""
    p, emin, x, y = l.fixes()
    l.intros()
    (mx, ex), _ = l.obtain(
        Exists(
            [m, e], And(x == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p), emin <= e)
        ),
        by=[FLT_format.defn(p, emin)],
    )
    (my, ey), _ = l.obtain(
        Exists(
            [m, e], And(y == ToReal(m) * bpow(e), Abs(ToReal(m)) < bpow(p), emin <= e)
        ),
        by=[FLT_format.defn(p, emin)],
    )
    # x and y are both in FIX(c) for the smaller exponent c, hence so is x - y
    c = If(ex <= ey, ex, ey)
    l.have(
        FIX_format(c)[x], by=[mul_bpow_mem_fix(ex, mx), fix_format_mono(ex - c, c, x)]
    )
    l.have(
        FIX_format(c)[y], by=[mul_bpow_mem_fix(ey, my), fix_format_mono(ey - c, c, y)]
    )
    l.have(FIX_format(c)[x - y], by=[fix_format_sub(c, x, y)])
    # |x - y| <= min(x, y) < 2^(c + p)
    l.have(Abs(x - y) <= x, by=[])
    l.have(Abs(x - y) <= y, by=[])
    l.have(x < bpow(ex + p), by=[bpow_add(ex, p), bpow_pos(ex)])
    l.have(y < bpow(ey + p), by=[bpow_add(ey, p), bpow_pos(ey)])
    l.have(Abs(x - y) <= bpow(c + p), by=[])
    l.auto(by=[flt_of_fix(p, emin, c, x - y)])


# IEEE-754 binary formats as FLT parameters (precision, emin of the smallest subnormal).
binary16 = (11, -24)
binary32 = (24, -149)
binary64 = (53, -1074)


def rnd_n_pt_error(fmt: tuple[int, int]):
    """`|f - x| <= 2^-p |x| + 2^(emin-1)` with the numerals of an IEEE format filled in."""
    p_, emin_ = fmt
    return ForAll(
        [x, f],
        rnd_n_pt(FLT_format(p_, emin_), x, f),
        Abs(f - x) <= RealVal(f"1/{2**p_}") * Abs(x) + RealVal(f"1/{2 ** (1 - emin_)}"),
    ).fun(
        lambda x, f, goal: goal.by(
            rnd_n_pt_flt_error(p_, emin_, x, f), bpow_val(-p_), bpow_val(emin_ - 1)
        )
    )
