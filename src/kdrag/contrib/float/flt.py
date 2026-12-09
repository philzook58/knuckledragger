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
    Ints,
    Lambda,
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
from kdrag.contrib.float.rnd import rnd_dn_pt, rnd_n_pt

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
