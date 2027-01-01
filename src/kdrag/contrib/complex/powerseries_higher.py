"""Higher derivatives of power series (Bak & Newman Corollaries 2.10 and 2.11).

The derivative of sum C_n z^n is again a power series, with coefficients
D(C)_n = (n + 1) C_(n+1), absolutely convergent on every smaller disc. So
the derivatives can be iterated, and evaluating the k-th derivative series at
0 gives k! C_k.
"""

from kdrag import Complex, Theorem, define
from kdrag.smt import (
    Consts,
    Exists,
    ForAll,
    Function,
    If,
    IntSort,
    Ints,
    Lambda,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.int as int_
from kdrag.int import fact
import kdrag.real as real
from kdrag.real import rseq
from kdrag.contrib.analysis.power_series_derivative import (
    deriv_coefficients,
    differentiated_power_series_summable,
)
from kdrag.contrib.analysis.powerseries import (
    pownat_le_pownat,
    pownat_nonneg,
    power_series_at,
)
from kdrag.contrib.analysis.series import (
    has_sum_congr_nonneg as has_sum_congr_nonneg_r,
    is_summable_of_eventually_abs_le,
)
from kdrag.contrib.complex._real import mul_le_mul_of_nonneg_left
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    one_mul,
    add,
    one,
    mul,
    mul_assoc,
    mul_left_comm,
    mul_zero,
    norm,
    norm_nonneg,
    norm_mul,
    norm_of_real,
)
from kdrag.contrib.complex.deriv import has_deriv_at
from kdrag.contrib.complex.cseries import (
    cumsum,
    cumsum_succ,
    cumsum_zero,
    has_sum as cseries_has_sum,
    has_sum_congr_nonneg,
    has_sum_of_shift,
    has_sum_tsum,
    is_summable,
    tsum,
    tsum_eq,
)
from kdrag.contrib.complex.powerseries import cpow, majorant, terms
from kdrag.contrib.complex.powerseries_deriv import (
    derivative_terms,
    has_deriv_at_tsum,
    is_summable_terms_of_le,
    nat,
)

C = Consts("C", cseq.CSeq)[0]
z, w = Consts("z w", Complex)
n, k, m = Ints("n k m")
r, rho, x = Reals("r rho x")
zero = Complex.C(0, 0)


def deriv_coeffs(C):
    """The coefficients (n + 1) C_(n+1) of the differentiated series."""
    return Lambda(n, nat(n + 1) * C[n + 1])


@Theorem(
    ForAll(
        [C, r, rho],
        RealVal(0) <= r,
        r < rho,
        rseq.is_summable(majorant(C, rho)),
        rseq.is_summable(majorant(deriv_coeffs(C), r)),
    )
)
def is_summable_majorant_deriv_coeffs(l):
    """The differentiated series converges absolutely on every smaller disc."""
    C, r, rho = l.fixes()
    l.intros()
    sizes = Lambda(n, norm(C[n]))
    l.have(power_series_at(sizes, rho) == majorant(C, rho))
    with l:
        l.ext()
        l.fix()
        l.auto()
    l.have(
        rseq.is_summable(power_series_at(deriv_coefficients(sizes), r)),
        by=[
            differentiated_power_series_summable(sizes, r, rho),
            real.abs.defn(r),
            real.abs.defn(rho),
        ],
    )
    # |(n + 1) C_(n+1)| r^n = (n + 1) |C_(n+1)| r^n at every index n >= 0.
    series = power_series_at(deriv_coefficients(sizes), r)
    total, sums = l.obtain(
        l.have(Exists(x, rseq.has_sum(series, x)), by=[rseq.is_summable.defn(series)])
    )
    l.have(ForAll(n, n >= 0, series[n] == majorant(deriv_coeffs(C), r)[n]))
    with l:
        i = l.fix()
        l.intro()
        l.auto(
            by=[
                deriv_coefficients.defn(sizes),
                norm_mul(nat(i + 1), C[i + 1]),
                norm_of_real(ToReal(i + 1)),
                real.abs.defn(ToReal(i + 1)),
            ]
        )
    l.have(
        rseq.has_sum(majorant(deriv_coeffs(C), r), total),
        by=[has_sum_congr_nonneg_r(series, majorant(deriv_coeffs(C), r), total)],
    )
    l.unfold(rseq.is_summable)
    l.exists(total)
    l.auto()


_zero_mul_any = ForAll(z, zero * z == zero).by(mul.defn)


@Theorem(
    ForAll(
        [C, rho, z],
        rho > 0,
        rseq.is_summable(majorant(C, rho)),
        norm(z) < rho,
        cseries_has_sum(derivative_terms(C, z), tsum(terms(deriv_coeffs(C), z))),
    )
)
def has_sum_derivative_terms(l):
    """sum n C_n z^(n-1) = sum (n + 1) C_(n+1) z^n inside the radius."""
    C, rho, z = l.fixes()
    positive, summable, inside = l.intros()
    D = deriv_coeffs(C)
    # Two radii between |z| and rho, for the derivative coefficients.
    l.have(norm(z) >= 0, by=[norm_nonneg(z)])
    r = (norm(z) + rho) / 2
    mid = (r + rho) / 2
    l.have(
        rseq.is_summable(majorant(D, mid)),
        by=[is_summable_majorant_deriv_coeffs(C, mid, rho)],
    )
    l.have(
        is_summable(terms(D, z)),
        by=[is_summable_terms_of_le(D, mid, r, z)],
    )
    total = tsum(terms(D, z))
    l.have(cseries_has_sum(terms(D, z), total), by=[has_sum_tsum(terms(D, z))])
    # Dropping the zero term n = 0 leaves the terms of D at z.
    dt = derivative_terms(C, z)
    l.have(ForAll(n, n >= 0, terms(D, z)[n] == Lambda(n, dt[n + 1])[n]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(
            by=[
                mul_assoc(nat(j + 1), C[j + 1], cpow(z, j)),
                mul_left_comm(C[j + 1], nat(j + 1), cpow(z, j)),
            ]
        )
    l.have(
        cseries_has_sum(Lambda(n, dt[n + 1]), total),
        by=[has_sum_congr_nonneg(terms(D, z), Lambda(n, dt[n + 1]), total)],
    )
    l.have(dt[0] == zero, by=[mul_zero(C[0]), _zero_mul_any(cpow(z, -1))])
    l.auto(by=[has_sum_of_shift(dt, total)])


_one_term = ForAll(z, zero + z * one == z).by(add.defn, mul.defn)
_add_zero_term = ForAll([z, w], z + w * zero == z).by(add.defn, mul.defn)


@Theorem(ForAll(C, cseries_has_sum(terms(C, zero), C[0])))
def has_sum_terms_zero(l):
    """At z = 0 a power series sums to its constant term."""
    C = l.fix()
    a = terms(C, zero)
    partial = cumsum(a)
    later = Lambda(n, partial[n + 1])
    # After the first term, every partial sum is C_0.
    l.have(ForAll(n, n >= 0, Lambda(n, C[0])[n] == later[n]))
    with l:
        j = l.fix()
        l.intro()
        l.induct(j, using=int_.induct_nat)
        l.auto(
            by=[
                cumsum_succ(a, 0),
                cumsum_zero(a),
                cpow.defn(zero, 0),
                _one_term(C[0]),
            ]
        )
        i = l.fix()
        l.intros()
        l.auto(
            by=[
                cumsum_succ(a, i + 1),
                cpow.defn(zero, i + 1),
                _zero_mul_any(cpow(zero, i)),
                _add_zero_term(C[0], C[i + 1]),
            ]
        )
        l.auto()
    l.have(
        cseq.has_lim(later, C[0]),
        by=[
            cseq.has_lim_const(C[0]),
            cseq.has_lim_congr_nonneg(Lambda(n, C[0]), later, C[0]),
        ],
    )
    l.unfold(cseries_has_sum)
    l.auto(by=[cseq.has_lim_of_succ(partial, C[0])])


@Theorem(
    ForAll(
        [C, r, rho],
        RealVal(0) <= r,
        r <= rho,
        rseq.is_summable(majorant(C, rho)),
        rseq.is_summable(majorant(C, r)),
    )
)
def is_summable_majorant_of_le(l):
    """Absolute convergence on a disc implies it on every smaller disc."""
    C, r, rho = l.fixes()
    l.intros()
    small, big = majorant(C, r), majorant(C, rho)
    l.have(ForAll(n, n >= 0, real.abs(small[n]) <= big[n]))
    with l:
        i = l.fix()
        l.intro()
        l.have(norm(C[i]) >= 0, by=[norm_nonneg(C[i])])
        l.have(real.pownat(r, i) >= 0, by=[pownat_nonneg(r, i)])
        l.have(
            real.pownat(r, i) <= real.pownat(rho, i),
            by=[pownat_le_pownat(r, rho, i)],
        )
        l.auto(
            by=[
                real.abs.defn(small[i]),
                mul_le_mul_of_nonneg_left(
                    norm(C[i]), real.pownat(r, i), real.pownat(rho, i)
                ),
            ]
        )
    l.auto(by=[is_summable_of_eventually_abs_le(small, big, 0)])


iterated_deriv_coeffs = Function(
    "CSeq.iterated_deriv_coeffs", cseq.CSeq, IntSort(), cseq.CSeq
)
iterated_deriv_coeffs = define(
    "CSeq.iterated_deriv_coeffs",
    [C, m],
    If(m <= 0, C, deriv_coeffs(iterated_deriv_coeffs(C, m - 1))),
)


@Theorem(
    ForAll(
        [C, m],
        m >= 0,
        iterated_deriv_coeffs(C, m + 1) == deriv_coeffs(iterated_deriv_coeffs(C, m)),
    )
)
def iterated_deriv_coeffs_succ(l):
    C, m = l.fixes()
    l.intro()
    l.auto(by=[iterated_deriv_coeffs.defn(C, m + 1)])


@Theorem(
    ForAll(
        [C, rho, m],
        rseq.is_summable(majorant(C, rho)),
        m >= 0,
        ForAll(
            r,
            RealVal(0) <= r,
            r < rho,
            rseq.is_summable(majorant(iterated_deriv_coeffs(C, m), r)),
        ),
    )
)
def is_summable_majorant_iterated_deriv_coeffs(l):
    """Every iterated derivative series converges absolutely inside the radius."""
    C, rho, m = l.fixes()
    l.intro()
    l.induct(m, using=int_.induct_nat)
    # m = 0: compare with the radius rho.
    l.intro()
    s = l.fix()
    l.intros()
    l.auto(
        by=[
            iterated_deriv_coeffs.defn(C, 0),
            is_summable_majorant_of_le(C, s, rho),
        ]
    )
    # m + 1: differentiate on the disc of radius (r + rho) / 2.
    j = l.fix()
    hj, ih, _ = l.intros()
    s = l.fix()
    lo, hi = l.intros()
    mid = (s + rho) / 2
    D = iterated_deriv_coeffs(C, j)
    mid_lo = l.have(RealVal(0) <= mid, by=[])
    mid_hi = l.have(mid < rho, by=[])
    l.specialize(ih, hj, mid, mid_lo, mid_hi)
    l.have(s <= mid, by=[])
    l.auto(
        by=[
            iterated_deriv_coeffs_succ(C, j),
            is_summable_majorant_deriv_coeffs(D, s, mid),
        ]
    )


def iterated_deriv_series(C, m):
    """The m-th derivative w -> sum D^m(C)_n w^n of the power series."""
    return Lambda(w, tsum(terms(iterated_deriv_coeffs(C, m), w)))


@Theorem(
    ForAll(
        [C, rho, m, z],
        rho > 0,
        rseq.is_summable(majorant(C, rho)),
        m >= 0,
        norm(z) < rho,
        has_deriv_at(
            iterated_deriv_series(C, m),
            tsum(terms(iterated_deriv_coeffs(C, m + 1), z)),
            z,
        ),
    )
)
def has_deriv_at_iterated_deriv_series(l):
    """Bak & Newman Corollary 2.10: a power series has derivatives of every
    order inside its radius, and the m-th is again a power series."""
    C, rho, m, z = l.fixes()
    positive, summable, hm, inside = l.intros()
    D = iterated_deriv_coeffs(C, m)
    # Work on the disc of radius (|z| + rho) / 2, where D converges absolutely.
    l.have(norm(z) >= 0, by=[norm_nonneg(z)])
    s = (norm(z) + rho) / 2
    lo = l.have(RealVal(0) <= s, by=[])
    hi = l.have(s < rho, by=[])
    l.specialize(
        is_summable_majorant_iterated_deriv_coeffs, C, rho, m, summable, hm, s, lo, hi
    )
    l.have(
        has_deriv_at(iterated_deriv_series(C, m), tsum(derivative_terms(D, z)), z),
        by=[has_deriv_at_tsum(D, s, z)],
    )
    l.have(
        tsum(derivative_terms(D, z)) == tsum(terms(deriv_coeffs(D), z)),
        by=[
            has_sum_derivative_terms(D, s, z),
            tsum_eq(derivative_terms(D, z), tsum(terms(deriv_coeffs(D), z))),
        ],
    )
    l.auto(by=[iterated_deriv_coeffs_succ(C, m)])


a_, b_ = Ints("a_ b_")
p_, q_, pq_ = Reals("p_ q_ pq_")
_real_scale_scale = ForAll(
    [p_, q_, pq_, z],
    pq_ == q_ * p_,
    Complex.C(p_, 0) * (Complex.C(q_, 0) * z) == Complex.C(pq_, 0) * z,
).by(mul.defn)
_to_real_mul = ForAll([a_, b_], ToReal(a_ * b_) == ToReal(a_) * ToReal(b_)).by()


@Theorem(
    ForAll([n, z], n >= 0, nat(fact(n)) * (nat(n + 1) * z) == nat(fact(n + 1)) * z)
)
def _nat_fact_succ(l):
    j, u = l.fixes()
    l.intro()
    l.have(fact(j + 1) == (j + 1) * fact(j), by=[fact.defn(j + 1)])
    l.have(
        ToReal(fact(j + 1)) == ToReal(j + 1) * ToReal(fact(j)),
        by=[_to_real_mul(j + 1, fact(j))],
    )
    l.auto(
        by=[_real_scale_scale(ToReal(fact(j)), ToReal(j + 1), ToReal(fact(j + 1)), u)]
    )


@Theorem(
    ForAll(
        [C, m],
        m >= 0,
        ForAll(
            n,
            n >= 0,
            nat(fact(n)) * iterated_deriv_coeffs(C, m)[n]
            == nat(fact(n + m)) * C[n + m],
        ),
    )
)
def fact_mul_iterated_deriv_coeffs(l):
    """n! D^m(C)_n = (n + m)! C_(n+m)."""
    C, m = l.fixes()
    l.intro()
    l.induct(m, using=int_.induct_nat)
    i = l.fix()
    l.intro()
    l.auto(by=[iterated_deriv_coeffs.defn(C, 0)])
    j = l.fix()
    l.intros()
    i = l.fix()
    l.intro()
    D = iterated_deriv_coeffs(C, j)
    l.have(
        nat(fact(i + 1)) * D[i + 1] == nat(fact(i + 1 + j)) * C[i + 1 + j],
        by=[],
    )
    l.auto(by=[iterated_deriv_coeffs_succ(C, j), _nat_fact_succ(i, D[i + 1])])


@Theorem(
    ForAll(
        [C, m],
        m >= 0,
        iterated_deriv_series(C, m)[zero] == nat(fact(m)) * C[m],
    )
)
def iterated_deriv_series_zero(l):
    """Bak & Newman Corollary 2.11: the m-th derivative at 0 is m! C_m."""
    C, m = l.fixes()
    l.intro()
    D = iterated_deriv_coeffs(C, m)
    l.have(
        tsum(terms(D, zero)) == D[0],
        by=[has_sum_terms_zero(D), tsum_eq(terms(D, zero), D[0])],
    )
    l.have(
        nat(fact(0)) * D[0] == nat(fact(m)) * C[m],
        by=[fact_mul_iterated_deriv_coeffs(C, m)],
    )
    l.auto(by=[fact.defn(0), one_mul(D[0])])
