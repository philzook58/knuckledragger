"""Term-by-term differentiation of power series (Bak & Newman Theorem 2.9).

The proof uses the slope form of the derivative from `deriv`: with the divided
differences D_n(w, z) = w^(n-1) + w^(n-2) z + ... + z^(n-1), the increment is
f(w) - f(z) = (w - z) sum C_n D_n(w, z), and the slope is continuous at z
because |D_n(w, z) - D_n(z, z)| <= |w - z| n^2 r^(n-2) is summable against
|C_n| inside the radius. D_n(z, z) = n z^(n-1) gives the derivative.
"""

from kdrag import Complex, Theorem, define
from kdrag.smt import (
    And,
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
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real.complex import mul_comm
from kdrag.theories.real import rseq
from kdrag.contrib.analysis.power_series_derivative import (
    is_summable_mul_n_of_lt,
    is_summable_smul,
)
from kdrag.contrib.analysis.powerseries import power_series_at, pownat_nonneg
from kdrag.contrib.analysis.series import has_sum_smul, is_summable_of_eventually_abs_le
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    add,
    mul,
    norm,
    norm_add_le,
    norm_mul,
    norm_nonneg,
    norm_zero as norm_zero_c,
    sub,
)
from kdrag.contrib.complex.cseries import (
    has_sum as cseries_has_sum,
    has_sum_congr_nonneg,
    has_sum_mul_left,
    has_sum_sub,
    has_sum_tsum,
    has_sum_unique,
    is_summable,
    is_summable_of_norm,
    norm_le_of_has_sum,
    tsum,
    tsum_eq,
)
from kdrag.contrib.complex.cont import cont_within_at
from kdrag.contrib.complex.deriv import (
    has_deriv_at,
    has_deriv_at_of_factorization_near,
    plane,
)
from kdrag.contrib.complex.topology import dist
from kdrag.contrib.complex.powerseries import (
    _exists_div,
    _mul_le_mul_left,
    _mul_lt_mul_right,
    cpow,
    majorant,
    terms,
    norm_cpow,
    pownat_le_pownat,
    pownat_succ_of_ne_zero,
)

w, z, W, Z, P, Q = Consts("w z W Z P Q", Complex)
n, j = Ints("n j")
r, s, x = Reals("r s x")
zero, one = Complex.C(0, 0), Complex.C(1, 0)

dd = Function("C.dd", Complex, Complex, IntSort(), Complex)
dd = define("C.dd", [w, z, n], If(n <= 0, zero, cpow(w, n - 1) + z * dd(w, z, n - 1)))

# Ring identities, proved on coordinates.
_expand = ForAll(
    [w, z, W, P], (w - z) * (W + z * P) == (w * W - z * W) + z * ((w - z) * P)
).by(add.defn, sub.defn, mul.defn)
_collapse = ForAll([w, z, W, Z], (w * W - z * W) + z * (W - Z) == w * W - z * Z).by(
    add.defn, sub.defn, mul.defn
)
_sub_self_mul = ForAll([w, z], one - one == (w - z) * zero).by(sub.defn, mul.defn)
_diff_split = ForAll(
    [W, Z, z, P, Q], (W + z * P) - (Z + z * Q) == (W - Z) + z * (P - Q)
).by(add.defn, sub.defn, mul.defn)


@Theorem(ForAll([w, z, n], n >= 0, cpow(w, n) - cpow(z, n) == (w - z) * dd(w, z, n)))
def sub_cpow_eq_mul_dd(l):
    """w^n - z^n = (w - z) D_n(w, z)."""
    w, z, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[cpow.defn(w, 0), cpow.defn(z, 0), dd.defn(w, z, 0), _sub_self_mul(w, z)])
    j = l.fix()
    l.intros()
    W, Z, P = cpow(w, j), cpow(z, j), dd(w, z, j)
    # (w - z)(w^j + z D_j) = (w w^j - z w^j) + z (w^j - z^j) = w^(j+1) - z^(j+1).
    l.have(dd(w, z, j + 1) == W + z * P, by=[dd.defn(w, z, j + 1)])
    l.have(cpow(w, j + 1) == w * W, by=[cpow.defn(w, j + 1)])
    l.have(cpow(z, j + 1) == z * Z, by=[cpow.defn(z, j + 1)])
    l.auto(by=[_expand(w, z, W, P), _collapse(w, z, W, Z)])


def nat(n):
    """The integer n as a complex number."""
    return Complex.C(ToReal(n), 0) if not isinstance(n, int) else Complex.C(n, 0)


_comm_scale = ForAll(
    [z, P, x], z * (Complex.C(x, 0) * P) == Complex.C(x, 0) * (z * P)
).by(mul.defn)
_add_scale = ForAll([W, x], W + Complex.C(x, 0) * W == Complex.C(x + 1, 0) * W).by(
    add.defn, mul.defn
)


@Theorem(ForAll([z, n], n >= 0, dd(z, z, n) == nat(n) * cpow(z, n - 1)))
def dd_self(l):
    """D_n(z, z) = n z^(n-1)."""
    z, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[dd.defn(z, z, 0), cpow.defn(z, -1), mul.defn(nat(0), one)])
    j = l.fix()
    l.intros()
    W, Q = cpow(z, j), cpow(z, j - 1)
    l.have(dd(z, z, j + 1) == W + z * (nat(j) * Q), by=[dd.defn(z, z, j + 1)])
    l.cases(j == 0)
    with l:
        # D_1(z, z) = 1 = 1 z^0.
        l.auto(by=[cpow.defn(z, 0), cpow.defn(z, -1), mul.defn, add.defn])
    with l:
        # z z^(j-1) = z^j, so z^j + j z^j = (j + 1) z^j.
        l.have(z * Q == W, by=[cpow.defn(z, j)])
        l.auto(by=[_comm_scale(z, Q, ToReal(j)), _add_scale(W, ToReal(j))])


a, b, c, e = Reals("a b c e")
_mul_le_mul = ForAll([a, b, c, e], a >= 0, c >= 0, a <= b, c <= e, a * c <= b * e).by()


def _in_disc(w, z, r):
    return [r > 0, norm(w) <= r, norm(z) <= r]


@Theorem(
    ForAll(
        [w, z, r, n],
        *_in_disc(w, z, r),
        n >= 0,
        norm(dd(w, z, n)) <= ToReal(n) * real.pownat(r, n - 1),
    )
)
def norm_dd_le(l):
    """|D_n(w, z)| <= n r^(n-1) for |w|, |z| <= r."""
    w, z, r, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[dd.defn(w, z, 0), norm_zero_c])
    j = l.fix()
    l.intros()
    W, D = cpow(w, j), dd(w, z, j)
    bound = ToReal(j) * real.pownat(r, j - 1)
    # |w^j + z D_j| <= |w|^j + |z| |D_j| <= r^j + r (j r^(j-1)) = (j + 1) r^j.
    l.have(dd(w, z, j + 1) == W + z * D, by=[dd.defn(w, z, j + 1)])
    l.have(
        norm(W) <= real.pownat(r, j),
        by=[norm_cpow(w, j), pownat_le_pownat(norm(w), r, j), norm_nonneg(w)],
    )
    l.have(
        norm(z) * norm(D) <= r * bound,
        by=[_mul_le_mul(norm(z), r, norm(D), bound), norm_nonneg(z), norm_nonneg(D)],
    )
    l.have(
        r * bound == ToReal(j) * real.pownat(r, j),
        by=[pownat_succ_of_ne_zero(r, j - 1)],
    )
    l.auto(by=[norm_add_le(W, z * D), norm_mul(z, D)])


def _sq(n):
    return ToReal(n) * ToReal(n)


_sum_bound = ForAll(
    [a, b, x],
    a >= 0,
    b >= 0,
    x >= 0,
    a * (x * b) + a * (x * x * b) <= a * ((x + 1) * (x + 1) * b),
).by()


@Theorem(
    ForAll(
        [w, z, r, n],
        *_in_disc(w, z, r),
        n >= 0,
        norm(dd(w, z, n) - dd(z, z, n))
        <= norm(w - z) * (_sq(n) * real.pownat(r, n - 2)),
    )
)
def norm_dd_sub_le(l):
    """|D_n(w, z) - D_n(z, z)| <= |w - z| n^2 r^(n-2) for |w|, |z| <= r."""
    w, z, r, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[dd.defn(w, z, 0), dd.defn(z, z, 0), sub.defn(zero, zero), norm_zero_c])
    j = l.fix()
    l.intros()
    W, Z, Pw, Pz = cpow(w, j), cpow(z, j), dd(w, z, j), dd(z, z, j)
    d = norm(w - z)
    l.have(d >= 0, by=[norm_nonneg(w - z)])
    # D_(j+1)(w, z) - D_(j+1)(z, z) = (w^j - z^j) + z (D_j(w, z) - D_j(z, z)).
    l.have(
        dd(w, z, j + 1) - dd(z, z, j + 1) == (W - Z) + z * (Pw - Pz),
        by=[dd.defn(w, z, j + 1), dd.defn(z, z, j + 1), _diff_split(W, Z, z, Pw, Pz)],
    )
    l.cases(j == 0)
    with l:
        # Both D_1 are 1, so the difference vanishes; the bound is nonnegative.
        l.have(
            (W - Z) + z * (Pw - Pz) == zero,
            by=[
                dd.defn(w, z, 0),
                dd.defn(z, z, 0),
                cpow.defn(w, 0),
                cpow.defn(z, 0),
                sub.defn,
                mul.defn,
                add.defn,
            ],
        )
        l.have(
            real.pownat(r, j + 1 - 2) > 0,
            by=[real.pownat.defn(r, -1), real.pownat_zero(r)],
        )
        l.auto(by=[norm_zero_c])
    with l:
        power = real.pownat(r, j - 1)
        l.have(power >= 0, by=[pownat_nonneg(r, j - 1)])
        # |w^j - z^j| = |w - z| |D_j(w, z)| <= |w - z| j r^(j-1).
        l.have(
            norm(W - Z) <= d * (ToReal(j) * power),
            by=[
                sub_cpow_eq_mul_dd(w, z, j),
                norm_mul(w - z, Pw),
                norm_dd_le(w, z, r, j),
                norm_nonneg(Pw),
                _mul_le_mul(d, d, norm(Pw), ToReal(j) * power),
            ],
        )
        # |z (D_j(w, z) - D_j(z, z))| <= r |w - z| j^2 r^(j-2) = |w - z| j^2 r^(j-1).
        inner = d * (_sq(j) * real.pownat(r, j - 2))
        l.have(
            norm(z * (Pw - Pz)) <= r * inner,
            by=[
                norm_mul(z, Pw - Pz),
                norm_nonneg(z),
                norm_nonneg(Pw - Pz),
                _mul_le_mul(norm(z), r, norm(Pw - Pz), inner),
            ],
        )
        l.have(r * inner == d * (_sq(j) * power), by=[pownat_succ_of_ne_zero(r, j - 2)])
        l.have(
            d * (ToReal(j) * power) + d * (_sq(j) * power) <= d * (_sq(j + 1) * power),
            by=[_sum_bound(d, power, ToReal(j))],
        )
        l.auto(by=[norm_add_le(W - Z, z * (Pw - Pz))])


C = Consts("C", cseq.CSeq)[0]
rho = Reals("rho")[0]


def _weighted(A, x):
    """The real series n A_n x^n."""
    return Lambda(n, ToReal(n) * A[n] * real.pownat(x, n))


@Theorem(
    ForAll(
        [C, r, rho],
        RealVal(0) <= r,
        r < rho,
        rseq.is_summable(majorant(C, rho)),
        rseq.is_summable(Lambda(n, _sq(n) * norm(C[n]) * real.pownat(r, n))),
    )
)
def is_summable_sq_majorant(l):
    """Inside the radius, sum n^2 |C_n| r^n converges."""
    C, r, rho = l.fixes()
    l.intros()
    sizes = Lambda(n, norm(C[n]))
    middle = (r + rho) / 2
    # Apply the real differentiation lemma twice: rho -> middle -> r.
    l.have(power_series_at(sizes, rho) == majorant(C, rho))
    with l:
        l.ext()
        l.fix()
        l.auto()
    l.have(
        rseq.is_summable(_weighted(sizes, middle)),
        by=[
            is_summable_mul_n_of_lt(sizes, middle, rho),
            real.abs.defn(middle),
            real.abs.defn(rho),
        ],
    )
    once = Lambda(n, ToReal(n) * sizes[n])
    l.have(power_series_at(once, middle) == _weighted(sizes, middle))
    with l:
        l.ext()
        l.fix()
        l.auto()
    l.have(
        rseq.is_summable(_weighted(once, r)),
        by=[
            is_summable_mul_n_of_lt(once, r, middle),
            real.abs.defn(middle),
            real.abs.defn(r),
        ],
    )
    l.have(_weighted(once, r) == Lambda(n, _sq(n) * norm(C[n]) * real.pownat(r, n)))
    with l:
        l.ext()
        l.fix()
        l.auto()
    l.auto()


def _setting(C, rho, r):
    return [r > 0, r < rho, rseq.is_summable(majorant(C, rho))]


def _sq_majorant(C, r, k):
    """The real series n^2 |C_n| r^(n-k)."""
    return Lambda(n, _sq(n) * norm(C[n]) * real.pownat(r, n - k))


@Theorem(
    ForAll(
        [C, rho, r],
        *_setting(C, rho, r),
        And(
            rseq.is_summable(_sq_majorant(C, r, 1)),
            rseq.is_summable(_sq_majorant(C, r, 2)),
        ),
    )
)
def is_summable_sq_majorant_shifted(l):
    """n^2 |C_n| r^(n-1) and n^2 |C_n| r^(n-2) are rescalings of n^2 |C_n| r^n."""
    C, rho, r = l.fixes()
    l.intros()
    full = _sq_majorant(C, r, 0)
    l.have(rseq.is_summable(full), by=[is_summable_sq_majorant(C, r, rho)])
    l.split()
    for k_, scale in ((1, 1 / r), (2, 1 / (r * r))):
        with l:
            l.have(
                rseq.is_summable(rseq.smul(scale, full)),
                by=[is_summable_smul(full, scale)],
            )
            l.have(rseq.smul(scale, full) == _sq_majorant(C, r, k_))
            with l:
                l.ext()
                i = l.fix()
                facts = [rseq.smul.defn(scale, full), pownat_succ_of_ne_zero(r, i - 1)]
                if k_ == 2:
                    facts.append(pownat_succ_of_ne_zero(r, i - 2))
                l.auto(by=facts)
            l.auto()


def slope_terms(C, w, z):
    """The terms C_n D_n(w, z) of the slope series."""
    return Lambda(n, C[n] * dd(w, z, n))


@Theorem(
    ForAll(
        [C, rho, r, w, z],
        *_setting(C, rho, r),
        norm(w) <= r,
        norm(z) <= r,
        is_summable(slope_terms(C, w, z)),
    )
)
def is_summable_slope_terms(l):
    """|C_n D_n(w, z)| <= n^2 |C_n| r^(n-1), a summable majorant."""
    C, rho, r, w, z = l.fixes()
    l.intros()
    sizes = Lambda(n, norm(slope_terms(C, w, z)[n]))
    bound = _sq_majorant(C, r, 1)
    l.have(rseq.is_summable(bound), by=[is_summable_sq_majorant_shifted(C, rho, r)])
    l.have(ForAll(n, n >= 0, real.abs(sizes[n]) <= bound[n]))
    with l:
        i = l.fix()
        l.intro()
        term = C[i] * dd(w, z, i)
        l.have(
            real.abs(norm(term)) == norm(C[i]) * norm(dd(w, z, i)),
            by=[
                norm_mul(C[i], dd(w, z, i)),
                norm_nonneg(term),
                real.abs.defn(norm(term)),
            ],
        )
        l.cases(i == 0)
        with l:
            l.auto(by=[dd.defn(w, z, 0), norm_zero_c])
        with l:
            # |C_i| |D_i| <= |C_i| i r^(i-1) <= |C_i| i^2 r^(i-1).
            power = real.pownat(r, i - 1)
            l.have(power >= 0, by=[pownat_nonneg(r, i - 1)])
            l.have(norm(dd(w, z, i)) <= ToReal(i) * power, by=[norm_dd_le(w, z, r, i)])
            l.have(ToReal(i) * power <= _sq(i) * power, by=[])
            l.auto(
                by=[
                    norm_nonneg(C[i]),
                    _mul_le_mul(
                        norm(C[i]), norm(C[i]), norm(dd(w, z, i)), _sq(i) * power
                    ),
                ]
            )
    l.have(
        rseq.is_summable(sizes), by=[is_summable_of_eventually_abs_le(sizes, bound, 0)]
    )
    l.auto(by=[is_summable_of_norm(slope_terms(C, w, z))])


@Theorem(
    ForAll(
        [C, rho, r, w],
        *_setting(C, rho, r),
        norm(w) <= r,
        is_summable(terms(C, w)),
    )
)
def is_summable_terms_of_le(l):
    """|C_n w^n| <= |C_n| rho^n inside the disc."""
    C, rho, r, w = l.fixes()
    l.intros()
    sizes = Lambda(n, norm(terms(C, w)[n]))
    l.have(ForAll(n, n >= 0, real.abs(sizes[n]) <= majorant(C, rho)[n]))
    with l:
        i = l.fix()
        l.intro()
        term = terms(C, w)[i]
        l.auto(
            by=[
                norm_mul(C[i], cpow(w, i)),
                norm_cpow(w, i),
                norm_nonneg(term),
                norm_nonneg(C[i]),
                norm_nonneg(w),
                real.abs.defn(norm(term)),
                pownat_le_pownat(norm(w), rho, i),
                pownat_nonneg(norm(w), i),
                _mul_le_mul(
                    norm(C[i]), norm(C[i]), real.pownat(norm(w), i), real.pownat(rho, i)
                ),
            ]
        )
    l.have(
        rseq.is_summable(sizes),
        by=[is_summable_of_eventually_abs_le(sizes, majorant(C, rho), 0)],
    )
    l.auto(by=[is_summable_of_norm(terms(C, w))])


_mul_sub = ForAll([P, W, Z], P * W - P * Z == P * (W - Z)).by(sub.defn, mul.defn)
_mul_left_comm = ForAll([P, w, Q], P * (w * Q) == w * (P * Q)).by(mul.defn)


@Theorem(
    ForAll(
        [C, rho, r, w, z],
        *_setting(C, rho, r),
        norm(w) <= r,
        norm(z) <= r,
        tsum(terms(C, w)) - tsum(terms(C, z)) == (w - z) * tsum(slope_terms(C, w, z)),
    )
)
def tsum_sub_eq_mul_slope(l):
    """f(w) - f(z) = (w - z) sum C_n D_n(w, z)."""
    C, rho, r, w, z = l.fixes()
    l.intros()
    tw, tz, sl = terms(C, w), terms(C, z), slope_terms(C, w, z)
    for series, facts in (
        (tw, [is_summable_terms_of_le(C, rho, r, w)]),
        (tz, [is_summable_terms_of_le(C, rho, r, z)]),
        (sl, [is_summable_slope_terms(C, rho, r, w, z)]),
    ):
        l.have(cseries_has_sum(series, tsum(series)), by=[*facts, has_sum_tsum(series)])
    diff = Lambda(n, tw[n] - tz[n])
    scaled = Lambda(n, (w - z) * sl[n])
    l.have(
        cseries_has_sum(diff, tsum(tw) - tsum(tz)),
        by=[has_sum_sub(tw, tz, tsum(tw), tsum(tz))],
    )
    l.have(
        cseries_has_sum(scaled, (w - z) * tsum(sl)),
        by=[has_sum_mul_left(sl, w - z, tsum(sl))],
    )
    # Termwise C_n w^n - C_n z^n = C_n (w - z) D_n = (w - z) (C_n D_n).
    l.have(ForAll(n, n >= 0, diff[n] == scaled[n]))
    with l:
        i = l.fix()
        l.intro()
        l.auto(
            by=[
                _mul_sub(C[i], cpow(w, i), cpow(z, i)),
                sub_cpow_eq_mul_dd(w, z, i),
                _mul_left_comm(C[i], w - z, dd(w, z, i)),
            ]
        )
    l.have(
        cseries_has_sum(scaled, tsum(tw) - tsum(tz)),
        by=[has_sum_congr_nonneg(diff, scaled, tsum(tw) - tsum(tz))],
    )
    l.auto(by=[has_sum_unique(scaled, tsum(tw) - tsum(tz), (w - z) * tsum(sl))])


K = Reals("K")[0]


@Theorem(
    ForAll(
        [C, rho, r, w, z, K],
        *_setting(C, rho, r),
        norm(w) <= r,
        norm(z) <= r,
        rseq.has_sum(_sq_majorant(C, r, 2), K),
        norm(tsum(slope_terms(C, w, z)) - tsum(slope_terms(C, z, z)))
        <= norm(w - z) * K,
    )
)
def norm_slope_sub_le(l):
    """|s(w) - s(z)| <= |w - z| sum n^2 |C_n| r^(n-2)."""
    C, rho, r, w, z, K = l.fixes()
    l.intros()
    sw, sz = slope_terms(C, w, z), slope_terms(C, z, z)
    for series, facts in (
        (sw, [is_summable_slope_terms(C, rho, r, w, z)]),
        (sz, [is_summable_slope_terms(C, rho, r, z, z)]),
    ):
        l.have(cseries_has_sum(series, tsum(series)), by=[*facts, has_sum_tsum(series)])
    diff = Lambda(n, sw[n] - sz[n])
    l.have(
        cseries_has_sum(diff, tsum(sw) - tsum(sz)),
        by=[has_sum_sub(sw, sz, tsum(sw), tsum(sz))],
    )
    d = norm(w - z)
    bound = rseq.smul(d, _sq_majorant(C, r, 2))
    l.have(rseq.has_sum(bound, d * K), by=[has_sum_smul(_sq_majorant(C, r, 2), d, K)])
    # Termwise |C_n (D_n(w, z) - D_n(z, z))| <= |C_n| |w - z| n^2 r^(n-2).
    l.have(ForAll(n, n >= 0, norm(diff[n]) <= bound[n]))
    with l:
        i = l.fix()
        l.intro()
        gap = dd(w, z, i) - dd(z, z, i)
        estimate = d * (_sq(i) * real.pownat(r, i - 2))
        l.have(diff[i] == C[i] * gap, by=[_mul_sub(C[i], dd(w, z, i), dd(z, z, i))])
        l.have(norm(gap) <= estimate, by=[norm_dd_sub_le(w, z, r, i)])
        l.have(
            norm(C[i]) * norm(gap) <= norm(C[i]) * estimate,
            by=[
                norm_nonneg(C[i]),
                norm_nonneg(gap),
                _mul_le_mul(norm(C[i]), norm(C[i]), norm(gap), estimate),
            ],
        )
        l.auto(by=[norm_mul(C[i], gap), rseq.smul.defn(d, _sq_majorant(C, r, 2))])
    l.auto(by=[norm_le_of_has_sum(diff, tsum(sw) - tsum(sz), bound, d * K)])


eps = Reals("eps")[0]


def slope(C, z):
    """w -> sum C_n D_n(w, z), the slope of f at z."""
    return Lambda(w, tsum(slope_terms(C, w, z)))


_add_sub_cancel = ForAll([z, w], z + (w - z) == w).by(add.defn, sub.defn)


@Theorem(
    ForAll(
        [C, rho, r, z],
        *_setting(C, rho, r),
        norm(z) < r,
        cont_within_at(slope(C, z), plane, z),
    )
)
def cont_within_at_slope(l):
    """The slope is Lipschitz at z on the disc |w| <= r, hence continuous."""
    C, rho, r, z = l.fixes()
    positive, below, summable, inside = l.intros()
    majorant2 = _sq_majorant(C, r, 2)
    l.have(rseq.is_summable(majorant2), by=[is_summable_sq_majorant_shifted(C, rho, r)])
    K, sums = l.obtain(
        l.have(
            Exists(x, rseq.has_sum(majorant2, x)), by=[rseq.is_summable.defn(majorant2)]
        )
    )
    l.unfold(cont_within_at)
    e = l.fix()
    l.intro()
    # Stay in the disc (radius r - |z|) and below e / (|K| + 1).
    scale = real.abs(K) + 1
    l.have(scale > 0, by=[real.abs.defn(K)])
    step, spec = l.obtain(Exists(x, x * scale == e), by=[_exists_div(scale, e)])
    l.have(step > 0, by=[])
    gap = r - norm(z)
    radius = If(gap <= step, gap, step)
    l.exists(radius)
    l.split()
    l.auto()
    point = l.fix()
    l.intros()
    d = norm(point - z)
    l.have(d < radius, by=[dist.defn(point, z)])
    l.have(d >= 0, by=[norm_nonneg(point - z)])
    l.have(norm(point) <= r, by=[norm_add_le(z, point - z), _add_sub_cancel(z, point)])
    l.have(
        norm(tsum(slope_terms(C, point, z)) - tsum(slope_terms(C, z, z))) <= d * K,
        by=[norm_slope_sub_le(C, rho, r, point, z, K), norm_nonneg(z)],
    )
    # |w - z| K <= |w - z| (|K| + 1) < step (|K| + 1) = e.
    l.have(d * K <= d * scale, by=[real.abs.defn(K), _mul_le_mul_left(d, K, scale)])
    l.have(d * scale < step * scale, by=[_mul_lt_mul_right(d, step, scale)])
    l.auto(
        by=[
            dist.defn(slope(C, z)[point], slope(C, z)[z]),
        ]
    )


def derivative_terms(C, z):
    """The differentiated terms n C_n z^(n-1)."""
    return Lambda(n, C[n] * (nat(n) * cpow(z, n - 1)))


@Theorem(
    ForAll(
        [C, rho, z],
        rho > 0,
        rseq.is_summable(majorant(C, rho)),
        norm(z) < rho,
        has_deriv_at(Lambda(w, tsum(terms(C, w))), tsum(derivative_terms(C, z)), z),
    )
)
def has_deriv_at_tsum(l):
    """Bak & Newman Theorem 2.9: inside the disc of absolute convergence,
    f(z) = sum C_n z^n is differentiable with f'(z) = sum n C_n z^(n-1)."""
    C, rho, z = l.fixes()
    positive, summable, inside = l.intros()
    f = Lambda(w, tsum(terms(C, w)))
    r = (norm(z) + rho) / 2
    l.have(norm(z) >= 0, by=[norm_nonneg(z)])
    l.have(r > 0, by=[])
    l.have(norm(z) < r, by=[])
    l.have(r < rho, by=[])
    gap = r - norm(z)
    # Slope form: f(w) - f(z) = s(w) (w - z) near z, with s continuous at z.
    l.have(
        cont_within_at(slope(C, z), plane, z), by=[cont_within_at_slope(C, rho, r, z)]
    )
    l.have(ForAll(w, dist(w, z) < gap, f[w] - f[z] == slope(C, z)[w] * (w - z)))
    with l:
        point = l.fix()
        l.intro()
        l.have(
            norm(point) <= r,
            by=[
                dist.defn(point, z),
                norm_add_le(z, point - z),
                _add_sub_cancel(z, point),
            ],
        )
        l.auto(
            by=[
                tsum_sub_eq_mul_slope(C, rho, r, point, z),
                mul_comm(point - z, tsum(slope_terms(C, point, z))),
            ]
        )
    l.have(
        has_deriv_at(f, slope(C, z)[z], z),
        by=[has_deriv_at_of_factorization_near(f, slope(C, z), z, gap)],
    )
    # s(z) = sum C_n D_n(z, z) = sum n C_n z^(n-1).
    at_z = slope_terms(C, z, z)
    l.have(
        cseries_has_sum(at_z, tsum(at_z)),
        by=[is_summable_slope_terms(C, rho, r, z, z), has_sum_tsum(at_z)],
    )
    l.have(ForAll(n, n >= 0, at_z[n] == derivative_terms(C, z)[n]))
    with l:
        i = l.fix()
        l.intro()
        l.auto(by=[dd_self(z, i)])
    l.have(
        cseries_has_sum(derivative_terms(C, z), tsum(at_z)),
        by=[has_sum_congr_nonneg(at_z, derivative_terms(C, z), tsum(at_z))],
    )
    l.auto(by=[tsum_eq(derivative_terms(C, z), tsum(at_z))])
