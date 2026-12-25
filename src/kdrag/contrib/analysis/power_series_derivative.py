"""Convergence and differentiation of the formal derivatives of power series."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    ArraySort,
    Const,
    Exists,
    ForAll,
    If,
    IntSort,
    IntVal,
    Ints,
    Lambda,
    Or,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.int as int_
import kdrag.real as real
from kdrag.real import rseq
from kdrag.real.cont import has_lim_at_add, has_lim_at_mul

from ._int_recursion import int_recursion
from .cont import (
    cont_on,
    cont_within_at,
    cont_within_at_of_cont_at,
    has_lim_at_congr,
    has_lim_at_const,
    has_lim_at_id,
)
from .deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_id,
    quot,
)
from .diff_limit import _approximants, differentiable_limit_theorem
from .funseq import (
    A,
    F,
    f,
    exists_uniform_lim_cutoff,
    has_uniform_lim_on,
    has_pointwise_lim_on,
)
from .compact import is_compact, is_compact_icc

from .powerseries import (
    abs_pownat_eq_scaled,
    exists_abs_term_lt_of_summable,
    has_pointwise_sum_on_of_summable_at,
    power_series_abs_summable_of_summable,
    power_series_at,
    power_series_has_sum_at,
    power_series_uniform_of_summable_endpoints,
    has_pointwise_sum_on_of_has_uniform_sum_on,
    power_series_sum,
    power_series_terms,
    power_series_uniform_on_compact,
    pownat_mul,
    pownat_nonneg,
)
from .funseries import (
    cont_on_of_has_uniform_sum_on,
    has_pointwise_sum_on,
    has_uniform_sum_on,
    partial_sum_succ,
    partial_sum_zero,
    partial_sums,
)
from .series import (
    has_sum_congr_nonneg,
    has_sum_of_shift,
    has_sum_smul,
    geom_power_bound,
    has_sum_geom,
    is_summable_of_abs,
    is_summable_of_eventually_abs_le,
)

a = rseq.a
n, order = Ints("n order")
x, y, c, L, lo, hi = Reals("x y c L lo hi")


deriv_coefficients = define(
    "analysis.deriv_coefficients",
    [a],
    Lambda(n, ToReal(n + 1) * a[n + 1]),
)


@Theorem(ForAll([a, n], deriv_coefficients(a)[n] == ToReal(n + 1) * a[n + 1]))
def deriv_coefficients_at(l):
    a, n = l.fixes()
    l.rw(deriv_coefficients.defn(a))
    l.auto(by=[])


@Theorem(ForAll([a, c], rseq.is_summable(a), rseq.is_summable(rseq.smul(c, a))))
def is_summable_smul(l):
    a, c = l.fixes()
    l.unfold(rseq.is_summable)
    total, _ = l.obtain(l.intro())
    l.exists(c * total)
    l.unfold(rseq.has_sum)
    l.auto(
        by=[
            rseq.has_sum.defn(a, total),
            rseq.cumsum_smul(a, c),
            rseq.has_lim_smul(rseq.cumsum(a), total, c),
        ]
    )


@Theorem(
    ForAll(
        [a, x, n],
        n >= 0,
        real.abs(power_series_at(deriv_coefficients(a), x)[n])
        == ToReal(n + 1) * real.abs(a[n + 1]) * real.abs(real.pownat(x, n)),
    )
)
def _abs_differentiated_term(l):
    a, x, n = l.fixes()
    l.intro()
    l.unfold(deriv_coefficients)
    count, coeff, power = ToReal(n + 1), a[n + 1], real.pownat(x, n)
    l.auto(
        by=[
            real.abs_mul(count, coeff),
            real.abs.defn(count),
            real.abs_mul(count * coeff, power),
        ]
    )


@Theorem(
    ForAll(
        [a, x, y],
        real.abs(x) < real.abs(y),
        rseq.is_summable(power_series_at(a, y)),
        rseq.is_summable(power_series_at(deriv_coefficients(a), x)),
    )
)
def differentiated_power_series_summable(l):
    """Abbott 6.5.6. A strictly smaller radius absorbs the factor n + 1."""
    a, x, y = l.fixes()
    _, summable = l.intros()
    endpoint = power_series_at(a, y)
    differentiated = power_series_at(deriv_coefficients(a), x)
    one_positive = l.have(RealVal(1) > 0, by=[])
    cutoff, small = l.obtain(
        l.specialize(
            exists_abs_term_lt_of_summable, endpoint, 1, summable, one_positive
        )
    )
    # Split t^n into s^n * r^n. The first factor absorbs n + 1.
    t = real.abs(x / y)
    r = (1 + t) / 2
    s = t / r
    l.have(real.abs(y) > 0, by=[real.abs_pos(x)])
    l.have(y != 0, by=[real.abs_pos_iff(y)])
    l.have(t < 1, by=[real.abs_div(x, y), real.abs_pos_iff(y)])
    l.have(t >= 0, by=[real.abs_pos(x / y)])
    l.have(r > 0, by=[])
    l.have(0 <= s, by=[])
    l.have(s < 1, by=[])
    l.have(s * r == t, by=[])
    scale = 1 / (real.abs(y) * (1 - s))
    geom = rseq.geom(r)
    majorant = rseq.smul(scale, geom)
    l.have(rseq.is_summable(geom))
    with l:
        l.unfold(rseq.is_summable)
        l.exists(1 / (1 - r))
        l.auto(by=[has_sum_geom(r), real.abs.defn(r)])

    start = If(cutoff >= 0, cutoff, IntVal(0))
    l.have(ForAll(n, n >= start, real.abs(differentiated[n]) <= majorant[n]))
    with l:
        k = l.fix()
        l.intro()
        l.specialize(small, k + 1)
        count = ToReal(k + 1)
        sx, rx = real.pownat(s, k), real.pownat(r, k)
        xk, yk = real.pownat(x, k), real.pownat(y, k)
        ynext = real.pownat(y, k + 1)
        coeff = a[k + 1]
        l.have(
            real.abs(xk) == real.abs(yk) * sx * rx,
            by=[abs_pownat_eq_scaled(x, y, k), pownat_mul(s, r, k)],
        )
        l.have(
            real.abs(coeff) * (real.abs(y) * real.abs(yk)) <= 1,
            by=[
                real.pownat_succ(y, k),
                real.abs_mul(y, yk),
                real.abs_mul(coeff, ynext),
            ],
        )
        l.have(sx >= 0, by=[pownat_nonneg(s, k)])
        l.have(rx >= 0, by=[pownat_nonneg(r, k)])
        l.have(
            count * sx * (1 - s) <= 1,
            by=[
                geom_power_bound(s, k),
                real.abs.defn(s),
                real.abs.defn(sx),
            ],
        )
        l.have(real.abs(coeff) * real.abs(yk) <= 1 / real.abs(y), by=[])
        l.have(count * sx <= 1 / (1 - s), by=[])
        l.have(
            real.abs(differentiated[k]) == count * real.abs(coeff) * real.abs(xk),
            by=[_abs_differentiated_term(a, x, k)],
        )
        l.auto(
            by=[
                rseq.smul.defn(scale, geom),
                rseq.geom.defn(r),
                real.abs_pos(coeff),
                real.abs_pos(yk),
            ]
        )
    l.auto(
        by=[
            is_summable_smul(geom, scale),
            is_summable_of_eventually_abs_le(differentiated, majorant, start),
        ]
    )


v, w = Reals("v w")


@Theorem(
    ForAll(
        [x, y, v, w],
        y != x,
        v + y * ((w - v) / (y - x)) == (y * w - x * v) / (y - x),
    )
)
def _quot_mul_id_algebra(l):
    l.fixes()
    l.intro()
    l.auto()


@Theorem(
    ForAll(
        [f, x, L],
        has_deriv_at(f, L, x),
        has_deriv_at(Lambda(y, y * f[y]), f[x] + x * L, x),
    )
)
def has_deriv_at_id_mul(l):
    f, p, L = l.fixes()
    l.intro()
    l.unfold(has_deriv_at)
    q = quot(f, p)
    identity = Lambda(x, x)
    term = Lambda(x, f[p])
    source = term + identity * q
    target = quot(Lambda(y, y * f[y]), p)
    # Away from p, expand y*f(y) - p*f(p) as y*(f(y)-f(p)) + (y-p)*f(p).
    congr = ForAll(y, y != p, source[y] == target[y])
    l.have(congr)
    with l:
        point = l.fix()
        l.intro()
        l.have(
            source[point] == f[p] + point * ((f[point] - f[p]) / (point - p)),
            by=[],
        )
        l.have(target[point] == (point * f[point] - p * f[p]) / (point - p), by=[])
        l.auto(by=[_quot_mul_id_algebra(p, point, f[p], f[point])])
    l.have(real.has_lim_at(q, p, L), by=[has_deriv_at.defn(f, L, p)])
    l.have(
        real.has_lim_at(identity * q, p, p * L),
        by=[has_lim_at_mul(identity, q, p, p, L), has_lim_at_id(p)],
    )
    l.have(
        real.has_lim_at(term + identity * q, p, f[p] + p * L),
        by=[
            has_lim_at_add(term, identity * q, p, f[p], p * L),
            has_lim_at_const(f[p], p),
        ],
    )
    l.auto(by=[has_lim_at_congr(source, target, p, f[p] + p * L)])


@Theorem(
    ForAll(
        [n, x],
        n >= 0,
        has_deriv_at(
            Lambda(y, real.pownat(y, n + 1)), ToReal(n + 1) * real.pownat(x, n), x
        ),
    )
)
def has_deriv_at_pownat_succ(l):
    n, p = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        l.have(Lambda(y, real.pownat(y, 0 + 1)) == Lambda(y, y))
        l.ext()
        z = l.fix()
        l.auto(by=[real.pownat_zero(z), real.pownat_succ(z, 0)])
        l.auto(by=[has_deriv_at_id(p), real.pownat_zero(p)])
    with l:
        k = l.fix()
        l.intros()
        lower = Lambda(y, real.pownat(y, k + 1))
        l.have(Lambda(y, real.pownat(y, (k + 1) + 1)) == Lambda(y, y * lower[y]))
        with l:
            l.ext()
            z = l.fix()
            l.auto(by=[real.pownat_succ(z, k + 1)])
        l.auto(
            by=[
                has_deriv_at_id_mul(lower, p, ToReal(k + 1) * real.pownat(p, k)),
                real.pownat_succ(p, k),
            ]
        )


@Theorem(
    ForAll(
        [a, y, A],
        rseq.is_summable(power_series_at(a, y)),
        is_compact(A),
        A <= real.ioo(-real.abs(y), real.abs(y)),
        has_uniform_sum_on(
            power_series_terms(deriv_coefficients(a)),
            power_series_sum(deriv_coefficients(a)),
            A,
        ),
    )
)
def differentiated_power_series_uniform_on_compact(l):
    a, y, A = l.fixes()
    l.intros()
    coeffs = deriv_coefficients(a)
    interior = real.ioo(-real.abs(y), real.abs(y))
    l.have(ForAll(x, interior[x], rseq.is_summable(power_series_at(coeffs, x))))
    with l:
        p = l.fix()
        l.intro()
        l.have(
            real.abs(p) < real.abs(y),
            by=[real.ioo.defn(-real.abs(y), real.abs(y)), real.abs.defn(p)],
        )
        l.auto(by=[differentiated_power_series_summable(a, p, y)])
    l.auto(
        by=[
            has_pointwise_sum_on_of_summable_at(coeffs, interior),
            power_series_uniform_on_compact(
                coeffs, power_series_sum(coeffs), interior, A
            ),
        ]
    )


@Theorem(ForAll(a, power_series_terms(a)[0] == Lambda(x, a[0])))
def _power_series_term_zero(l):
    l.fix()
    l.ext()
    p = l.fix()
    l.unfold(power_series_terms)
    l.beta()
    l.auto(by=[real.pownat_zero(p)])


@Theorem(
    ForAll(
        [a, n, x],
        n >= 0,
        has_deriv_at(
            power_series_terms(a)[n + 1],
            power_series_terms(deriv_coefficients(a))[n][x],
            x,
        ),
    )
)
def has_deriv_at_power_series_term_succ(l):
    a, n, p = l.fixes()
    l.intro()
    l.unfold(power_series_terms)
    l.unfold(deriv_coefficients)
    l.auto(
        by=[
            has_deriv_at_pownat_succ(n, p),
            has_deriv_at_const_mul(
                a[n + 1],
                Lambda(y, real.pownat(y, n + 1)),
                p,
                ToReal(n + 1) * real.pownat(p, n),
            ),
        ]
    )


@Theorem(
    ForAll(
        [a, n, x],
        n >= 0,
        has_deriv_at(
            partial_sums(power_series_terms(a))[n + 1],
            partial_sums(power_series_terms(deriv_coefficients(a)))[n][x],
            x,
        ),
    )
)
def has_deriv_at_power_series_partial_sum(l):
    a, n, p = l.fixes()
    l.intro()
    terms = power_series_terms(a)
    deriv_terms = power_series_terms(deriv_coefficients(a))
    sums, deriv_sums = partial_sums(terms), partial_sums(deriv_terms)
    l.induct(n, using=int_.induct_nat)
    with l:
        l.auto(
            by=[
                partial_sum_succ(terms, 0),
                partial_sum_zero(terms),
                partial_sum_zero(deriv_terms),
                _power_series_term_zero(a),
                has_deriv_at_const(a[0], p),
            ]
        )
    with l:
        k = l.fix()
        l.intros()
        l.rw(partial_sum_succ(terms, k + 1))
        l.rw(partial_sum_succ(deriv_terms, k))
        l.auto(
            by=[
                has_deriv_at_power_series_term_succ(a, k, p),
                has_deriv_at_add(
                    sums[k + 1], terms[k + 1], p, deriv_sums[k][p], deriv_terms[k][p]
                ),
            ]
        )


def _delay_one(F):
    """Offset derivative partial sums by the constant term of the original series."""
    return Lambda(n, If(n > 0, F[n - 1], Lambda(x, RealVal(0))))


@Theorem(
    ForAll(
        [F, f, A], has_uniform_lim_on(F, f, A), has_uniform_lim_on(_delay_one(F), f, A)
    )
)
def _has_uniform_lim_on_delay_one(l):
    F, f, A = l.fixes()
    uniform = l.intro()
    l.unfold(has_uniform_lim_on)
    l.unfold(rseq.eventually)
    eps = l.fix()
    positive = l.intro()
    cutoff, near = l.obtain(
        l.specialize(exists_uniform_lim_cutoff, F, f, A, eps, uniform, positive)
    )
    l.exists(If(cutoff >= 0, cutoff, IntVal(0)) + 1)
    index = l.fix()
    l.intro()
    l.specialize(near, index - 1)
    l.auto()


@Theorem(
    ForAll(
        [a, n, x],
        n >= 0,
        has_deriv_at(
            partial_sums(power_series_terms(a))[n],
            _delay_one(partial_sums(power_series_terms(deriv_coefficients(a))))[n][x],
            x,
        ),
    )
)
def _has_deriv_at_partial_sum_delay_one(l):
    a, n, p = l.fixes()
    l.intro()
    l.beta()
    l.cases(n == 0, n > 0)
    with l.case(n == 0):
        l.auto(by=[partial_sum_zero(power_series_terms(a)), has_deriv_at_const(0, p)])
    with l.case(n > 0):
        l.auto(by=[has_deriv_at_power_series_partial_sum(a, n - 1, p)])


@Theorem(
    ForAll(
        [a, lo, hi],
        _approximants(
            partial_sums(power_series_terms(a)),
            _delay_one(partial_sums(power_series_terms(deriv_coefficients(a)))),
            lo,
            hi,
        ),
    )
)
def _power_series_approximants(l):
    a, lo, hi = l.fixes()
    sums = partial_sums(power_series_terms(a))
    dsums = _delay_one(partial_sums(power_series_terms(deriv_coefficients(a))))
    domain = real.icc(lo, hi)
    index = l.fix()
    l.intro()
    derivatives = l.have(ForAll(x, has_deriv_at(sums[index], dsums[index][x], x)))
    with l:
        p = l.fix()
        l.auto(by=[_has_deriv_at_partial_sum_delay_one(a, index, p)])
    l.split()
    with l:
        l.unfold(cont_on)
        p = l.fix()
        l.intro()
        l.specialize(derivatives, p)
        l.auto(
            by=[
                cont_at_of_has_deriv_at(sums[index], p, dsums[index][p]),
                cont_within_at_of_cont_at(sums[index], domain, p),
            ]
        )
    p = l.fix()
    l.intros()
    l.specialize(derivatives, p)
    l.auto()


@Theorem(
    ForAll(
        [a, x, y],
        real.abs(x) < real.abs(y),
        rseq.is_summable(power_series_at(a, y)),
        has_deriv_at(
            power_series_sum(a), power_series_sum(deriv_coefficients(a))[x], x
        ),
    )
)
def has_deriv_at_power_series_sum(l):
    """Abbott 6.5.7. The shifted coefficient series gives the derivative."""
    a, p, y = l.fixes()
    l.intros()
    radius = (real.abs(p) + real.abs(y)) / 2
    domain = real.icc(-radius, radius)
    interior = real.ioo(-real.abs(y), real.abs(y))
    coeffs = deriv_coefficients(a)
    terms, deriv_terms = power_series_terms(a), power_series_terms(coeffs)
    sums, deriv_sums = partial_sums(terms), partial_sums(deriv_terms)
    deriv_limit = power_series_sum(coeffs)
    l.have(
        domain <= interior,
        by=[
            real.icc.defn(-radius, radius),
            real.ioo.defn(-real.abs(y), real.abs(y)),
            real.abs_pos(p),
        ],
    )
    l.have(
        has_uniform_sum_on(deriv_terms, deriv_limit, domain),
        by=[
            is_compact_icc(-radius, radius),
            differentiated_power_series_uniform_on_compact(a, y, domain),
        ],
    )
    l.have(ForAll(x, domain[x], rseq.is_summable(power_series_at(a, x))))
    with l:
        point = l.fix()
        l.intro()
        l.have(
            real.abs(point) < real.abs(y),
            by=[real.icc.defn(-radius, radius), real.abs.defn(point)],
        )
        l.auto(
            by=[
                power_series_abs_summable_of_summable(a, point, y),
                is_summable_of_abs(power_series_at(a, point)),
            ]
        )
    l.have(
        has_pointwise_lim_on(sums, power_series_sum(a), domain),
        by=[
            has_pointwise_sum_on_of_summable_at(a, domain),
            has_pointwise_sum_on.defn(terms, power_series_sum(a), domain),
        ],
    )
    l.have(
        has_uniform_lim_on(_delay_one(deriv_sums), deriv_limit, domain),
        by=[
            has_uniform_sum_on.defn(deriv_terms, deriv_limit, domain),
            _has_uniform_lim_on_delay_one(deriv_sums, deriv_limit, domain),
        ],
    )
    l.have(
        _approximants(sums, _delay_one(deriv_sums), -radius, radius),
        by=[_power_series_approximants(a, -radius, radius)],
    )
    interior_derivatives = l.specialize(
        differentiable_limit_theorem(
            sums,
            _delay_one(deriv_sums),
            power_series_sum(a),
            deriv_limit,
            -radius,
            radius,
        ),
        _approximants(sums, _delay_one(deriv_sums), -radius, radius),
        has_pointwise_lim_on(sums, power_series_sum(a), domain),
        has_uniform_lim_on(_delay_one(deriv_sums), deriv_limit, domain),
    )
    l.specialize(interior_derivatives, p)
    l.auto(by=[real.abs.defn(p)])


g = Const("g", real.RFun)
radius_var = real.delta


@Theorem(
    ForAll(
        [a, f, A],
        has_uniform_sum_on(power_series_terms(a), f, A),
        cont_on(f, A),
    )
)
def _cont_on_of_power_series_uniform(l):
    a, f, A = l.fixes()
    l.intro()
    terms = power_series_terms(a)
    l.have(ForAll(n, n >= 0, cont_on(terms[n], A)))
    with l:
        k = l.fix()
        l.intro()
        l.unfold(cont_on)
        p = l.fix()
        l.intro()
        differentiable = l.have(Exists(L, has_deriv_at(terms[k], L, p)))
        with l:
            l.cases(k == 0, k > 0)
            with l.case(k == 0):
                l.exists(RealVal(0))
                l.auto(by=[_power_series_term_zero(a), has_deriv_at_const(a[0], p)])
            with l.case(k > 0):
                value = power_series_terms(deriv_coefficients(a))[k - 1][p]
                l.exists(value)
                l.auto(by=[has_deriv_at_power_series_term_succ(a, k - 1, p)])
        value, _ = l.obtain(differentiable)
        l.auto(
            by=[
                cont_at_of_has_deriv_at(terms[k], p, value),
                cont_within_at_of_cont_at(terms[k], A, p),
            ]
        )
    l.auto(by=[cont_on_of_has_uniform_sum_on(terms, f, A)])


@Theorem(
    ForAll(
        [A, x],
        A[x],
        Exists(
            [lo, hi, radius_var],
            A[lo],
            A[hi],
            lo <= x,
            x <= hi,
            radius_var > 0,
            ForAll(y, A[y], real.abs(x - y) < radius_var, And(lo <= y, y <= hi)),
        ),
    )
)
def _exists_local_interval(l):
    A, p = l.fixes()
    l.intro()
    left = l.have(Exists(lo, A[lo], lo <= p, Or(lo < p, ForAll(x, A[x], p <= x))))
    with l:
        exists_left = Exists(x, A[x], x < p)
        l.cases(exists_left, ~exists_left)
        with l.case(exists_left):
            q, _ = l.obtain(exists_left)
            l.exists(q)
            l.auto()
        with l.case(~exists_left):
            l.exists(p)
            l.auto()
    right = l.have(Exists(hi, A[hi], p <= hi, Or(p < hi, ForAll(x, A[x], x <= p))))
    with l:
        exists_right = Exists(x, A[x], p < x)
        l.cases(exists_right, ~exists_right)
        with l.case(exists_right):
            q, _ = l.obtain(exists_right)
            l.exists(q)
            l.auto()
        with l.case(~exists_right):
            l.exists(p)
            l.auto()
    left, _ = l.obtain(left)
    right, _ = l.obtain(right)
    dl = If(left < p, p - left, RealVal(1))
    dr = If(p < right, right - p, RealVal(1))
    radius = real.min(dl, dr)
    l.exists(left, right, radius)
    l.split()
    for _ in range(4):
        l.auto()
    l.auto(by=[real.min.defn(dl, dr)])
    point = l.fix()
    l.intros()
    l.auto(by=[real.min.defn(dl, dr), real.abs.defn(p - point)])


U = Const("U", A.sort())


@Theorem(
    ForAll(
        [f, g, A, U, x, radius_var],
        radius_var > 0,
        cont_within_at(g, U, x),
        f[x] == g[x],
        ForAll(y, A[y], real.abs(x - y) < radius_var, And(U[y], f[y] == g[y])),
        cont_within_at(f, A, x),
    )
)
def _cont_within_at_of_local_agreement(l):
    f, g, A, U, p, radius = l.fixes()
    l.unfold(cont_within_at)
    _, continuous, _, agree = l.intros()
    eps = l.fix()
    positive = l.intro()
    d, witness = l.obtain(l.specialize(continuous, eps, positive))
    _, near = l.andE(witness)
    l.exists(real.min(radius, d))
    l.split()
    l.auto(by=[real.min.defn(radius, d)])
    q = l.fix()
    l.intros()
    l.specialize(agree, q)
    l.specialize(near, q)
    l.auto(by=[real.min.defn(radius, d)])


@Theorem(
    ForAll(
        [a, f, A],
        has_pointwise_sum_on(power_series_terms(a), f, A),
        cont_on(f, A),
    )
)
def cont_on_of_power_series_sum(l):
    """Abbott 6.5.7. A power series sum is continuous within its domain."""
    a, f, A = l.fixes()
    l.intro()
    l.unfold(cont_on)
    p = l.fix()
    member = l.intro()
    (lo, hi, radius), _ = l.obtain(l.specialize(_exists_local_interval, A, p, member))
    terms = power_series_terms(a)
    domain = real.icc(real.min(0, lo), real.max(0, hi))
    for endpoint in (lo, hi):
        scalar = power_series_at(a, endpoint)
        l.have(
            rseq.is_summable(scalar),
            by=[
                power_series_has_sum_at(a, f, A, endpoint),
                rseq.is_summable.defn(scalar),
            ],
        )
    exists_limit = l.have(
        Exists(g, has_uniform_sum_on(terms, g, domain)),
        by=[power_series_uniform_of_summable_endpoints(a, lo, hi)],
    )
    limit, _ = l.obtain(exists_limit)
    l.have(
        domain[p],
        by=[
            real.icc.defn(real.min(0, lo), real.max(0, hi)),
            real.min.defn(0, lo),
            real.max.defn(0, hi),
        ],
    )
    l.have(
        cont_on(limit, domain), by=[_cont_on_of_power_series_uniform(a, limit, domain)]
    )
    l.have(cont_within_at(limit, domain, p), by=[cont_on.defn(limit, domain)])
    l.have(
        has_pointwise_sum_on(terms, limit, domain),
        by=[has_pointwise_sum_on_of_has_uniform_sum_on(terms, limit, domain)],
    )
    local = l.have(
        ForAll(x, A[x], real.abs(p - x) < radius, And(domain[x], f[x] == limit[x]))
    )
    with l:
        q = l.fix()
        l.intros()
        l.have(
            domain[q],
            by=[
                real.icc.defn(real.min(0, lo), real.max(0, hi)),
                real.min.defn(0, lo),
                real.max.defn(0, hi),
            ],
        )
        scalar = power_series_at(a, q)
        l.auto(
            by=[
                power_series_has_sum_at(a, f, A, q),
                power_series_has_sum_at(a, limit, domain, q),
                rseq.has_sum.defn(scalar, f[q]),
                rseq.has_sum.defn(scalar, limit[q]),
                rseq.lim_unique(rseq.cumsum(scalar), f[q], limit[q]),
            ]
        )
    l.specialize(local, p, keep=True)
    l.auto(
        by=[
            real.abs.defn(p - p),
            _cont_within_at_of_local_agreement(f, limit, A, domain, p, radius),
        ]
    )


R = Reals("R")[0]
C = Const("C", ArraySort(IntSort(), rseq.RSeq))
b = rseq.b


def _summable_inside(a, R):
    return ForAll(x, real.abs(x) < R, rseq.is_summable(power_series_at(a, x)))


@Theorem(
    ForAll(
        [a, R],
        _summable_inside(a, R),
        Exists(
            C,
            C[0] == a,
            ForAll(n, n >= 0, C[n + 1] == deriv_coefficients(C[n])),
            ForAll(order, order >= 0, _summable_inside(C[order], R)),
            ForAll(
                [n, x],
                n >= 0,
                real.abs(x) < R,
                has_deriv_at(power_series_sum(C[n]), power_series_sum(C[n + 1])[x], x),
            ),
        ),
    )
)
def power_series_iterated_derivatives(l):
    """Abbott 6.5.7. Every coefficientwise derivative converges and differentiates."""
    a, R = l.fixes()
    l.intro()
    recursion = int_recursion(rseq.RSeq)(Lambda([n, b], deriv_coefficients(b)), a)
    existence = l.have(recursion.thm, by=[recursion])
    coeffs, recurrence = l.obtain(existence)
    base, step = l.andE(recurrence)
    l.specialize(base, 0)
    l.have(coeffs[0] == a, by=[])
    # Each coefficient array has the same open interval of guaranteed convergence.
    converges = l.have(ForAll(order, order >= 0, _summable_inside(coeffs[order], R)))
    with l:
        index = l.fix()
        l.intro()
        l.induct(index, using=int_.induct_nat)
        l.auto()
        k = l.fix()
        nonnegative, previous = l.intros()
        l.specialize(step, k, nonnegative)
        p = l.fix()
        l.intro()
        farther = (real.abs(p) + R) / 2
        l.have(real.abs(farther) < R, by=[real.abs_pos(p), real.abs.defn(farther)])
        l.have(
            real.abs(p) < real.abs(farther),
            by=[real.abs_pos(p), real.abs.defn(farther)],
        )
        l.specialize(previous, farther)
        l.auto(by=[differentiated_power_series_summable(coeffs[k], p, farther)])
        l.assumption()
    l.exists(coeffs)
    l.split()
    l.auto()
    with l:
        k = l.fix()
        positive = l.intro()
        l.specialize(step, k, positive)
        l.auto()
    l.auto()
    k, p = l.fixes()
    nonnegative, _ = l.intros()
    l.specialize(step, k, nonnegative)
    current = l.specialize(converges, k, nonnegative)
    farther = (real.abs(p) + R) / 2
    l.have(real.abs(farther) < R, by=[real.abs_pos(p), real.abs.defn(farther)])
    l.have(
        real.abs(p) < real.abs(farther), by=[real.abs_pos(p), real.abs.defn(farther)]
    )
    l.specialize(current, farther)
    l.auto(by=[has_deriv_at_power_series_sum(coeffs[k], p, farther)])


@Theorem(
    ForAll(
        [a, x, y],
        real.abs(x) < real.abs(y),
        rseq.is_summable(power_series_at(a, y)),
        rseq.is_summable(Lambda(n, ToReal(n) * a[n] * real.pownat(x, n))),
    )
)
def is_summable_mul_n_of_lt(l):
    """Inside the radius, sum n a_n x^n converges as well."""
    a, x, y = l.fixes()
    l.intros()
    differentiated = power_series_at(deriv_coefficients(a), x)
    l.have(
        rseq.is_summable(differentiated),
        by=[differentiated_power_series_summable(a, x, y)],
    )
    total, sums = l.obtain(
        l.have(
            Exists(c, rseq.has_sum(differentiated, c)),
            by=[rseq.is_summable.defn(differentiated)],
        )
    )
    # x (n + 1) a_(n+1) x^n = (n + 1) a_(n+1) x^(n+1), the shifted target.
    target = Lambda(n, ToReal(n) * a[n] * real.pownat(x, n))
    scaled = rseq.smul(x, differentiated)
    l.have(rseq.has_sum(scaled, x * total), by=[has_sum_smul(differentiated, x, total)])
    l.have(ForAll(n, n >= 0, scaled[n] == Lambda(n, target[n + 1])[n]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(
            by=[
                rseq.smul.defn(x, differentiated),
                deriv_coefficients.defn(a),
                real.pownat_succ(x, j),
            ]
        )
    l.have(
        rseq.has_sum(Lambda(n, target[n + 1]), x * total),
        by=[has_sum_congr_nonneg(scaled, Lambda(n, target[n + 1]), x * total)],
    )
    l.have(
        rseq.has_sum(target, x * total + target[0]),
        by=[has_sum_of_shift(target, x * total)],
    )
    l.unfold(rseq.is_summable)
    l.exists(x * total + target[0])
    l.auto()
