"""Convergence of real power series centered at zero."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    Array,
    Const,
    Consts,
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
    substitute,
)
import kdrag.int as int_
import kdrag.real as real
from kdrag.real import cont as real_cont, rseq, rset

from .abel import abel_tail_bound, tail
from .cauchy import exists_cauchy_cutoff
from .compact import exists_extrema_of_is_compact, is_compact
from .cont import cont_on, cont_within_at, cont_within_at_of_cont_at
from .funseries import (
    cont_on_of_has_uniform_sum_on,
    has_pointwise_sum_on,
    has_uniform_sum_on,
    partial_sums,
    partial_sums_at,
    uniform_cauchy_iff_exists_has_uniform_sum_on,
    weierstrass_m_test,
)
from .funseq import (
    A,
    F,
    exists_uniform_lim_cutoff,
    f,
    has_pointwise_lim_on,
    has_pointwise_lim_on_of_has_uniform_lim_on,
    has_uniform_lim_on,
    uniform_cauchy_on,
)
from .series import (
    has_sum_geom,
    is_summable_iff_is_cauchy_cumsum,
    is_summable_of_eventually_abs_le,
)

a, b = rseq.a, rseq.b
degrees = Array("degrees", IntSort(), IntSort())
p, radius = Reals("p radius")
i, m, n = Ints("i m n")
x, y, c, eps, B, lo, hi = Reals("x y c eps B lo hi")
K, U = Consts("K U", A.sort())
g = Const("g", real.RFun)


# Bind the summation index before substituting the coefficient expression.
_power_series_at = Lambda(n, a[n] * real.pownat(x, n))


def power_series_at(coefficients, point):
    return substitute(_power_series_at, (a, coefficients), (x, point))


power_series_terms = define(
    "analysis.power_series_terms",
    [a],
    Lambda(n, Lambda(x, a[n] * real.pownat(x, n))),
)


@Theorem(ForAll([c, n], n >= 0, real.is_cont(Lambda(x, c * real.pownat(x, n)))))
def is_cont_monomial(l):
    c, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    unit = Lambda(x, c * real.pownat(x, 0))
    l.have(unit == real.const(c), by=[real.pownat_zero, real.const.defn(c)])
    l.auto(by=[real_cont.continuous_const(c), real.const.defn(c)])
    k = l.fix()
    l.intros()
    term = Lambda(x, c * real.pownat(x, k))
    step = Lambda(x, c * real.pownat(x, k + 1))
    l.have(step == real.X * term)
    with l:
        l.ext()
        point = l.fix()
        l.auto(by=[real.ident.defn, real.pownat_succ(point, k)])
    l.auto(
        by=[
            real_cont.is_cont_mul(real.X, term),
            real_cont.continuous_id,
            real.ident.defn,
        ]
    )


@Theorem(ForAll([x, n], x >= 0, n >= 0, real.pownat(x, n) >= 0))
def pownat_nonneg(l):
    x, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x)])
    k = l.fix()
    l.intros()
    l.auto(by=[real.pownat_succ(x, k)])


@Theorem(
    ForAll(
        [x, y, n],
        y != 0,
        n >= 0,
        real.abs(real.pownat(x, n))
        == real.abs(real.pownat(y, n)) * real.pownat(real.abs(x / y), n),
    )
)
def abs_pownat_eq_scaled(l):
    x, y, n = l.fixes()
    l.intros()
    ratio = real.abs(x / y)
    l.have(
        real.abs(x) == real.abs(y) * ratio, by=[real.abs_div(x, y), real.abs_pos_iff(y)]
    )
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x), real.pownat_zero(y), real.pownat_zero(ratio)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[
            real.pownat_succ(x, k),
            real.pownat_succ(y, k),
            real.pownat_succ(ratio, k),
            real.abs_mul(x, real.pownat(x, k)),
            real.abs_mul(y, real.pownat(y, k)),
        ]
    )


@Theorem(
    ForAll(
        [a, eps],
        rseq.is_summable(a),
        eps > 0,
        Exists(n, ForAll(rseq.i, rseq.i >= n, real.abs(a[rseq.i]) < eps)),
    )
)
def exists_abs_term_lt_of_summable(l):
    """The individual terms of a convergent series tend to zero."""
    a, eps = l.fixes()
    _, positive = l.intros()
    sums = rseq.cumsum(a)
    cauchy = l.have(rseq.is_cauchy(sums), by=[is_summable_iff_is_cauchy_cumsum(a)])
    cutoff, close = l.obtain(
        l.specialize(exists_cauchy_cutoff, sums, eps, cauchy, positive)
    )
    l.exists(cutoff + 1)
    i = l.fix()
    l.intro()
    l.specialize(close, i + 1, i)
    l.auto(by=[rseq.cumsum_succ(a, i)])


@Theorem(
    ForAll(
        [a, x, y],
        real.abs(x) < real.abs(y),
        rseq.is_summable(power_series_at(a, y)),
        rseq.is_summable(rseq.abs(power_series_at(a, x))),
    )
)
def power_series_abs_summable_of_summable(l):
    """Abbott 6.5.1. Convergence at y gives absolute convergence inside |y|."""
    a, x, y = l.fixes()
    _, summable = l.intros()
    outer = power_series_at(a, y)
    inner = power_series_at(a, x)
    one_positive = l.have(RealVal(1) > 0, by=[])
    cutoff, bounded = l.obtain(
        l.specialize(exists_abs_term_lt_of_summable, outer, 1, summable, one_positive)
    )
    ratio = real.abs(x / y)
    majorant = rseq.geom(ratio)
    start = If(cutoff >= 0, cutoff, IntVal(0))
    l.have(y != 0, by=[real.abs_pos(x), real.abs_pos_iff(y)])
    l.have(ratio < 1, by=[real.abs_div(x, y), real.abs_pos_iff(y)])
    l.have(rseq.is_summable(majorant))
    with l:
        l.unfold(rseq.is_summable)
        l.exists(1 / (1 - ratio))
        l.auto(by=[has_sum_geom(ratio), real.abs_pos(x / y), real.abs_idem(x / y)])

    absolute = rseq.abs(inner)
    l.have(ForAll(n, n >= start, real.abs(absolute[n]) <= majorant[n]))
    with l:
        k = l.fix()
        l.intro()
        l.specialize(bounded, k)
        xp, yp = real.pownat(x, k), real.pownat(y, k)
        power = real.pownat(ratio, k)
        l.have(real.abs(inner[k]) == real.abs(outer[k]) * power)
        with l:
            l.beta()
            l.auto(
                by=[
                    abs_pownat_eq_scaled(x, y, k),
                    real.abs_mul(a[k], xp),
                    real.abs_mul(a[k], yp),
                ]
            )
        l.auto(
            by=[
                rseq.geom.defn(ratio),
                rseq.abs_ext(inner, k),
                real.abs_idem(inner[k]),
                pownat_nonneg(ratio, k),
                real.abs_pos(x / y),
            ]
        )
    l.auto(by=[is_summable_of_eventually_abs_le(absolute, majorant, start)])


@Theorem(
    ForAll(
        [x, y, n],
        real.abs(x) <= real.abs(y),
        n >= 0,
        real.abs(real.pownat(x, n)) <= real.abs(real.pownat(y, n)),
    )
)
def abs_pownat_le(l):
    x, y, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x), real.pownat_zero(y)])
    k = l.fix()
    l.intros()
    xp, yp = real.pownat(x, k), real.pownat(y, k)
    l.auto(
        by=[
            real.pownat_succ(x, k),
            real.pownat_succ(y, k),
            real.abs_mul(x, xp),
            real.abs_mul(y, yp),
            real.abs_pos(x),
            real.abs_pos(yp),
        ]
    )


@Theorem(
    ForAll(
        [a, c],
        rseq.is_summable(rseq.abs(power_series_at(a, c))),
        Exists(
            f,
            has_uniform_sum_on(
                power_series_terms(a), f, real.icc(-real.abs(c), real.abs(c))
            ),
        ),
    )
)
def power_series_uniform_of_abs_summable(l):
    """Abbott 6.5.2. Absolute convergence at c controls the full symmetric interval."""
    a, c = l.fixes()
    l.intro()
    radius = real.abs(c)
    domain = real.icc(-radius, radius)
    majorant = rseq.abs(power_series_at(a, c))
    l.have(
        ForAll(
            x,
            domain[x],
            ForAll(n, n >= 0, real.abs(power_series_terms(a)[n][x]) <= majorant[n]),
        )
    )
    with l:
        point = l.fix()
        l.intro()
        index = l.fix()
        l.intro()
        l.have(
            real.abs(point) <= real.abs(c),
            by=[real.icc.defn(-radius, radius), real.abs.defn(point)],
        )
        l.auto(
            by=[
                power_series_terms.defn(a),
                rseq.abs_ext(power_series_at(a, c), index),
                abs_pownat_le(point, c, index),
                real.abs_mul(a[index], real.pownat(point, index)),
                real.abs_mul(a[index], real.pownat(c, index)),
                real.abs_pos(a[index]),
            ]
        )
    l.auto(by=[weierstrass_m_test(power_series_terms(a), majorant, domain)])


@Theorem(ForAll(n, n >= 0, real.pownat(1, n) == 1))
def pownat_one(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(1)])
    k = l.fix()
    l.intros()
    l.auto(by=[real.pownat_succ(1, k)])


@Theorem(
    ForAll(
        [x, y, n],
        n >= 0,
        real.pownat(x * y, n) == real.pownat(x, n) * real.pownat(y, n),
    )
)
def pownat_mul(l):
    x, y, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x * y), real.pownat_zero(x), real.pownat_zero(y)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[real.pownat_succ(x * y, k), real.pownat_succ(x, k), real.pownat_succ(y, k)]
    )


@Theorem(
    ForAll([a, x], Lambda(n, power_series_terms(a)[n][x]) == power_series_at(a, x))
)
def power_series_terms_at(l):
    a, _ = l.fixes()
    l.unfold(power_series_terms)
    l.beta()
    l.auto()


@Theorem(
    ForAll(
        [a, x, c, m, n],
        c != 0,
        m >= 0,
        n >= 0,
        tail(power_series_at(a, c) * rseq.geom(x / c), m, m + n)
        == tail(power_series_at(a, x), m, m + n),
    )
)
def _power_series_tail_scale(l):
    a, x, c, m, n = l.fixes()
    l.intros()
    l.have(c * (x / c) == x, by=[])
    l.induct(n, using=int_.induct_nat)
    l.auto()
    k = l.fix()
    l.intros()
    j = m + k
    terms = power_series_at(a, c)
    weights = rseq.geom(x / c)
    l.auto(
        by=[
            rseq.cumsum_succ(terms * weights, j),
            rseq.cumsum_succ(power_series_at(a, x), j),
            rseq.mul.defn(terms, weights),
            rseq.geom.defn(x / c),
            pownat_mul(c, x / c, j),
        ]
    )


@Theorem(
    ForAll(
        [a, x, c, m, n, B],
        Or(And(x >= 0, x <= c), And(c <= x, x <= 0)),
        m >= 0,
        m <= n,
        B >= 0,
        ForAll(i, m <= i, i <= n, real.abs(tail(power_series_at(a, c), m, i)) <= B),
        real.abs(tail(power_series_at(a, x), m, n)) <= B,
    )
)
def _abs_power_series_tail_le(l):
    a, x, c, m, n, B = l.fixes()
    l.intros()
    l.cases(c == 0, c != 0)
    with l.case(c == 0):
        l.have(x == c, by=[])
        l.auto()
    with l.case(c != 0):
        ratio = x / c
        endpoint = power_series_at(a, c)
        weights = rseq.geom(ratio)
        l.have(And(ratio >= 0, ratio <= 1), by=[])
        l.have(weights[n] >= 0, by=[rseq.geom.defn(ratio), pownat_nonneg(ratio, n)])
        l.have(
            weights[m] <= 1,
            by=[
                rseq.geom.defn(ratio),
                abs_pownat_le(ratio, 1, m),
                real.abs.defn(ratio),
                pownat_nonneg(1, m),
                real.abs.defn(real.pownat(1, m)),
                pownat_one(m),
                real.abs.defn(1),
                real.abs.defn(real.pownat(ratio, m)),
            ],
        )
        l.have(ForAll(i, m <= i, i < n, weights[i + 1] <= weights[i]))
        with l:
            j = l.fix()
            l.intros()
            l.auto(
                by=[
                    rseq.geom.defn(ratio),
                    real.pownat_succ(ratio, j),
                    pownat_nonneg(ratio, j),
                ]
            )
        l.auto(
            by=[
                abel_tail_bound(endpoint, weights, m, n, B),
                _power_series_tail_scale(a, x, c, m, n - m),
            ]
        )


@Theorem(
    ForAll(
        [a, x, c, m, n, B],
        Or(And(x >= 0, x <= c), And(c <= x, x <= 0)),
        m >= 0,
        n >= 0,
        B >= 0,
        ForAll(
            i,
            If(m <= n, m, n) <= i,
            i <= If(m <= n, n, m),
            real.abs(tail(power_series_at(a, c), If(m <= n, m, n), i)) <= B,
        ),
        real.abs(
            partial_sums(power_series_terms(a))[m][x]
            - partial_sums(power_series_terms(a))[n][x]
        )
        <= B,
    )
)
def _abs_power_series_partial_sum_sub_le(l):
    a, x, c, m, n, B = l.fixes()
    l.intros()
    first = If(m <= n, m, n)
    last = If(m <= n, n, m)
    terms = power_series_terms(a)
    sums = partial_sums(terms)
    scalar = power_series_at(a, x)
    l.have(
        real.abs(tail(scalar, first, last)) <= B,
        by=[_abs_power_series_tail_le(a, x, c, first, last, B)],
    )
    for index in (m, n):
        l.have(
            sums[index][x] == rseq.cumsum(scalar)[index],
            by=[partial_sums_at(terms, x), power_series_terms_at(a, x)],
        )
    l.auto(by=[real.abs_neg(tail(scalar, m, n))])


def _bounded_window(sums, first, last, bound):
    return ForAll(i, first <= i, i <= last, real.abs(sums[i] - sums[first]) <= bound)


@Theorem(
    ForAll(
        [a, rseq.N, m, n, eps],
        ForAll(
            [rseq.m, rseq.k],
            rseq.m > rseq.N,
            rseq.k > rseq.N,
            real.abs(a[rseq.m] - a[rseq.k]) < eps,
        ),
        m > rseq.N,
        _bounded_window(a, m, n, eps),
    )
)
def _bounded_window_of_cutoff(l):
    a, _, m, _, _ = l.fixes()
    close, _ = l.intros()
    index = l.fix()
    l.intros()
    l.specialize(close, index, m)
    l.auto()


@Theorem(
    ForAll(
        [a, lo, hi, m, n, x, eps],
        eps > 0,
        m >= 0,
        n >= 0,
        _bounded_window(
            rseq.cumsum(power_series_at(a, lo)),
            If(m <= n, m, n),
            If(m <= n, n, m),
            eps / 2,
        ),
        _bounded_window(
            rseq.cumsum(power_series_at(a, hi)),
            If(m <= n, m, n),
            If(m <= n, n, m),
            eps / 2,
        ),
        real.icc(real.min(0, lo), real.max(0, hi))[x],
        real.abs(
            partial_sums(power_series_terms(a))[m][x]
            - partial_sums(power_series_terms(a))[n][x]
        )
        < eps,
    )
)
def _power_series_partial_sums_close_at(l):
    a, lo, hi, j, k, x, epsilon = l.fixes()
    l.intros()
    limits = [
        real.icc.defn(real.min(0, lo), real.max(0, hi)),
        real.min.defn(0, lo),
        real.max.defn(0, hi),
    ]
    l.cases(x < 0, x >= 0)
    with l.case(x < 0):
        l.auto(
            by=[
                *limits,
                _abs_power_series_partial_sum_sub_le(a, x, lo, j, k, epsilon / 2),
            ]
        )
    with l.case(x >= 0):
        l.auto(
            by=[
                *limits,
                _abs_power_series_partial_sum_sub_le(a, x, hi, j, k, epsilon / 2),
            ]
        )


@Theorem(
    ForAll(
        [a, lo, hi],
        rseq.is_summable(power_series_at(a, lo)),
        rseq.is_summable(power_series_at(a, hi)),
        Exists(
            f,
            has_uniform_sum_on(
                power_series_terms(a), f, real.icc(real.min(0, lo), real.max(0, hi))
            ),
        ),
    )
)
def power_series_uniform_of_summable_endpoints(l):
    """Abbott 6.5.4. A convergent endpoint controls the segment to zero."""
    a, lo, hi = l.fixes()
    l.intros()
    terms = power_series_terms(a)
    domain = real.icc(real.min(0, lo), real.max(0, hi))
    left = rseq.cumsum(power_series_at(a, lo))
    right = rseq.cumsum(power_series_at(a, hi))
    left_cauchy = l.have(
        rseq.is_cauchy(left),
        by=[is_summable_iff_is_cauchy_cumsum(power_series_at(a, lo))],
    )
    right_cauchy = l.have(
        rseq.is_cauchy(right),
        by=[is_summable_iff_is_cauchy_cumsum(power_series_at(a, hi))],
    )
    l.rw(uniform_cauchy_iff_exists_has_uniform_sum_on(terms, domain), rev=True)
    l.unfold(uniform_cauchy_on)
    epsilon = l.fix()
    l.intro()
    half = l.have(epsilon / 2 > 0, by=[])
    Nl, left_close = l.obtain(
        l.specialize(exists_cauchy_cutoff, left, epsilon / 2, left_cauchy, half)
    )
    Nr, right_close = l.obtain(
        l.specialize(exists_cauchy_cutoff, right, epsilon / 2, right_cauchy, half)
    )
    # Choose one cutoff for both endpoints and use the endpoint on the side of x.
    cutoff = If(Nl >= Nr, Nl, Nr)
    l.exists(If(cutoff >= 0, cutoff, IntVal(0)))
    j, k = l.fixes()
    l.intros()
    first = If(j <= k, j, k)
    last = If(j <= k, k, j)
    l.have(
        _bounded_window(left, first, last, epsilon / 2),
        by=[_bounded_window_of_cutoff(left, Nl, first, last, epsilon / 2)],
    )
    l.have(
        _bounded_window(right, first, last, epsilon / 2),
        by=[_bounded_window_of_cutoff(right, Nr, first, last, epsilon / 2)],
    )
    l.clear(left_close)
    l.clear(right_close)
    x = l.fix()
    l.auto(by=[_power_series_partial_sums_close_at(a, lo, hi, j, k, x, epsilon)])


@Theorem(
    ForAll(
        [a, c],
        rseq.is_summable(power_series_at(a, c)),
        Exists(
            f,
            has_uniform_sum_on(
                power_series_terms(a), f, real.icc(real.min(0, c), real.max(0, c))
            ),
        ),
    )
)
def abel_theorem(l):
    a, c = l.fixes()
    l.intro()
    l.auto(by=[power_series_uniform_of_summable_endpoints(a, c, c)])


@Theorem(
    ForAll(
        [a, f, A, x],
        has_pointwise_sum_on(power_series_terms(a), f, A),
        A[x],
        rseq.has_sum(power_series_at(a, x), f[x]),
    )
)
def power_series_has_sum_at(l):
    a, f, A, x = l.fixes()
    terms = power_series_terms(a)
    l.unfold(has_pointwise_sum_on)
    l.unfold(has_pointwise_lim_on, rseq.has_sum)
    pointwise, member = l.intros()
    l.specialize(pointwise, x, member)
    l.auto(by=[partial_sums_at(terms, x), power_series_terms_at(a, x)])


@Theorem(
    ForAll(
        [F, f, A],
        has_uniform_sum_on(F, f, A),
        has_pointwise_sum_on(F, f, A),
    )
)
def has_pointwise_sum_on_of_has_uniform_sum_on(l):
    F, f, A = l.fixes()
    l.unfold(has_uniform_sum_on, has_pointwise_sum_on)
    l.intro()
    l.auto(by=[has_pointwise_lim_on_of_has_uniform_lim_on(partial_sums(F), f, A)])


@Theorem(
    ForAll(
        [F, f, g, K, U],
        K <= U,
        ForAll(x, K[x], f[x] == g[x]),
        has_uniform_sum_on(F, g, U),
        has_uniform_sum_on(F, f, K),
    )
)
def has_uniform_sum_on_restrict(l):
    F, f, g, K, U = l.fixes()
    l.unfold(has_uniform_sum_on)
    _, equal, uniform = l.intros()
    sums = partial_sums(F)
    l.unfold(has_uniform_lim_on)
    l.unfold(rseq.eventually)
    eps = l.fix()
    positive = l.intro()
    N, close = l.obtain(
        l.specialize(exists_uniform_lim_cutoff, sums, g, U, eps, uniform, positive)
    )
    l.exists(N)
    j = l.fix()
    late = l.intro()
    close = l.specialize(close, j, late)
    point = l.fix()
    member = l.intro()
    in_U = l.have(U[point], by=[])
    l.specialize(close, point, in_U)
    l.specialize(equal, point, member)
    l.auto()


@Theorem(ForAll([F, f, K], ~Exists(x, K[x]), has_uniform_sum_on(F, f, K)))
def _has_uniform_sum_on_empty(l):
    l.fixes()
    l.intro()
    l.unfold(has_uniform_sum_on)
    l.unfold(has_uniform_lim_on)
    l.unfold(rseq.eventually)
    l.fix()
    l.intro()
    l.exists(IntVal(0))
    l.auto()


@Theorem(
    ForAll(
        [a, f, A, K],
        has_pointwise_sum_on(power_series_terms(a), f, A),
        is_compact(K),
        K <= A,
        has_uniform_sum_on(power_series_terms(a), f, K),
    )
)
def power_series_uniform_on_compact(l):
    """Abbott 6.5.5. A power series converges uniformly on compact subsets."""
    a, f, A, K = l.fixes()
    l.intros()
    terms = power_series_terms(a)
    nonempty = Exists(x, K[x])
    l.cases(~nonempty, nonempty)
    with l.case(~nonempty):
        l.auto(by=[_has_uniform_sum_on_empty(terms, f, K)])
    with l.case(nonempty):
        (lo, hi), _ = l.obtain(
            l.have(
                Exists([x, y], K[x], K[y], rset.is_glb(K, x), rset.is_lub(K, y)),
                by=[exists_extrema_of_is_compact(K)],
            )
        )
        U = real.icc(real.min(0, lo), real.max(0, hi))
        l.have(K <= U)
        with l:
            l.auto(
                by=[
                    rset.is_glb.defn(K, lo),
                    rset.is_lub.defn(K, hi),
                    rset.is_lb.defn(K, lo),
                    rset.is_ub.defn(K, hi),
                    real.icc.defn(real.min(0, lo), real.max(0, hi)),
                    real.min.defn(0, lo),
                    real.max.defn(0, hi),
                ]
            )
        for endpoint in (lo, hi):
            l.have(
                rseq.is_summable(power_series_at(a, endpoint)),
                by=[
                    power_series_has_sum_at(a, f, A, endpoint),
                    rseq.is_summable.defn(power_series_at(a, endpoint)),
                ],
            )
        limit, _ = l.obtain(
            l.have(
                Exists(g, has_uniform_sum_on(terms, g, U)),
                by=[power_series_uniform_of_summable_endpoints(a, lo, hi)],
            )
        )
        l.have(
            has_pointwise_sum_on(terms, limit, U),
            by=[has_pointwise_sum_on_of_has_uniform_sum_on(terms, limit, U)],
        )
        l.have(ForAll(x, K[x], f[x] == limit[x]))
        with l:
            point = l.fix()
            l.intro()
            scalar = power_series_at(a, point)
            l.auto(
                by=[
                    power_series_has_sum_at(a, f, A, point),
                    power_series_has_sum_at(a, limit, U, point),
                    rseq.has_sum.defn(scalar, f[point]),
                    rseq.has_sum.defn(scalar, limit[point]),
                    rseq.lim_unique(rseq.cumsum(scalar), f[point], limit[point]),
                ]
            )
        l.auto(by=[has_uniform_sum_on_restrict(terms, f, limit, K, U)])


power_series_sum = define(
    "analysis.power_series_sum",
    [a],
    Lambda(x, rseq.lim(rseq.cumsum(power_series_at(a, x)))),
)


@Theorem(
    ForAll(
        [a, A],
        ForAll(x, A[x], rseq.is_summable(power_series_at(a, x))),
        has_pointwise_sum_on(power_series_terms(a), power_series_sum(a), A),
    )
)
def has_pointwise_sum_on_of_summable_at(l):
    a, A = l.fixes()
    summable = l.intro()
    l.unfold(has_pointwise_sum_on)
    l.unfold(has_pointwise_lim_on)
    point = l.fix()
    member = l.intro()
    series = power_series_at(a, point)
    l.specialize(summable, point, member)
    l.unfold(power_series_sum)
    exists_sum = l.have(
        Exists(y, rseq.has_sum(series, y)), by=[rseq.is_summable.defn(series)]
    )
    value, _ = l.obtain(exists_sum)
    sums = rseq.cumsum(series)
    l.have(rseq.has_lim(sums, value), by=[rseq.has_sum.defn(series, value)])
    l.have(rseq.is_conv(sums), by=[rseq.is_conv.defn(sums)])
    l.auto(
        by=[
            partial_sums_at(power_series_terms(a), point),
            power_series_terms_at(a, point),
            rseq.lim_defn(sums),
        ]
    )


def _monomials(numerators, denominators, powers):
    return Lambda(
        i, Lambda(x, numerators[i] * real.pownat(x, powers[i]) / denominators[i])
    )


@Theorem(ForAll([x, y, c], c != 0, (x * y) / c == (x / c) * y))
def _mul_div_rearrange(l):
    l.fixes()
    l.intro()
    l.auto()


@Theorem(
    ForAll(
        [a, b, degrees, f, p, radius],
        real.abs(p) < radius,
        ForAll(n, n >= 0, degrees[n] >= 0),
        ForAll(n, n >= 0, b[n] != 0),
        rseq.is_summable(rseq.abs(Lambda(i, _monomials(a, b, degrees)[i][radius]))),
        ForAll(y, rseq.has_sum(Lambda(i, _monomials(a, b, degrees)[i][y]), f[y])),
        real.cont_at(f, p),
    )
)
def cont_at_of_monomial_series(l):
    """Absolute convergence at a radius gives continuity in its interior."""
    a, b, degrees, f, p, radius = l.fixes()
    _, nonneg, nonzero, _, sums = l.intros()
    terms = _monomials(a, b, degrees)
    domain = real.icc(-radius, radius)
    at_radius = Lambda(i, terms[i][radius])
    majorant = rseq.abs(at_radius)
    l.have(
        ForAll(y, domain[y], ForAll(n, n >= 0, real.abs(terms[n][y]) <= majorant[n]))
    )
    with l:
        sample = l.fix()
        l.intro()
        k = l.fix()
        nonneg_index = l.intro()
        degree = degrees[k]
        l.specialize(nonneg, k, keep=True)
        l.specialize(nonzero, k, nonneg_index, keep=True)
        l.have(
            real.abs(sample) <= real.abs(radius),
            by=[
                real.icc.defn(-radius, radius),
                real.abs.defn(sample),
                real.abs.defn(radius),
                real.abs_pos(p),
            ],
        )
        left, right = real.pownat(sample, degree), real.pownat(radius, degree)
        l.have(
            real.abs(left) <= real.abs(right),
            by=[abs_pownat_le(sample, radius, degree)],
        )
        scale = a[k] / b[k]
        l.have(
            majorant[k] == real.abs(terms[k][radius]), by=[rseq.abs_ext(at_radius, k)]
        )
        l.have(
            terms[k][radius] == scale * right,
            by=[_mul_div_rearrange(a[k], right, b[k])],
        )
        l.have(
            terms[k][sample] == scale * left, by=[_mul_div_rearrange(a[k], left, b[k])]
        )
        l.auto(
            by=[
                real.abs_mul(scale, left),
                real.abs_mul(scale, right),
                real.abs_pos(scale),
            ]
        )

    # The M-test constructs a uniform limit, which agrees with the pointwise sum.
    limit, _ = l.obtain(
        l.have(
            Exists(g, has_uniform_sum_on(terms, g, domain)),
            by=[weierstrass_m_test(terms, majorant, domain)],
        )
    )
    pointwise = l.have(
        has_pointwise_sum_on(terms, limit, domain),
        by=[has_pointwise_sum_on_of_has_uniform_sum_on(terms, limit, domain)],
    )
    l.unfold(has_pointwise_sum_on, at=pointwise)
    l.unfold(has_pointwise_lim_on, at=l.ctx[-1])
    pointwise = l.ctx[-1]
    l.have(ForAll(y, domain[y], f[y] == limit[y]))
    with l:
        sample = l.fix()
        member = l.intro()
        l.specialize(sums, sample, keep=True)
        l.specialize(pointwise, sample, member, keep=True)
        sequence = Lambda(i, terms[i][sample])
        l.have(
            rseq.has_lim(rseq.cumsum(sequence), limit[sample]),
            by=[partial_sums_at(terms, sample)],
        )
        l.auto(
            by=[
                rseq.has_sum.defn(sequence, f[sample]),
                rseq.lim_unique(rseq.cumsum(sequence), f[sample], limit[sample]),
            ]
        )

    l.have(
        has_uniform_sum_on(terms, f, domain),
        by=[has_uniform_sum_on_restrict(terms, f, limit, domain, domain)],
    )
    l.have(ForAll(n, n >= 0, cont_on(terms[n], domain)))
    with l:
        k = l.fix()
        nonneg_index = l.intro()
        l.specialize(nonneg, k, keep=True)
        l.specialize(nonzero, k, nonneg_index, keep=True)
        scale = a[k] / b[k]
        term = Lambda(x, scale * real.pownat(x, degrees[k]))
        l.have(terms[k] == term)
        with l:
            l.ext()
            point = l.fix()
            l.auto(by=[_mul_div_rearrange(a[k], real.pownat(point, degrees[k]), b[k])])
        l.have(real.is_cont(term), by=[is_cont_monomial(scale, degrees[k])])
        l.unfold(cont_on)
        point = l.fix()
        l.intro()
        l.auto(
            by=[
                real_cont.cont_at_of_is_cont(term, point),
                cont_within_at_of_cont_at(term, domain, point),
            ]
        )
    l.have(domain[p], by=[real.icc.defn(-radius, radius), real.abs.defn(p)])
    within = l.have(
        cont_within_at(f, domain, p),
        by=[
            cont_on_of_has_uniform_sum_on(terms, f, domain),
            cont_on.defn(f, domain),
        ],
    )
    # Shrink the radius to keep nearby points inside the interval.
    l.unfold(cont_within_at, at=within)
    continuity = l.ctx[-1]
    l.unfold(real.cont_at)
    tolerance = l.fix()
    positive = l.intro()
    delta, _ = l.obtain(l.specialize(continuity, tolerance, positive))
    gap = radius - real.abs(p)
    l.exists(real.min(delta, gap))
    l.split()
    with l:
        l.auto(by=[real.min.defn(delta, gap)])
    with l:
        sample = l.fix()
        l.intro()
        l.have(
            domain[sample],
            by=[
                real.min.defn(delta, gap),
                real.icc.defn(-radius, radius),
                real.abs.defn(p),
                real.abs.defn(p - sample),
                real.abs.defn(sample),
            ],
        )
        l.auto(by=[real.min.defn(delta, gap)])


@Theorem(
    ForAll(
        [x, y, n],
        RealVal(0) <= x,
        x <= y,
        n >= 0,
        real.pownat(x, n) <= real.pownat(y, n),
    )
)
def pownat_le_pownat(l):
    """Powers are monotone in a nonnegative base."""
    x, y, n = l.fixes()
    l.intros()
    l.auto(
        by=[
            abs_pownat_le(x, y, n),
            pownat_nonneg(x, n),
            pownat_nonneg(y, n),
            real.abs.defn(x),
            real.abs.defn(y),
            real.abs.defn(real.pownat(x, n)),
            real.abs.defn(real.pownat(y, n)),
        ]
    )


@Theorem(ForAll([x, n], x != 0, real.pownat(x, n + 1) == x * real.pownat(x, n)))
def pownat_succ_of_ne_zero(l):
    """For nonzero x the successor rule also holds at negative exponents."""
    x, n = l.fixes()
    l.intro()
    l.auto(by=[real.pownat.defn(x, n + 1), real.pownat.defn(x, n)])
