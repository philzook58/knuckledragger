"""Darboux sums and the Riemann integral on a closed real interval."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    Consts,
    Exists,
    ForAll,
    IntVal,
    Ints,
    If,
    Lambda,
    RealVal,
    Reals,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq, rset

from .integral import (
    exists_tagged_partition_is_fine,
    is_fine,
    is_tagged_partition,
    le_of_monotone_steps,
)
from ._approximation import _exists_uniform_radius
from .compact import is_compact_icc, uniform_cont_on_of_is_compact
from .cont import cont_on, uniform_cont_on

xs, ys, lower, upper = Consts("xs ys lower upper", real.RSeq)
f = real.f
a, b, x, s, t, eps, I = Reals("a b x s t eps I")
i, j, n, m, count = Ints("i j n m count")


# Zero-width cells contribute zero and match the tagged-partition convention.
is_partition = define(
    "analysis.is_partition",
    [xs, n, a, b],
    And(
        n >= 0,
        xs[0] == a,
        xs[n] == b,
        ForAll(i, i >= 0, i < n, xs[i] <= xs[i + 1]),
    ),
)


weighted_sum = define(
    "analysis.weighted_partition_sum",
    [xs, lower, n],
    rseq.finsum(Lambda(i, lower[i] * (xs[i + 1] - xs[i])), n),
)


@Theorem(ForAll([xs, lower], weighted_sum(xs, lower, 0) == 0))
def weighted_sum_zero(l):
    xs, lower = l.fixes()
    l.unfold(weighted_sum)
    l.unfold(rseq.finsum)
    terms = Lambda(i, lower[i] * (xs[i + 1] - xs[i]))
    l.auto(by=[rseq.cumsum.defn(terms)])


@Theorem(
    ForAll(
        [xs, lower, n],
        weighted_sum(xs, lower, n + 1)
        == weighted_sum(xs, lower, n) + lower[n] * (xs[n + 1] - xs[n]),
    )
)
def weighted_sum_succ(l):
    xs, lower, n = l.fixes()
    l.unfold(weighted_sum)
    l.auto(by=[rseq.finsum_succ(Lambda(i, lower[i] * (xs[i + 1] - xs[i])), n)])


@Theorem(
    ForAll(
        [xs, lower, n, a],
        n >= 0,
        ForAll(i, i >= 0, i <= n, xs[i] == a),
        weighted_sum(xs, lower, n) == 0,
    )
)
def _weighted_sum_eq_zero_of_constant_points(l):
    xs, lower, n, a = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(xs, lower)])
    k = l.fix()
    _, prior, constant = l.intros()
    l.have(ForAll(i, i >= 0, i <= k, xs[i] == a), by=[])
    l.specialize(constant, k, keep=True)
    l.specialize(constant, k + 1)
    l.auto(by=[weighted_sum_succ(xs, lower, k)])


N, M = Ints("N M")


def _monotone_prefix(xs, N):
    return ForAll(i, i >= 0, i < N, xs[i] <= xs[i + 1])


def _compatible_cells(xs, ys, lower, upper, N, M):
    return ForAll(
        [i, j],
        i >= 0,
        i < N,
        j >= 0,
        j < M,
        xs[i] <= ys[j + 1],
        ys[j] <= xs[i + 1],
        lower[i] <= upper[j],
    )


def _last_start(xs, n):
    return xs[If(n == 0, 0, n - 1)]


def _partial_weighted_sum(xs, h, n, x):
    return If(
        n == 0, RealVal(0), weighted_sum(xs, h, n - 1) + h[n - 1] * (x - xs[n - 1])
    )


@Theorem(
    ForAll(
        [xs, lower, N, n],
        _monotone_prefix(xs, N),
        n >= 0,
        n <= N,
        _last_start(xs, n) <= xs[0],
        _partial_weighted_sum(xs, lower, n, xs[0]) == 0,
    )
)
def _partial_weighted_sum_at_start(l):
    xs, lower, N, n = l.fixes()
    l.intros()
    l.cases(n == 0, n > 0)
    with l.case(n == 0):
        l.auto()
    with l.case(n > 0):
        l.have(_monotone_prefix(xs, n - 1), by=[])
        l.have(
            ForAll(i, i >= 0, i <= n - 1, And(xs[0] <= xs[i], xs[i] <= xs[n - 1])),
            by=[le_of_monotone_steps(xs, n - 1)],
        )
        l.have(ForAll(i, i >= 0, i <= n - 1, xs[i] == xs[0]), by=[])
        l.auto(by=[_weighted_sum_eq_zero_of_constant_points(xs, lower, n - 1, xs[0])])


@Theorem(
    ForAll(
        [xs, lower, n],
        n >= 0,
        _partial_weighted_sum(xs, lower, n, xs[n]) == weighted_sum(xs, lower, n),
    )
)
def _partial_weighted_sum_at_end(l):
    xs, lower, n = l.fixes()
    l.intro()
    l.cases(n == 0, n > 0)
    l.auto(by=[weighted_sum_zero(xs, lower)])
    l.auto(by=[weighted_sum_succ(xs, lower, n - 1)])


@Theorem(
    ForAll(
        [xs, ys, lower, upper, N, M],
        xs[0] == ys[0],
        _monotone_prefix(xs, N),
        _monotone_prefix(ys, M),
        _compatible_cells(xs, ys, lower, upper, N, M),
        ForAll(
            count,
            count >= 0,
            ForAll(
                [n, m, x],
                n >= 0,
                m >= 0,
                n <= N,
                m <= M,
                n + m == count,
                _last_start(xs, n) <= x,
                x <= xs[n],
                _last_start(ys, m) <= x,
                x <= ys[m],
                _partial_weighted_sum(xs, lower, n, x)
                <= _partial_weighted_sum(ys, upper, m, x),
            ),
        ),
    )
)
def _partial_weighted_sum_le(l):
    """Walk backwards through the two partitions, finishing one cell at each step."""
    xs, ys, lower, upper, N, M = l.fixes()
    _, x_steps, y_steps, overlap = l.intros()
    total = l.fix()
    l.intro()
    l.induct(total, using=int_.induct_nat_strong)
    k = l.fix()
    _, prior = l.intros()
    n, m, x = l.fixes()
    l.intros()
    l.cases(n == 0, n > 0)
    with l.case(n == 0):
        l.auto(by=[_partial_weighted_sum_at_start(ys, upper, M, m)])
    with l.case(n > 0):
        l.cases(m == 0, m > 0)
        with l.case(m == 0):
            l.auto(by=[_partial_weighted_sum_at_start(xs, lower, N, n)])
        with l.case(m > 0):
            left, right = xs[n - 1], ys[m - 1]
            l.specialize(overlap, n - 1, m - 1)
            l.cases(left <= right, left > right)
            with l.case(left <= right):
                fewer = n + (m - 1)
                nonnegative = l.have(fewer >= 0, by=[])
                decreases = l.have(fewer < k, by=[])
                earlier = l.specialize(prior, fewer, nonnegative, decreases)
                l.specialize(y_steps, m - 2)
                l.specialize(earlier, n, m - 1, right)
                l.have(_last_start(ys, m - 1) <= right, by=[])
                l.auto(by=[_partial_weighted_sum_at_end(ys, upper, m - 1)])
            with l.case(left > right):
                fewer = (n - 1) + m
                nonnegative = l.have(fewer >= 0, by=[])
                decreases = l.have(fewer < k, by=[])
                earlier = l.specialize(prior, fewer, nonnegative, decreases)
                l.specialize(x_steps, n - 2)
                l.specialize(earlier, n - 1, m, left)
                l.have(_last_start(xs, n - 1) <= left, by=[])
                l.auto(by=[_partial_weighted_sum_at_end(xs, lower, n - 1)])


lower_heights = define(
    "analysis.lower_heights",
    [f, xs, n, lower],
    ForAll([i, x], i >= 0, i < n, xs[i] <= x, x <= xs[i + 1], lower[i] <= f[x]),
)
upper_heights = define(
    "analysis.upper_heights",
    [f, xs, n, upper],
    ForAll([i, x], i >= 0, i < n, xs[i] <= x, x <= xs[i + 1], f[x] <= upper[i]),
)


@Theorem(
    ForAll(
        [f, xs, ys, lower, upper, n, m],
        lower_heights(f, xs, n, lower),
        upper_heights(f, ys, m, upper),
        _monotone_prefix(xs, n),
        _monotone_prefix(ys, m),
        _compatible_cells(xs, ys, lower, upper, n, m),
    )
)
def _compatible_of_heights(l):
    f, xs, ys, lower, upper, n, m = l.fixes()
    l.unfold(lower_heights, upper_heights)
    below, above, x_steps, y_steps = l.intros()
    i, j = l.fixes()
    l.intros()
    point = real.max(xs[i], ys[j])
    l.specialize(x_steps, i)
    l.specialize(y_steps, j)
    l.specialize(below, i, point)
    l.specialize(above, j, point)
    l.auto(by=[real.max.defn(xs[i], ys[j])])


@Theorem(
    ForAll(
        [f, xs, ys, lower, upper, n, m, a, b],
        is_partition(xs, n, a, b),
        is_partition(ys, m, a, b),
        lower_heights(f, xs, n, lower),
        upper_heights(f, ys, m, upper),
        weighted_sum(xs, lower, n) <= weighted_sum(ys, upper, m),
    )
)
def lower_sum_le_upper_sum(l):
    """Abbott 7.2.4. The lower and upper estimates may use different partitions."""
    f, xs, ys, lower, upper, n, m, a, b = l.fixes()
    l.intros()
    x_steps = l.have(_monotone_prefix(xs, n), by=[is_partition.defn(xs, n, a, b)])
    y_steps = l.have(_monotone_prefix(ys, m), by=[is_partition.defn(ys, m, a, b)])
    start = l.have(
        xs[0] == ys[0],
        by=[is_partition.defn(xs, n, a, b), is_partition.defn(ys, m, a, b)],
    )
    l.have(n >= 0, by=[is_partition.defn(xs, n, a, b)])
    l.have(m >= 0, by=[is_partition.defn(ys, m, a, b)])
    l.have(xs[n] == b, by=[is_partition.defn(xs, n, a, b)])
    l.have(ys[m] == b, by=[is_partition.defn(ys, m, a, b)])
    compatible = l.have(
        _compatible_cells(xs, ys, lower, upper, n, m),
        by=[_compatible_of_heights(f, xs, ys, lower, upper, n, m)],
    )
    prefix_le = l.specialize(
        _partial_weighted_sum_le,
        xs,
        ys,
        lower,
        upper,
        n,
        m,
        start,
        x_steps,
        y_steps,
        compatible,
    )
    nonnegative = l.have(n + m >= 0, by=[])
    at_length = l.specialize(prefix_le, n + m, nonnegative)
    l.specialize(at_length, n, m, b)
    l.specialize(x_steps, n - 1)
    l.specialize(y_steps, m - 1)
    l.auto(
        by=[
            _partial_weighted_sum_at_end(xs, lower, n),
            _partial_weighted_sum_at_end(ys, upper, m),
        ]
    )


# Any valid cell heights supply a Darboux estimate. Taking the supremum
# of the lower estimates and infimum of the upper ones lets us use
# certificates with loose heights, such as f(tag) plus or minus a tolerance.
lower_sum_values = define(
    "analysis.lower_sum_values",
    [f, a, b],
    Lambda(
        s,
        Exists(
            [xs, n, lower],
            is_partition(xs, n, a, b),
            lower_heights(f, xs, n, lower),
            s == weighted_sum(xs, lower, n),
        ),
    ),
)
upper_sum_values = define(
    "analysis.upper_sum_values",
    [f, a, b],
    Lambda(
        s,
        Exists(
            [xs, n, upper],
            is_partition(xs, n, a, b),
            upper_heights(f, xs, n, upper),
            s == weighted_sum(xs, upper, n),
        ),
    ),
)


has_darboux_integral = define(
    "analysis.has_darboux_integral",
    [f, a, b, I],
    And(
        rset.is_lub(lower_sum_values(f, a, b), I),
        rset.is_glb(upper_sum_values(f, a, b), I),
    ),
)


@Theorem(
    ForAll(
        [f, a, b, s, t],
        lower_sum_values(f, a, b)[s],
        upper_sum_values(f, a, b)[t],
        s <= t,
    )
)
def le_of_mem_lower_sum_values_of_mem_upper_sum_values(l):
    f, a, b, s, t = l.fixes()
    l.unfold(lower_sum_values, upper_sum_values)
    l.beta()
    ls, us = l.intros()
    (xs, n, lower), _ = l.obtain(ls)
    (ys, m, upper), _ = l.obtain(us)
    l.auto(by=[lower_sum_le_upper_sum(f, xs, ys, lower, upper, n, m, a, b)])


L, U = Consts("L U", real.RSet)


def _arbitrarily_close(L, U):
    return ForAll(eps, eps > 0, Exists([s, t], L[s], U[t], t - s < eps))


@Theorem(
    ForAll(
        [L, U, I, eps],
        rset.is_lub(L, I),
        rset.is_glb(U, I),
        eps > 0,
        Exists([s, t], L[s], U[t], t - s < eps),
    )
)
def _exists_close_of_common_bound(l):
    L, U, I, eps = l.fixes()
    l.intros()
    l.have(
        ~rset.is_ub(L, I - eps / 2), by=[rset.le_of_is_lub_of_is_ub(L, I, I - eps / 2)]
    )
    l.have(~rset.is_lb(U, I + eps / 2), by=[rset.is_glb.defn(U, I)])
    lpoint = l.have(
        Exists(s, L[s], I - eps / 2 < s), by=[rset.is_ub.defn(L, I - eps / 2)]
    )
    upoint = l.have(
        Exists(t, U[t], t < I + eps / 2), by=[rset.is_lb.defn(U, I + eps / 2)]
    )
    lo, _ = l.obtain(lpoint)
    hi, _ = l.obtain(upoint)
    l.exists(lo, hi)
    l.auto()


@Theorem(
    ForAll(
        [L, U],
        Exists(s, L[s]),
        Exists(t, U[t]),
        ForAll([s, t], L[s], U[t], s <= t),
        Exists([s, t], rset.is_lub(L, s), rset.is_glb(U, t), s <= t),
    )
)
def _exists_ordered_extrema(l):
    L, U = l.fixes()
    left, right, order = l.intros()
    lo, _ = l.obtain(left)
    hi, _ = l.obtain(right)
    l.have(rset.is_ub(L, hi))
    with l:
        l.unfold(rset.is_ub)
        p = l.fix()
        l.intro()
        l.specialize(order, p, hi)
        l.auto()
    l.have(rset.is_lb(U, lo))
    with l:
        l.unfold(rset.is_lb)
        q = l.fix()
        l.intro()
        l.specialize(order, lo, q)
        l.auto()
    l.have(rset.bdd_above(L), by=[rset.bdd_above.defn(L)])
    l.have(rset.bdd_below(U), by=[rset.bdd_below.defn(U)])
    left = l.have(Exists(s, rset.is_lub(L, s)), by=[rset.exists_is_lub_of_bdd_above(L)])
    right = l.have(
        Exists(t, rset.is_glb(U, t)), by=[rset.exists_is_glb_of_bdd_below(U)]
    )
    supremum, _ = l.obtain(left)
    infimum, _ = l.obtain(right)
    l.exists(supremum, infimum)
    l.split()
    l.assumption()
    l.assumption()
    l.have(rset.is_lb(U, supremum))
    with l:
        l.unfold(rset.is_lb)
        q = l.fix()
        l.intro()
        l.have(rset.is_ub(L, q))
        with l:
            l.unfold(rset.is_ub)
            p = l.fix()
            l.intro()
            l.specialize(order, p, q)
            l.auto()
        l.auto(by=[rset.le_of_is_lub_of_is_ub(L, supremum, q)])
    l.auto(by=[rset.is_glb.defn(U, infimum)])


@Theorem(
    ForAll(
        [L, U],
        ForAll([s, t], L[s], U[t], s <= t),
        _arbitrarily_close(L, U),
        Exists(I, rset.is_lub(L, I), rset.is_glb(U, I)),
    )
)
def _exists_common_bound_of_arbitrarily_close(l):
    L, U = l.fixes()
    _, close = l.intros()
    one_positive = l.have(RealVal(1) > 0, by=[])
    (lo, hi), _ = l.obtain(l.specialize(close, 1, one_positive, keep=True))
    l.have(Exists(s, L[s]), by=[])
    l.have(Exists(t, U[t]), by=[])
    extrema = l.have(
        Exists([s, t], rset.is_lub(L, s), rset.is_glb(U, t), s <= t),
        by=[_exists_ordered_extrema(L, U)],
    )
    (supremum, infimum), _ = l.obtain(extrema)
    l.have(supremum == infimum)
    with l:
        l.contra()
        positive = l.have(infimum - supremum > 0, by=[])
        (p, q), _ = l.obtain(l.specialize(close, infimum - supremum, positive))
        l.auto(
            by=[
                rset.is_ub_of_is_lub(L, supremum),
                rset.is_ub.defn(L, supremum),
                rset.is_glb.defn(U, infimum),
                rset.is_lb.defn(U, infimum),
            ]
        )
    l.exists(supremum)
    l.auto()


@Theorem(
    ForAll(
        [f, a, b],
        Exists(I, has_darboux_integral(f, a, b, I))
        == _arbitrarily_close(lower_sum_values(f, a, b), upper_sum_values(f, a, b)),
    )
)
def darboux_integrability_criterion(l):
    """Abbott 7.2.8 in the two-partition form."""
    f, a, b = l.fixes()
    L, U = lower_sum_values(f, a, b), upper_sum_values(f, a, b)
    l.unfold(has_darboux_integral)
    l.split()
    with l:
        I, _ = l.obtain(l.intro())
        epsilon = l.fix()
        l.intro()
        l.auto(by=[_exists_close_of_common_bound(L, U, I, epsilon)])
    with l:
        l.intro()
        l.have(ForAll([s, t], L[s], U[t], s <= t))
        with l:
            lo, hi = l.fixes()
            l.intros()
            l.auto(
                by=[le_of_mem_lower_sum_values_of_mem_upper_sum_values(f, a, b, lo, hi)]
            )
        l.auto(by=[_exists_common_bound_of_arbitrarily_close(L, U)])


ts = rseq.b
delta, tolerance = Reals("delta tolerance")


offset_samples = define(
    "analysis.offset_samples",
    [f, ts, tolerance],
    Lambda(i, f[ts[i]] + tolerance),
)


@Theorem(
    ForAll(
        [f, xs, ts, n, tolerance],
        n >= 0,
        weighted_sum(xs, offset_samples(f, ts, tolerance), n)
        - weighted_sum(xs, offset_samples(f, ts, -tolerance), n)
        == 2 * tolerance * (xs[n] - xs[0]),
    )
)
def _weighted_sum_gap(l):
    f, xs, ts, n, tolerance = l.fixes()
    l.intro()
    high, low = offset_samples(f, ts, tolerance), offset_samples(f, ts, -tolerance)
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[weighted_sum_zero(xs, high), weighted_sum_zero(xs, low)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[
            weighted_sum_succ(xs, high, k),
            weighted_sum_succ(xs, low, k),
            offset_samples.defn(f, ts, tolerance),
            offset_samples.defn(f, ts, -tolerance),
        ]
    )


@Theorem(
    ForAll(
        [xs, ts, n, a, b],
        is_tagged_partition(xs, ts, n, a, b),
        is_partition(xs, n, a, b),
    )
)
def is_partition_of_is_tagged_partition(l):
    xs, ts, n, a, b = l.fixes()
    l.unfold(is_tagged_partition, is_partition)
    body = l.intro()
    _, _, _, cells = l.andE(body)
    l.split()
    l.auto()
    l.auto()
    l.auto()
    k = l.fix()
    l.intros()
    l.specialize(cells, k)
    l.auto()


@Theorem(
    ForAll(
        [f, xs, ts, n, a, b, delta, tolerance],
        is_tagged_partition(xs, ts, n, a, b),
        is_fine(Lambda(x, delta), xs, ts, n),
        ForAll(
            [x, t],
            real.icc(a, b)[x],
            real.icc(a, b)[t],
            real.abs(x - t) < delta,
            real.abs(f[x] - f[t]) < tolerance,
        ),
        And(
            lower_heights(f, xs, n, offset_samples(f, ts, -tolerance)),
            upper_heights(f, xs, n, offset_samples(f, ts, tolerance)),
        ),
    )
)
def _heights_of_fine_partition(l):
    f, xs, ts, n, a, b, delta, tolerance = l.fixes()
    l.unfold(is_tagged_partition, is_fine)
    _, fine, near = l.intros()
    l.beta(at=fine)
    # Use monotonicity to keep both the sample and the comparison point in [a,b].
    l.have(_monotone_prefix(xs, n), by=[])
    l.have(
        ForAll(i, i >= 0, i <= n, And(xs[0] <= xs[i], xs[i] <= xs[n])),
        by=[le_of_monotone_steps(xs, n)],
    )
    l.unfold(lower_heights, upper_heights)
    l.split()
    for q in (-tolerance, tolerance):
        with l:
            j, point = l.fixes()
            l.intros()
            l.have(real.abs(point - ts[j]) < delta, by=[real.abs.defn(point - ts[j])])
            l.specialize(near, point, ts[j])
            l.auto(
                by=[
                    real.icc.defn(a, b),
                    real.abs.defn(f[point] - f[ts[j]]),
                    offset_samples.defn(f, ts, q),
                ]
            )


def _partition_gap(f, a, b, eps):
    return Exists(
        [xs, n, lower, upper],
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lower),
        upper_heights(f, xs, n, upper),
        weighted_sum(xs, upper, n) - weighted_sum(xs, lower, n) < eps,
    )


@Theorem(
    ForAll(
        [f, a, b, eps],
        a <= b,
        cont_on(f, real.icc(a, b)),
        eps > 0,
        _partition_gap(f, a, b, eps),
    )
)
def exists_small_darboux_gap_of_cont_on(l):
    """Uniform continuity gives a single partition with a small gap."""
    f, a, b, epsilon = l.fixes()
    ordered, _, _ = l.intros()
    tol = epsilon / (4 * (b - a + 1))
    positive = l.have(tol > 0, by=[])
    domain = real.icc(a, b)
    uniform = l.have(
        uniform_cont_on(f, domain),
        by=[is_compact_icc(a, b), uniform_cont_on_of_is_compact(f, domain)],
    )
    radius, witness = l.obtain(
        l.specialize(_exists_uniform_radius, f, domain, tol, uniform, positive)
    )
    l.andE(witness)
    gauge = Lambda(x, radius)
    positive_gauge = l.have(ForAll(x, gauge[x] > 0), by=[])
    partition = l.specialize(
        exists_tagged_partition_is_fine, gauge, a, b, positive_gauge, ordered
    )
    (xs, ts, n), facts = l.obtain(partition)
    l.andE(facts)
    l.have(
        is_partition(xs, n, a, b),
        by=[is_partition_of_is_tagged_partition(xs, ts, n, a, b)],
    )
    low, high = offset_samples(f, ts, -tol), offset_samples(f, ts, tol)
    l.have(
        And(lower_heights(f, xs, n, low), upper_heights(f, xs, n, high)),
        by=[_heights_of_fine_partition(f, xs, ts, n, a, b, radius, tol)],
    )
    l.exists(xs, n, low, high)
    l.auto(by=[_weighted_sum_gap(f, xs, ts, n, tol), is_partition.defn(xs, n, a, b)])


@Theorem(
    ForAll(
        [f, a, b],
        ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_small_partition_gaps(l):
    f, a, b = l.fixes()
    gaps = l.intro()
    l.rw(darboux_integrability_criterion(f, a, b))
    epsilon = l.fix()
    positive = l.intro()
    (xs, n, low, high), _ = l.obtain(l.specialize(gaps, epsilon, positive))
    l.exists(weighted_sum(xs, low, n), weighted_sum(xs, high, n))
    l.split()
    with l:
        l.unfold(lower_sum_values)
        l.beta()
        l.exists(xs, n, low)
        l.auto()
    with l:
        l.unfold(upper_sum_values)
        l.beta()
        l.exists(xs, n, high)
        l.auto()
    l.auto()


@Theorem(
    ForAll(
        [f, a, b],
        a <= b,
        cont_on(f, real.icc(a, b)),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_cont_on(l):
    """Abbott 7.2.9. Continuous functions are Darboux integrable."""
    f, a, b = l.fixes()
    l.intros()
    l.have(ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)))
    with l:
        epsilon = l.fix()
        l.intro()
        l.auto(by=[exists_small_darboux_gap_of_cont_on(f, a, b, epsilon)])
    l.auto(by=[exists_darboux_integral_of_small_partition_gaps(f, a, b)])


B = Reals("B")[0]


@Theorem(
    ForAll(
        [f, a, b, B],
        a <= b,
        ForAll(x, real.icc(a, b)[x], real.abs(f[x]) <= B),
        Exists(
            [s, t],
            rset.is_lub(lower_sum_values(f, a, b), s),
            rset.is_glb(upper_sum_values(f, a, b), t),
            s <= t,
        ),
    )
)
def exists_lower_upper_darboux_integrals(l):
    """Abbott 7.2.5–6. A bounded integrand has ordered lower and upper integrals."""
    f, a, b, B = l.fixes()
    _, bounded = l.intros()
    L, U = lower_sum_values(f, a, b), upper_sum_values(f, a, b)
    points = Lambda(i, If(i <= 0, a, b))
    one = IntVal(1)
    l.have(is_partition(points, one, a, b))
    with l:
        l.unfold(is_partition)
        l.split()
        l.auto()
        l.auto()
        l.auto()
        l.fix()
        l.intros()
        l.auto()
    l.have(Exists(s, L[s]))
    with l:
        heights = Lambda(i, -B)
        l.exists(weighted_sum(points, heights, one))
        l.unfold(lower_sum_values)
        l.beta()
        l.exists(points, one, heights)
        l.split()
        l.assumption()
        l.unfold(lower_heights)
        _, value = l.fixes()
        l.intros()
        l.specialize(bounded, value)
        l.auto(by=[real.icc.defn(a, b), real.abs.defn(f[value])])
        l.auto()
    l.have(Exists(t, U[t]))
    with l:
        heights = Lambda(i, B)
        l.exists(weighted_sum(points, heights, one))
        l.unfold(upper_sum_values)
        l.beta()
        l.exists(points, one, heights)
        l.split()
        l.assumption()
        l.unfold(upper_heights)
        _, value = l.fixes()
        l.intros()
        l.specialize(bounded, value)
        l.auto(by=[real.icc.defn(a, b), real.abs.defn(f[value])])
        l.auto()
    l.have(ForAll([s, t], L[s], U[t], s <= t))
    with l:
        lo, hi = l.fixes()
        l.intros()
        l.auto(by=[le_of_mem_lower_sum_values_of_mem_upper_sum_values(f, a, b, lo, hi)])
    l.auto(by=[_exists_ordered_extrema(L, U)])
