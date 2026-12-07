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
from ._darboux_partition import (
    _monotone_prefix,
    is_partition as is_partition,
    lower_heights as lower_heights,
    upper_heights as upper_heights,
    weighted_sum as weighted_sum,
    weighted_sum_succ as weighted_sum_succ,
    weighted_sum_zero as weighted_sum_zero,
)
from .darboux_refinement import (
    _common_refinement,
    exists_common_partition_refinement,
    lower_heights_refinement,
    refined_heights,
    upper_heights_refinement,
    weighted_sum_refinement,
)
from .compact import is_compact_icc, uniform_cont_on_of_is_compact
from .cont import cont_on, uniform_cont_on

xs, ys, lower, upper = Consts("xs ys lower upper", real.RSeq)
f, g = real.f, real.g
a, b, x, s, t, eps, I, J = Reals("a b x s t eps I J")
i, n, m, k = Ints("i n m k")
zs, lo, hi, low, high = Consts("zs lo hi low high", real.RSeq)


_rectangle_pair = define(
    "analysis.darboux_rectangle_pair",
    [f, zs, k, a, b, low, high, s, t],
    And(
        is_partition(zs, k, a, b),
        lower_heights(f, zs, k, low),
        upper_heights(f, zs, k, high),
        weighted_sum(zs, low, k) == s,
        weighted_sum(zs, high, k) == t,
    ),
)


@Theorem(
    ForAll(
        [f, xs, ys, lo, hi, n, m, a, b],
        is_partition(xs, n, a, b),
        is_partition(ys, m, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, ys, m, hi),
        Exists(
            [zs, k, low, high],
            _rectangle_pair(
                f,
                zs,
                k,
                a,
                b,
                low,
                high,
                weighted_sum(xs, lo, n),
                weighted_sum(ys, hi, m),
            ),
        ),
    )
)
def _exists_common_partition(l):
    f, xs, ys, lo, hi, n, m, a, b = l.fixes()
    l.intros()
    common = l.have(
        _common_refinement(xs, ys, n, m, a, b),
        by=[exists_common_partition_refinement(xs, ys, n, m, a, b)],
    )
    (points, length, left_cells, right_cells), facts = l.obtain(common)
    l.andE(facts)
    low = refined_heights(lo, left_cells)
    high = refined_heights(hi, right_cells)
    l.exists(points, length, low, high)
    l.unfold(_rectangle_pair)
    l.split()
    l.assumption()
    with l:
        l.auto(by=[lower_heights_refinement(f, xs, points, left_cells, lo, n, length)])
    with l:
        l.auto(by=[upper_heights_refinement(f, ys, points, right_cells, hi, m, length)])
    with l:
        l.auto(by=[weighted_sum_refinement(xs, points, left_cells, lo, n, length)])
    with l:
        l.auto(by=[weighted_sum_refinement(ys, points, right_cells, hi, m, length)])


@Theorem(
    ForAll(
        [f, xs, n, a, b, lower, upper],
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lower),
        upper_heights(f, xs, n, upper),
        weighted_sum(xs, lower, n) <= weighted_sum(xs, upper, n),
    )
)
def _weighted_sum_le_on_partition(l):
    f, xs, n, a, b, lower, upper = l.fixes()
    part, low, high = l.intros()
    l.unfold(is_partition, at=part)
    l.unfold(lower_heights, at=low)
    l.unfold(upper_heights, at=high)
    l.have(ForAll(i, i >= 0, i < n, And(xs[i] <= xs[i + 1], lower[i] <= upper[i])))
    with l:
        cell = l.fix()
        l.intros()
        l.have(xs[cell] <= xs[cell + 1], by=[])
        l.have(lower[cell] <= f[xs[cell]], by=[])
        l.have(f[xs[cell]] <= upper[cell], by=[])
        l.auto()
    l.have(n >= 0, by=[])
    l.have(
        ForAll(
            k, k >= 0, k <= n, weighted_sum(xs, lower, k) <= weighted_sum(xs, upper, k)
        )
    )
    with l:
        length = l.fix()
        l.intro()
        l.induct(length, using=int_.induct_nat)
        l.auto(by=[weighted_sum_zero(xs, lower), weighted_sum_zero(xs, upper)])
        cell = l.fix()
        l.intros()
        l.auto(
            by=[weighted_sum_succ(xs, lower, cell), weighted_sum_succ(xs, upper, cell)]
        )
        l.assumption()
    l.auto()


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
    lower_sum = weighted_sum(xs, lower, n)
    upper_sum = weighted_sum(ys, upper, m)
    common = l.have(
        Exists(
            [zs, k, low, high],
            _rectangle_pair(f, zs, k, a, b, low, high, lower_sum, upper_sum),
        ),
        by=[_exists_common_partition(f, xs, ys, lower, upper, n, m, a, b)],
    )
    (points, length, lower_rects, upper_rects), facts = l.obtain(common)
    l.unfold(_rectangle_pair, at=facts)
    l.auto(
        by=[
            _weighted_sum_le_on_partition(
                f, points, length, a, b, lower_rects, upper_rects
            )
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
        [f, g, a, b, I, J],
        f == g,
        I == J,
        has_darboux_integral(g, a, b, J),
        has_darboux_integral(f, a, b, I),
    )
)
def has_darboux_integral_congr(l):
    """Substitute an equal integrand or integral value."""
    l.fixes()
    l.intros()
    l.auto(by=[])


@Theorem(
    ForAll(
        [f, a, b, I, J],
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(f, a, b, J),
        I == J,
    )
)
def has_darboux_integral_unique(l):
    """The lower integral determines the value."""
    f, a, b, I, J = l.fixes()
    l.unfold(has_darboux_integral)
    l.intros()
    lower = lower_sum_values(f, a, b)
    l.have(rset.is_ub(lower, I), by=[rset.is_ub_of_is_lub(lower, I)])
    l.have(rset.is_ub(lower, J), by=[rset.is_ub_of_is_lub(lower, J)])
    l.auto(
        by=[
            rset.le_of_is_lub_of_is_ub(lower, I, J),
            rset.le_of_is_lub_of_is_ub(lower, J, I),
        ]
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
    ls, us = l.intros()
    (xs, n, lower), _ = l.obtain(ls)
    (ys, m, upper), _ = l.obtain(us)
    l.auto(by=[lower_sum_le_upper_sum(f, xs, ys, lower, upper, n, m, a, b)])


@Theorem(
    ForAll(
        [f, xs, n, a, b, lo, hi, s, t, I],
        _rectangle_pair(f, xs, n, a, b, lo, hi, s, t),
        has_darboux_integral(f, a, b, I),
        And(s <= I, I <= t),
    )
)
def _integral_between_rectangle_sums(l):
    f, xs, n, a, b, lo, hi, s, t, I = l.fixes()
    pair, integrable = l.intros()
    l.unfold(_rectangle_pair, at=pair)
    lower, upper = lower_sum_values(f, a, b), upper_sum_values(f, a, b)
    l.have(lower[s])
    with l:
        l.unfold(lower_sum_values)
        l.exists(xs, n, lo)
        l.auto()
    l.have(upper[t])
    with l:
        l.unfold(upper_sum_values)
        l.exists(xs, n, hi)
        l.auto()
    l.unfold(has_darboux_integral, at=integrable)
    l.have(rset.is_ub(lower, I), by=[rset.is_ub_of_is_lub(lower, I)])
    l.have(rset.is_lb(upper, I), by=[rset.is_glb.defn(upper, I)])
    l.auto(by=[rset.is_ub.defn(lower, I), rset.is_lb.defn(upper, I)])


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
        l.exists(xs, n, low)
        l.auto()
    with l:
        l.unfold(upper_sum_values)
        l.exists(xs, n, high)
        l.auto()
    l.auto()


@Theorem(
    ForAll(
        [f, a, b],
        Exists(I, has_darboux_integral(f, a, b, I))
        == ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)),
    )
)
def darboux_partition_integrability_criterion(l):
    """Abbott 7.2.8. A single partition can make the upper and lower sums arbitrarily close."""
    f, a, b = l.fixes()
    l.split()
    with l:
        l.rw(darboux_integrability_criterion(f, a, b), at=l.intro())
        epsilon = l.fix()
        positive = l.intro()
        close = l.have(
            _arbitrarily_close(lower_sum_values(f, a, b), upper_sum_values(f, a, b)),
            by=[],
        )
        (s, t), estimates = l.obtain(l.specialize(close, epsilon, positive))
        lower, upper, _ = l.andE(estimates)
        l.unfold(lower_sum_values, at=lower)
        l.unfold(upper_sum_values, at=upper)
        # Unfolding the set membership beta-reduces the defining lambda.
        lower = l.have(
            Exists(
                [xs, n, lo],
                is_partition(xs, n, a, b),
                lower_heights(f, xs, n, lo),
                s == weighted_sum(xs, lo, n),
            ),
            by=[],
        )
        upper = l.have(
            Exists(
                [ys, m, hi],
                is_partition(ys, m, a, b),
                upper_heights(f, ys, m, hi),
                t == weighted_sum(ys, hi, m),
            ),
            by=[],
        )
        (x_points, x_count, x_heights), _ = l.obtain(lower)
        (y_points, y_count, y_heights), _ = l.obtain(upper)
        common = l.have(
            Exists(
                [zs, k, low, high], _rectangle_pair(f, zs, k, a, b, low, high, s, t)
            ),
            by=[
                _exists_common_partition(
                    f, x_points, y_points, x_heights, y_heights, x_count, y_count, a, b
                )
            ],
        )
        (points, length, lower_rects, upper_rects), _ = l.obtain(common)
        l.exists(points, length, lower_rects, upper_rects)
        l.auto(
            by=[
                _rectangle_pair.defn(
                    f, points, length, a, b, lower_rects, upper_rects, s, t
                )
            ]
        )
    with l:
        l.intro()
        l.auto(by=[exists_darboux_integral_of_small_partition_gaps(f, a, b)])


@Theorem(
    ForAll(
        [f, a, b, eps],
        Exists(I, has_darboux_integral(f, a, b, I)),
        eps > 0,
        _partition_gap(f, a, b, eps),
    )
)
def partition_gap_of_integrable(l):
    """Extract a small-gap partition at a specified tolerance."""
    f, a, b, epsilon = l.fixes()
    _, positive = l.intros()
    gaps = l.have(
        ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)),
        by=[darboux_partition_integrability_criterion(f, a, b)],
    )
    l.specialize(gaps, epsilon, positive)
    l.assumption()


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
