"""Lebesgue's criterion for Darboux integrability."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    Consts,
    Eq,
    Exists,
    ForAll,
    If,
    Implies,
    Ints,
    Lambda,
    RealVal,
    Reals,
)
import kdrag.theories.int as int_
import kdrag.contrib.junk_drawer.real as real
from kdrag.contrib.junk_drawer.real import rseq

from ._choice import axiom_of_choice
from .cover_length import (
    cover_progress,
    cover_progress_bounds,
    le_cover_progress_of_contained,
)
from .darboux_integral import (
    _partition_gap,
    exists_darboux_integral_of_small_partition_gaps,
    has_darboux_integral,
    is_partition,
    is_partition_of_is_tagged_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .compact import is_compact, is_compact_icc
from .integral import (
    exists_tagged_partition_is_fine,
    is_fine,
    is_tagged_partition,
    le_of_monotone_steps,
    mem_icc_of_is_tagged_partition,
)
from .lebesgue_necessity import is_measure_zero_oscillation_set_of_darboux_integrable
from .null_cover import (
    _nonnegative_lengths,
    finite_interval_cover,
    interval_lengths,
    is_measure_zero,
    is_measure_zero_mono,
    exists_small_finite_cover_of_is_compact_of_is_measure_zero,
)
from .null_union import is_measure_zero_iunion
from .oscillation import (
    _alpha_at_index,
    _oscillation_bound,
    alpha_cont_within_at,
    discontinuity_set,
    discontinuity_set_eq_iunion_oscillation_set,
    alpha_cont_within_at_of_cont_within_at,
    is_compact_oscillation_set,
    oscillation_set,
)

f, D, H = Consts("f D H", real.RFun)
A = real.A
lo, hi, xs, ts, low, high = Consts("lo hi xs ts low high", real.RSeq)
i, j, n, m = Ints("i j n m")
a, b, x, y, z, t, d, delta, alpha, B, eps, budget, I = Reals(
    "a b x y z t d delta alpha B eps budget I"
)


def _ball_covered(lo, hi, m, t, d):
    return Exists(j, j >= 0, j < m, lo[j] <= t - d, t + d <= hi[j])


def _near_tag(f, A, t, d, alpha):
    return ForAll(z, A[z], real.abs(t - z) < d, real.abs(f[z] - f[t]) < alpha)


def _good_radius(f, A, lo, hi, m, t, d, alpha):
    bad = oscillation_set(f, A, alpha)
    return And(
        d > 0,
        Implies(
            A[t],
            If(bad[t], _ball_covered(lo, hi, m, t, d), _near_tag(f, A, t, d, alpha)),
        ),
    )


@Theorem(
    ForAll(
        [f, A, lo, hi, m, t, alpha],
        finite_interval_cover(oscillation_set(f, A, alpha), lo, hi, m),
        Exists(d, _good_radius(f, A, lo, hi, m, t, d, alpha)),
    )
)
def _exists_good_radius(l):
    f, A, lo, hi, m, t, alpha = l.fixes()
    l.intro()
    bad = oscillation_set(f, A, alpha)
    l.cases(~A[t], bad[t], And(A[t], ~bad[t]))
    with l.case(~A[t]):
        l.exists(RealVal(1))
        l.auto()
    with l.case(bad[t]):
        opened = l.have(
            finite_interval_cover.defn(bad, lo, hi, m).thm.arg(1),
            by=[finite_interval_cover.defn(bad, lo, hi, m)],
        )
        member = l.have(bad[t], by=[])
        interval, _ = l.obtain(l.specialize(opened, t, member))
        radius = real.min(t - lo[interval], hi[interval] - t) / 2
        l.exists(radius)
        l.split()
        l.auto(by=[real.min.defn(t - lo[interval], hi[interval] - t)])
        l.have(_ball_covered(lo, hi, m, t, radius))
        with l:
            l.exists(interval)
            l.auto(by=[real.min.defn(t - lo[interval], hi[interval] - t)])
        l.auto()
    with l.case(And(A[t], ~bad[t])):
        l.have(
            alpha_cont_within_at(f, A, t, alpha), by=[oscillation_set.defn(f, A, alpha)]
        )
        local = l.have(
            Exists(delta, delta > 0, _oscillation_bound(f, A, t, alpha, delta)),
            by=[alpha_cont_within_at.defn(f, A, t, alpha)],
        )
        radius, facts = l.obtain(local)
        _, close = l.andE(facts)
        l.have(_near_tag(f, A, t, radius, alpha))
        with l:
            point = l.fix()
            l.intros()
            l.specialize(close, point, t)
            l.auto(by=[real.abs.defn(t - t)])
        l.exists(radius)
        l.auto()


gauge_controls = define(
    "analysis.oscillation_gauge",
    [f, A, lo, hi, m, alpha, D],
    ForAll(t, _good_radius(f, A, lo, hi, m, t, D[t], alpha)),
)


@Theorem(
    ForAll(
        [f, A, lo, hi, m, alpha],
        finite_interval_cover(oscillation_set(f, A, alpha), lo, hi, m),
        Exists(D, gauge_controls(f, A, lo, hi, m, alpha, D)),
    )
)
def _exists_oscillation_gauge(l):
    f, A, lo, hi, m, alpha = l.fixes()
    cover = l.intro()
    radii = Lambda([x, y], _good_radius(f, A, lo, hi, m, x, y, alpha))
    available = l.have(ForAll(x, Exists(y, radii[x, y])))
    with l:
        point = l.fix()
        # Pick the radius before reducing the lambda application.
        radius, _ = l.obtain(
            l.specialize(_exists_good_radius, f, A, lo, hi, m, point, alpha, cover)
        )
        l.exists(radius)
        l.beta()
        l.assumption()
    gauge, witness = l.obtain(l.specialize(axiom_of_choice, radii, available))
    l.exists(gauge)
    l.unfold(gauge_controls)
    point = l.fix()
    l.specialize(witness, point)
    l.auto()


def _chosen_heights(f, A, ts, alpha, B, upper):
    bad = oscillation_set(f, A, alpha)
    sign = 1 if upper else -1
    return Lambda(i, If(bad[ts[i]], sign * B, f[ts[i]] + sign * alpha))


def _pointwise_bounded(f, A, B):
    return ForAll(x, A[x], real.abs(f[x]) <= B)


@Theorem(
    ForAll(
        [D, xs, ts, n, a, b, i, x],
        is_tagged_partition(xs, ts, n, a, b),
        is_fine(D, xs, ts, n),
        i >= 0,
        i < n,
        xs[i] <= x,
        x <= xs[i + 1],
        And(real.icc(a, b)[x], real.icc(a, b)[ts[i]], real.abs(ts[i] - x) < D[ts[i]]),
    )
)
def _mem_of_fine_cell(l):
    D, xs, ts, n, a, b, i, x = l.fixes()
    l.intros()
    l.have(
        is_partition(xs, n, a, b),
        by=[is_partition_of_is_tagged_partition(xs, ts, n, a, b)],
    )
    l.have(
        ForAll(j, j >= 0, j <= n, And(a <= xs[j], xs[j] <= b)),
        by=[is_partition.defn(xs, n, a, b), le_of_monotone_steps(xs, n)],
    )
    l.auto(
        by=[
            real.icc.defn(a, b),
            is_fine.defn(D, xs, ts, n),
            mem_icc_of_is_tagged_partition(xs, ts, n, a, b),
            real.abs.defn(ts[i] - x),
        ]
    )


@Theorem(
    ForAll(
        [f, D, lo, hi, m, xs, ts, n, a, b, alpha, B],
        _pointwise_bounded(f, real.icc(a, b), B),
        gauge_controls(f, real.icc(a, b), lo, hi, m, alpha, D),
        is_tagged_partition(xs, ts, n, a, b),
        is_fine(D, xs, ts, n),
        And(
            lower_heights(
                f, xs, n, _chosen_heights(f, real.icc(a, b), ts, alpha, B, False)
            ),
            upper_heights(
                f, xs, n, _chosen_heights(f, real.icc(a, b), ts, alpha, B, True)
            ),
        ),
    )
)
def _chosen_heights_bound_values(l):
    f, D, lo, hi, m, xs, ts, n, a, b, alpha, B = l.fixes()
    bounded, _, _, _ = l.intros()
    A = real.icc(a, b)
    gauge = l.have(
        gauge_controls.defn(f, A, lo, hi, m, alpha, D).thm.arg(1),
        by=[gauge_controls.defn(f, A, lo, hi, m, alpha, D)],
    )
    l.unfold(lower_heights, upper_heights)
    l.split()
    for _ in range(2):
        with l:
            cell, point = l.fixes()
            l.intros()
            tag = ts[cell]
            l.have(
                And(A[point], A[tag], real.abs(tag - point) < D[tag]),
                by=[_mem_of_fine_cell(D, xs, ts, n, a, b, cell, point)],
            )
            l.specialize(bounded, point)
            l.specialize(gauge, tag)
            bad = oscillation_set(f, A, alpha)[tag]
            l.cases(bad, ~bad)
            with l.case(bad):
                l.auto(by=[real.abs.defn(f[point])])
            with l.case(~bad):
                good = l.have(_near_tag(f, A, tag, D[tag], alpha), by=[])
                l.specialize(good, point)
                l.auto(by=[real.abs.defn(f[point] - f[tag])])


def _cell_budget(H, xs, low, high, i):
    return (high[i] - low[i]) * (xs[i + 1] - xs[i]) <= H[xs[i + 1]] - H[xs[i]]


@Theorem(
    ForAll(
        [H, xs, low, high, n],
        n >= 0,
        ForAll(i, i >= 0, i < n, _cell_budget(H, xs, low, high, i)),
        weighted_sum(xs, high, n) - weighted_sum(xs, low, n) <= H[xs[n]] - H[xs[0]],
    )
)
def _gap_le_of_cell_budgets(l):
    H, xs, low, high, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(xs, low), weighted_sum_zero(xs, high)])
    cell = l.fix()
    _, _, budgets = l.intros()
    l.have(ForAll(i, i >= 0, i < cell, _cell_budget(H, xs, low, high, i)), by=[])
    l.specialize(budgets, cell)
    l.auto(by=[weighted_sum_succ(xs, low, cell), weighted_sum_succ(xs, high, cell)])


def _budget_function(lo, hi, m, alpha, B):
    return Lambda(x, 2 * alpha * x + 2 * B * cover_progress(lo, hi, m, x))


@Theorem(
    ForAll(
        [f, D, lo, hi, m, xs, ts, n, a, b, alpha, B, i],
        m >= 0,
        alpha >= 0,
        B >= 0,
        _nonnegative_lengths(lo, hi),
        gauge_controls(f, real.icc(a, b), lo, hi, m, alpha, D),
        is_tagged_partition(xs, ts, n, a, b),
        is_fine(D, xs, ts, n),
        i >= 0,
        i < n,
        _cell_budget(
            _budget_function(lo, hi, m, alpha, B),
            xs,
            _chosen_heights(f, real.icc(a, b), ts, alpha, B, False),
            _chosen_heights(f, real.icc(a, b), ts, alpha, B, True),
            i,
        ),
    )
)
def _cell_budget_of_oscillation_gauge(l):
    f, D, lo, hi, m, xs, ts, n, a, b, alpha, B, i = l.fixes()
    l.intros()
    A = real.icc(a, b)
    tag, left, right = ts[i], xs[i], xs[i + 1]
    tagged = is_tagged_partition.defn(xs, ts, n, a, b)
    fine = is_fine.defn(D, xs, ts, n)
    l.have(left <= right, by=[tagged])
    spent = cover_progress(lo, hi, m, right) - cover_progress(lo, hi, m, left)
    l.have(spent >= 0, by=[cover_progress_bounds(lo, hi, m, left, right)])
    bad = oscillation_set(f, A, alpha)[tag]
    l.cases(~bad, bad)
    with l.case(~bad):
        l.auto()
    with l.case(bad):
        control = l.have(
            gauge_controls.defn(f, A, lo, hi, m, alpha, D).thm.arg(1),
            by=[gauge_controls.defn(f, A, lo, hi, m, alpha, D)],
        )
        l.specialize(control, tag)
        l.have(A[tag], by=[oscillation_set.defn(f, A, alpha)])
        covered = l.have(_ball_covered(lo, hi, m, tag, D[tag]), by=[])
        interval, _ = l.obtain(covered)
        l.have(
            right - left <= spent,
            by=[fine, le_cover_progress_of_contained(lo, hi, m, left, right, interval)],
        )
        l.auto()


@Theorem(
    ForAll(
        [f, a, b, lo, hi, m, alpha, B, budget, eps],
        a <= b,
        alpha > 0,
        B >= 0,
        m >= 0,
        _nonnegative_lengths(lo, hi),
        _pointwise_bounded(f, real.icc(a, b), B),
        finite_interval_cover(oscillation_set(f, real.icc(a, b), alpha), lo, hi, m),
        rseq.finsum(interval_lengths(lo, hi), m) <= budget,
        2 * alpha * (b - a) + 2 * B * budget < eps,
        _partition_gap(f, a, b, eps),
    )
)
def partition_gap_of_small_oscillation_cover(l):
    """A fine partition spends the length budget only on its bad cells."""
    f, a, b, lo, hi, m, alpha, B, budget, epsilon = l.fixes()
    ordered, *_ = l.intros()
    A = real.icc(a, b)
    chosen = l.have(
        Exists(D, gauge_controls(f, A, lo, hi, m, alpha, D)),
        by=[_exists_oscillation_gauge(f, A, lo, hi, m, alpha)],
    )
    gauge, _ = l.obtain(chosen)
    l.have(
        ForAll(x, gauge[x] > 0), by=[gauge_controls.defn(f, A, lo, hi, m, alpha, gauge)]
    )
    positive = l.have(ForAll(x, gauge[x] > 0), by=[])
    partition = l.specialize(
        exists_tagged_partition_is_fine, gauge, a, b, positive, ordered
    )
    (xs, ts, n), facts = l.obtain(partition)
    l.andE(facts)
    l.have(
        is_partition(xs, n, a, b),
        by=[is_partition_of_is_tagged_partition(xs, ts, n, a, b)],
    )
    low = _chosen_heights(f, A, ts, alpha, B, False)
    high = _chosen_heights(f, A, ts, alpha, B, True)
    allowed = _budget_function(lo, hi, m, alpha, B)
    l.have(ForAll(i, i >= 0, i < n, _cell_budget(allowed, xs, low, high, i)))
    with l:
        cell = l.fix()
        l.intros()
        l.auto(
            by=[
                _cell_budget_of_oscillation_gauge(
                    f, gauge, lo, hi, m, xs, ts, n, a, b, alpha, B, cell
                )
            ]
        )
    l.have(
        weighted_sum(xs, high, n) - weighted_sum(xs, low, n) <= allowed[b] - allowed[a],
        by=[
            is_partition.defn(xs, n, a, b),
            _gap_le_of_cell_budgets(allowed, xs, low, high, n),
        ],
    )
    l.have(
        cover_progress(lo, hi, m, b) - cover_progress(lo, hi, m, a) <= budget,
        by=[cover_progress_bounds(lo, hi, m, a, b)],
    )
    l.exists(xs, n, low, high)
    l.auto(
        by=[
            _chosen_heights_bound_values(f, gauge, lo, hi, m, xs, ts, n, a, b, alpha, B)
        ]
    )


@Theorem(
    ForAll(
        [f, A, alpha],
        alpha > 0,
        oscillation_set(f, A, alpha) <= discontinuity_set(f, A),
    )
)
def oscillation_set_subset_discontinuity_set(l):
    f, A, alpha = l.fixes()
    l.intro()
    bad, discontinuous = oscillation_set(f, A, alpha), discontinuity_set(f, A)
    l.have(ForAll(x, bad[x], discontinuous[x]))
    with l:
        point = l.fix()
        l.intro()
        l.auto(
            by=[
                oscillation_set.defn(f, A, alpha),
                discontinuity_set.defn(f, A),
                alpha_cont_within_at_of_cont_within_at(f, A, point, alpha),
            ]
        )
    l.auto()


@Theorem(
    ForAll(
        [f, a, b, B],
        a <= b,
        B >= 0,
        _pointwise_bounded(f, real.icc(a, b), B),
        is_measure_zero(discontinuity_set(f, real.icc(a, b))),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_is_measure_zero_discontinuities(l):
    """Abbott 7.6.5, sufficiency. Use a short cover at each oscillation scale."""
    f, a, b, B = l.fixes()
    l.intros()
    l.apply(exists_darboux_integral_of_small_partition_gaps(f, a, b))
    epsilon = l.fix()
    l.intro()
    # Allocate half the error to small oscillation and half to the cover.
    alpha = epsilon / (4 * (b - a + 1))
    budget = epsilon / (4 * (B + 1))
    A = real.icc(a, b)
    bad = oscillation_set(f, A, alpha)
    l.have(
        And(alpha > 0, budget > 0, 2 * alpha * (b - a) + 2 * B * budget < epsilon),
        by=[],
    )
    l.have(
        is_measure_zero(bad),
        by=[
            oscillation_set_subset_discontinuity_set(f, A, alpha),
            is_measure_zero_mono(discontinuity_set(f, A), bad),
        ],
    )
    l.have(
        is_compact(bad),
        by=[is_compact_icc(a, b), is_compact_oscillation_set(f, A, alpha)],
    )
    short = l.have(
        Exists(
            [lo, hi, n],
            n >= 0,
            finite_interval_cover(bad, lo, hi, n),
            _nonnegative_lengths(lo, hi),
            rseq.finsum(interval_lengths(lo, hi), n) <= budget,
        ),
        by=[exists_small_finite_cover_of_is_compact_of_is_measure_zero(bad, budget)],
    )
    (lower, upper, count), _ = l.obtain(short)
    l.auto(
        by=[
            partition_gap_of_small_oscillation_cover(
                f, a, b, lower, upper, count, alpha, B, budget, epsilon
            )
        ]
    )


@Theorem(
    ForAll(
        [f, a, b, I],
        has_darboux_integral(f, a, b, I),
        is_measure_zero(discontinuity_set(f, real.icc(a, b))),
    )
)
def is_measure_zero_discontinuities_of_has_darboux_integral(l):
    """The discontinuity set is the countable union of null oscillation sets."""
    f, a, b, I = l.fixes()
    l.intro()
    A = real.icc(a, b)
    scales = Lambda(n, oscillation_set(f, A, _alpha_at_index(n)))
    l.rw(discontinuity_set_eq_iunion_oscillation_set(f, A))
    l.apply(is_measure_zero_iunion(scales))
    index = l.fix()
    l.intro()
    l.auto(
        by=[
            is_measure_zero_oscillation_set_of_darboux_integrable(
                f, a, b, I, _alpha_at_index(index)
            )
        ]
    )


@Theorem(
    ForAll(
        [f, a, b, B],
        a <= b,
        B >= 0,
        _pointwise_bounded(f, real.icc(a, b), B),
        Eq(
            Exists(I, has_darboux_integral(f, a, b, I)),
            is_measure_zero(discontinuity_set(f, real.icc(a, b))),
        ),
    )
)
def lebesgue_criterion(l):
    """Abbott 7.6.5. A bounded function is integrable iff its discontinuities are null."""
    f, a, b, B = l.fixes()
    l.intros()
    l.split()
    with l:
        integral, _ = l.obtain(l.intro())
        l.auto(
            by=[
                is_measure_zero_discontinuities_of_has_darboux_integral(
                    f, a, b, integral
                )
            ]
        )
    with l:
        l.intro()
        l.auto(
            by=[exists_darboux_integral_of_is_measure_zero_discontinuities(f, a, b, B)]
        )
