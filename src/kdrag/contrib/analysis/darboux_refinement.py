"""A common refinement of two partitions, independent of rectangle heights."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    ArraySort,
    Const,
    Consts,
    Exists,
    ForAll,
    If,
    IntSort,
    Ints,
    IntVal,
    K,
    Lambda,
    Or,
    Reals,
    Store,
)
import kdrag.int as int_
import kdrag.real as real

from ._darboux_partition import (
    _last_start,
    _monotone_prefix,
    _partial_weighted_sum,
    _partial_weighted_sum_at_end,
    _partial_weighted_sum_at_start,
    _weighted_sum_append,
    is_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_zero,
)

xs, ys, zs, h = Consts("xs ys zs h", real.RSeq)
cells, other = Consts("cells other", ArraySort(IntSort(), IntSort()))
a, b, x, y = Reals("a b x y")
i, n, m, k, p, q, N, M, count = Ints("i n m k p q N M count")
f = Const("f", real.RFun)


refined_heights = define(
    "analysis.refined_partition_heights", [h, cells], Lambda(i, h[cells[i]])
)


_cell_map = define(
    "analysis.partition_cell_map",
    [xs, zs, cells, n, k],
    ForAll(
        i,
        i >= 0,
        i < k,
        And(
            0 <= cells[i],
            cells[i] < n,
            xs[cells[i]] <= zs[i],
            zs[i + 1] <= xs[cells[i] + 1],
        ),
    ),
)


_refines_prefix = define(
    "analysis.refines_partition_prefix",
    [xs, zs, cells, n, k, x],
    And(
        _cell_map(xs, zs, cells, n, k),
        ForAll(
            h,
            weighted_sum(zs, refined_heights(h, cells), k)
            == _partial_weighted_sum(xs, h, n, x),
        ),
    ),
)


@Theorem(
    ForAll(
        [h, cells, k, p],
        refined_heights(h, Store(cells, k, p))
        == Store(refined_heights(h, cells), k, h[p]),
    )
)
def _refined_heights_store(l):
    h, cells, k, p = l.fixes()
    l.auto(
        by=[
            refined_heights.defn(h, Store(cells, k, p)),
            refined_heights.defn(h, cells),
        ]
    )


@Theorem(
    ForAll(
        [zs, k, a, b, x],
        is_partition(zs, k, a, b),
        b <= x,
        is_partition(Store(zs, k + 1, x), k + 1, a, x),
    )
)
def _is_partition_append(l):
    zs, k, a, b, x = l.fixes()
    l.unfold(is_partition)
    partition, _ = l.intros()
    _, _, _, steps = l.andE(partition)
    l.split()
    l.auto()
    l.auto()
    l.auto()
    cell = l.fix()
    l.intros()
    l.specialize(steps, cell)
    l.auto()


@Theorem(
    ForAll(
        [xs, zs, cells, p, n, k, b, x],
        _refines_prefix(xs, zs, cells, p, k, b),
        k >= 0,
        zs[k] == b,
        n > 0,
        Or(p == n, And(p == n - 1, b == xs[n - 1])),
        xs[n - 1] <= b,
        b <= x,
        x <= xs[n],
        _refines_prefix(xs, Store(zs, k + 1, x), Store(cells, k, n - 1), n, k + 1, x),
    )
)
def _refines_prefix_append(l):
    xs, zs, cells, p, n, k, b, x = l.fixes()
    l.unfold(_refines_prefix)
    old, *_ = l.intros()
    old_map, sums = l.andE(old)
    l.split()
    with l:
        l.unfold(_cell_map, at=old_map)
        l.unfold(_cell_map)
        l.fix()
        l.intros()
        l.auto()
    with l:
        heights = l.fix()
        l.specialize(sums, heights)
        l.have(
            _partial_weighted_sum(xs, heights, p, b) + heights[n - 1] * (x - b)
            == _partial_weighted_sum(xs, heights, n, x),
            by=[_partial_weighted_sum_at_end(xs, heights, n - 1)],
        )
        l.auto(
            by=[
                _refined_heights_store(heights, cells, k, n - 1),
                _weighted_sum_append(
                    zs, refined_heights(heights, cells), k, x, heights[n - 1]
                ),
            ]
        )


@Theorem(
    ForAll(
        [xs, N, n, a],
        _monotone_prefix(xs, N),
        xs[0] == a,
        n >= 0,
        n <= N,
        _last_start(xs, n) <= a,
        _refines_prefix(xs, K(IntSort(), a), K(IntSort(), IntVal(0)), n, 0, a),
    )
)
def _refines_prefix_at_start(l):
    xs, N, n, a = l.fixes()
    l.intros()
    l.unfold(_refines_prefix)
    l.split()
    with l:
        l.unfold(_cell_map)
        l.auto()
    with l:
        heights = l.fix()
        l.auto(
            by=[
                weighted_sum_zero(
                    K(IntSort(), a), refined_heights(heights, K(IntSort(), IntVal(0)))
                ),
                _partial_weighted_sum_at_start(xs, heights, N, n),
            ]
        )


def _aligned(xs, ys, n, m, a, x):
    return Exists(
        [zs, k, cells, other],
        is_partition(zs, k, a, x),
        _refines_prefix(xs, zs, cells, n, k, x),
        _refines_prefix(ys, zs, other, m, k, x),
    )


@Theorem(
    ForAll(
        [xs, ys, N, M, a],
        xs[0] == a,
        ys[0] == a,
        _monotone_prefix(xs, N),
        _monotone_prefix(ys, M),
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
                _aligned(xs, ys, n, m, a, x),
            ),
        ),
    )
)
def _exists_aligned_cells(l):
    xs, ys, N, M, a = l.fixes()
    _, _, x_steps, y_steps = l.intros()
    total = l.fix()
    l.intro()
    l.induct(total, using=int_.induct_nat_strong)
    total = l.fix()
    _, prior = l.intros()
    n, m, x = l.fixes()
    l.intros()
    l.cases(Or(n == 0, m == 0), And(n > 0, m > 0))
    with l.case(Or(n == 0, m == 0)):
        l.clear(prior)
        zero_points = K(IntSort(), a)
        zero_cells = K(IntSort(), IntVal(0))
        l.exists(zero_points, IntVal(0), zero_cells, zero_cells)
        l.split()
        with l:
            l.unfold(is_partition)
            l.auto()
        with l:
            l.auto(by=[_refines_prefix_at_start(xs, N, n, a)])
        with l:
            l.auto(by=[_refines_prefix_at_start(ys, M, m, a)])
    with l.case(And(n > 0, m > 0)):
        # Walk backwards to the start of the overlap and drop one source cell.
        left, right = xs[n - 1], ys[m - 1]
        cut = If(left <= right, right, left)
        p, q = If(left <= right, n, n - 1), If(left <= right, m - 1, m)
        nonnegative = l.have(p + q >= 0, by=[])
        smaller = l.have(p + q < total, by=[])
        earlier = l.specialize(prior, p + q, nonnegative, smaller)
        l.specialize(earlier, p, q, cut)
        l.specialize(x_steps, n - 2)
        l.specialize(y_steps, m - 2)
        prefix = l.have(_aligned(xs, ys, p, q, a, cut), by=[])
        (points, length, x_cells, y_cells), _ = l.obtain(prefix)
        l.have(
            And(length >= 0, points[length] == cut),
            by=[is_partition.defn(points, length, a, cut)],
        )
        l.exists(
            Store(points, length + 1, x),
            length + 1,
            Store(x_cells, length, n - 1),
            Store(y_cells, length, m - 1),
        )
        l.split()
        with l:
            l.auto(by=[_is_partition_append(points, length, a, cut, x)])
        with l:
            l.auto(
                by=[_refines_prefix_append(xs, points, x_cells, p, n, length, cut, x)]
            )
        with l:
            l.auto(
                by=[_refines_prefix_append(ys, points, y_cells, q, m, length, cut, x)]
            )


partition_refinement = define(
    "analysis.partition_refinement",
    [xs, zs, cells, n, k],
    And(
        _cell_map(xs, zs, cells, n, k),
        ForAll(
            h, weighted_sum(zs, refined_heights(h, cells), k) == weighted_sum(xs, h, n)
        ),
    ),
)


@Theorem(
    ForAll(
        [xs, zs, cells, n, k],
        n >= 0,
        _refines_prefix(xs, zs, cells, n, k, xs[n]),
        partition_refinement(xs, zs, cells, n, k),
    )
)
def _refinement_of_complete_prefix(l):
    xs, zs, cells, n, k = l.fixes()
    l.unfold(_refines_prefix, partition_refinement)
    _, prefix = l.intros()
    _, sums = l.andE(prefix)
    l.split()
    l.assumption()
    heights = l.fix()
    l.specialize(sums, heights)
    l.auto(by=[_partial_weighted_sum_at_end(xs, heights, n)])


def _common_refinement(xs, ys, n, m, a, b):
    return Exists(
        [zs, k, cells, other],
        is_partition(zs, k, a, b),
        partition_refinement(xs, zs, cells, n, k),
        partition_refinement(ys, zs, other, m, k),
    )


@Theorem(
    ForAll(
        [xs, ys, n, m, a, b],
        is_partition(xs, n, a, b),
        is_partition(ys, m, a, b),
        _common_refinement(xs, ys, n, m, a, b),
    )
)
def exists_common_partition_refinement(l):
    """A common refinement preserves the weighted sum for every choice of heights."""
    xs, ys, n, m, a, b = l.fixes()
    l.intros()
    xp, yp = is_partition.defn(xs, n, a, b), is_partition.defn(ys, m, a, b)
    with l:
        left = l.have(xs[0] == a, by=[xp])
        right = l.have(ys[0] == a, by=[yp])
        x_steps = l.have(_monotone_prefix(xs, n), by=[xp])
        y_steps = l.have(_monotone_prefix(ys, m), by=[yp])
        nonnegative = l.have(n + m >= 0, by=[xp, yp])
        aligned = l.specialize(
            _exists_aligned_cells(xs, ys, n, m, a), left, right, x_steps, y_steps
        )
        l.specialize(l.specialize(aligned, n + m, nonnegative), n, m, b)
        l.specialize(x_steps, n - 1)
        l.specialize(y_steps, m - 1)
        initial = l.have(_aligned(xs, ys, n, m, a, b), by=[xp, yp])
        (points, length, left_cells, right_cells), facts = l.obtain(initial)
        l.andE(facts)
        l.exists(points, length, left_cells, right_cells)
        l.split()
        with l:
            l.assumption()
        with l:
            l.auto(
                by=[
                    xp,
                    _refinement_of_complete_prefix(xs, points, left_cells, n, length),
                ]
            )
        with l:
            l.auto(
                by=[
                    yp,
                    _refinement_of_complete_prefix(ys, points, right_cells, m, length),
                ]
            )


def _refined_bounds_statement(bounds):
    return ForAll(
        [f, xs, zs, cells, h, n, k],
        partition_refinement(xs, zs, cells, n, k),
        bounds(f, xs, n, h),
        bounds(f, zs, k, refined_heights(h, cells)),
    )


def _prove_refined_bounds(l, bounds):
    f, xs, zs, cells, h, n, k = l.fixes()
    l.unfold(bounds, partition_refinement)
    refinement, given = l.intros()
    mapping, _ = l.andE(refinement)
    cell, value = l.fixes()
    l.intros()
    entries = l.have(
        ForAll(
            i,
            i >= 0,
            i < k,
            And(
                0 <= cells[i],
                cells[i] < n,
                xs[cells[i]] <= zs[i],
                zs[i + 1] <= xs[cells[i] + 1],
            ),
        ),
        by=[_cell_map.defn(xs, zs, cells, n, k)],
    )
    l.specialize(entries, cell)
    l.specialize(given, cells[cell], value)
    l.auto(by=[refined_heights.defn(h, cells)])


@Theorem(_refined_bounds_statement(lower_heights))
def lower_heights_refinement(l):
    _prove_refined_bounds(l, lower_heights)


@Theorem(_refined_bounds_statement(upper_heights))
def upper_heights_refinement(l):
    _prove_refined_bounds(l, upper_heights)


@Theorem(
    ForAll(
        [xs, zs, cells, h, n, k],
        partition_refinement(xs, zs, cells, n, k),
        weighted_sum(zs, refined_heights(h, cells), k) == weighted_sum(xs, h, n),
    )
)
def weighted_sum_refinement(l):
    xs, zs, cells, h, n, k = l.fixes()
    l.unfold(partition_refinement)
    _, sums = l.andE(l.intro())
    l.specialize(sums, h)
    l.assumption()
