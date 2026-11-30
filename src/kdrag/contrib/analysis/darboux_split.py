"""Restriction and additivity of the Darboux integral on adjacent intervals."""

from kdrag import Theorem, define
from kdrag.smt import And, Bool, Consts, Exists, ForAll, If, Ints, Lambda, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rset

from .darboux_integral import (
    _partition_gap,
    _rectangle_pair,
    _weighted_sum_le_on_partition,
    darboux_partition_integrability_criterion,
    has_darboux_integral,
    is_partition,
    lower_heights,
    lower_sum_values,
    upper_heights,
    upper_sum_values,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .darboux_interval import exists_darboux_integral_join, partition_gap_of_integrable

f = real.f
xs, h, lo, hi = Consts("xs h lo hi", real.RSeq)
i, n = Ints("i n")
a, b, c, x, I, J, K, s, t, eps = Reals("a b c x I J K s t eps")
left = Bool("left")


# Duplicate the cut point in cells outside each half. These cells contribute
# zero, so both partitions can keep the original indices.
_clip_points = define(
    "analysis.clip_partition_points",
    [xs, c, left],
    Lambda(i, If(If(left, xs[i] <= c, c <= xs[i]), xs[i], c)),
)

# A collapsed cell at the cut uses the actual value there as its height.
_clip_heights = define(
    "analysis.clip_partition_heights",
    [xs, h, c, x, left],
    Lambda(i, If(If(left, c < xs[i], xs[i + 1] < c), x, h[i])),
)


@Theorem(
    ForAll(
        [xs, n, a, c, b],
        is_partition(xs, n, a, b),
        a <= c,
        c <= b,
        And(
            is_partition(_clip_points(xs, c, True), n, a, c),
            is_partition(_clip_points(xs, c, False), n, c, b),
        ),
    )
)
def _is_partition_clip(l):
    xs, n, a, c, b = l.fixes()
    l.unfold(is_partition)
    original, _, _ = l.intros()
    _, _, _, steps = l.andE(original)
    l.split()
    for side in (True, False):
        with l:
            l.split()
            l.auto()
            l.auto(by=[_clip_points.defn(xs, c, side)])
            l.auto(by=[_clip_points.defn(xs, c, side)])
            cell = l.fix()
            l.intros()
            l.specialize(steps, cell)
            l.auto(by=[_clip_points.defn(xs, c, side)])


def _clip_heights_statement(heights):
    return ForAll(
        [f, xs, n, h, c, left],
        heights(f, xs, n, h),
        heights(f, _clip_points(xs, c, left), n, _clip_heights(xs, h, c, f[c], left)),
    )


def _prove_clip_heights(l, heights):
    f, xs, n, h, c, side = l.fixes()
    l.unfold(heights)
    bounds = l.intro()
    cell, x = l.fixes()
    l.intros()
    l.specialize(bounds, cell, x)
    l.auto(
        by=[_clip_points.defn(xs, c, side), _clip_heights.defn(xs, h, c, f[c], side)]
    )


@Theorem(_clip_heights_statement(lower_heights))
def _lower_heights_clip(l):
    _prove_clip_heights(l, lower_heights)


@Theorem(_clip_heights_statement(upper_heights))
def _upper_heights_clip(l):
    _prove_clip_heights(l, upper_heights)


def _split_sum(xs, h, c, x, n, side):
    return weighted_sum(_clip_points(xs, c, side), _clip_heights(xs, h, c, x, side), n)


@Theorem(
    ForAll(
        [xs, h, c, x, i],
        xs[i] <= xs[i + 1],
        (
            _clip_heights(xs, h, c, x, True)[i]
            * (_clip_points(xs, c, True)[i + 1] - _clip_points(xs, c, True)[i])
            + _clip_heights(xs, h, c, x, False)[i]
            * (_clip_points(xs, c, False)[i + 1] - _clip_points(xs, c, False)[i])
        )
        == h[i] * (xs[i + 1] - xs[i]),
    )
)
def _weighted_cell_split(l):
    xs, h, c, x, i = l.fixes()
    l.intro()
    # A cell on either side keeps its height. A cell containing the cut
    # contributes its original height times the sum of the two widths.
    l.auto(
        by=[
            _clip_points.defn(xs, c, True),
            _clip_points.defn(xs, c, False),
            _clip_heights.defn(xs, h, c, x, True),
            _clip_heights.defn(xs, h, c, x, False),
        ]
    )


@Theorem(
    ForAll(
        [xs, h, n, c, x],
        n >= 0,
        ForAll(i, i >= 0, i < n, xs[i] <= xs[i + 1]),
        _split_sum(xs, h, c, x, n, True) + _split_sum(xs, h, c, x, n, False)
        == weighted_sum(xs, h, n),
    )
)
def weighted_sum_split(l):
    """Splitting a partition at a cut preserves the sum of its rectangles."""
    xs, h, n, c, x = l.fixes()
    l.intro()
    low, high = _clip_points(xs, c, True), _clip_points(xs, c, False)
    low_h, high_h = _clip_heights(xs, h, c, x, True), _clip_heights(xs, h, c, x, False)
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(
        by=[
            weighted_sum_zero(low, low_h),
            weighted_sum_zero(high, high_h),
            weighted_sum_zero(xs, h),
        ]
    )
    cell = l.fix()
    _, _, ordered = l.intros()
    l.have(ForAll(i, i >= 0, i < cell, xs[i] <= xs[i + 1]), by=[])
    l.specialize(ordered, cell)
    l.auto(
        by=[
            _weighted_cell_split(xs, h, c, x, cell),
            weighted_sum_succ(low, low_h, cell),
            weighted_sum_succ(high, high_h, cell),
            weighted_sum_succ(xs, h, cell),
        ]
    )


def _clipped_pair(f, xs, n, u, v, lo, hi, c, side):
    return _rectangle_pair(
        f,
        _clip_points(xs, c, side),
        n,
        u,
        v,
        _clip_heights(xs, lo, c, f[c], side),
        _clip_heights(xs, hi, c, f[c], side),
        _split_sum(xs, lo, c, f[c], n, side),
        _split_sum(xs, hi, c, f[c], n, side),
    )


def _split_certificates(f, xs, n, a, c, b, lo, hi):
    return And(
        _clipped_pair(f, xs, n, a, c, lo, hi, c, True),
        _clipped_pair(f, xs, n, c, b, lo, hi, c, False),
        _split_sum(xs, lo, c, f[c], n, True) + _split_sum(xs, lo, c, f[c], n, False)
        == weighted_sum(xs, lo, n),
        _split_sum(xs, hi, c, f[c], n, True) + _split_sum(xs, hi, c, f[c], n, False)
        == weighted_sum(xs, hi, n),
    )


@Theorem(
    ForAll(
        [f, xs, n, a, c, b, lo, hi],
        a <= c,
        c <= b,
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        _split_certificates(f, xs, n, a, c, b, lo, hi),
    )
)
def _rectangle_pair_split(l):
    f, xs, n, a, c, b, lo, hi = l.fixes()
    l.intros()
    l.have(
        And(n >= 0, ForAll(i, i >= 0, i < n, xs[i] <= xs[i + 1])),
        by=[is_partition.defn(xs, n, a, b)],
    )
    l.have(
        And(
            is_partition(_clip_points(xs, c, True), n, a, c),
            is_partition(_clip_points(xs, c, False), n, c, b),
        ),
        by=[_is_partition_clip(xs, n, a, c, b)],
    )
    l.split()
    for side in (True, False):
        with l:
            l.unfold(_rectangle_pair)
            l.auto(
                by=[
                    _lower_heights_clip(f, xs, n, lo, c, side),
                    _upper_heights_clip(f, xs, n, hi, c, side),
                ]
            )
    with l:
        l.auto(by=[weighted_sum_split(xs, lo, n, c, f[c])])
    with l:
        l.auto(by=[weighted_sum_split(xs, hi, n, c, f[c])])


@Theorem(
    ForAll(
        [f, a, c, b, eps],
        a <= c,
        c <= b,
        _partition_gap(f, a, b, eps),
        And(_partition_gap(f, a, c, eps), _partition_gap(f, c, b, eps)),
    )
)
def partition_gap_split(l):
    """The two gaps sum to the original gap, and each is nonnegative."""
    f, a, c, b, eps = l.fixes()
    _, _, gap = l.intros()
    (xs, n, lo, hi), _ = l.obtain(gap)
    split = l.have(
        _split_certificates(f, xs, n, a, c, b, lo, hi),
        by=[_rectangle_pair_split(f, xs, n, a, c, b, lo, hi)],
    )
    l.andE(split)
    for side, u, v in ((True, a, c), (False, c, b)):
        l.unfold(_rectangle_pair, at=_clipped_pair(f, xs, n, u, v, lo, hi, c, side))
        points = _clip_points(xs, c, side)
        low = _clip_heights(xs, lo, c, f[c], side)
        high = _clip_heights(xs, hi, c, f[c], side)
        l.have(
            weighted_sum(points, low, n) <= weighted_sum(points, high, n),
            by=[_weighted_sum_le_on_partition(f, points, n, u, v, low, high)],
        )
    l.split()
    for side in (True, False):
        with l:
            l.exists(
                _clip_points(xs, c, side),
                n,
                _clip_heights(xs, lo, c, f[c], side),
                _clip_heights(xs, hi, c, f[c], side),
            )
            l.auto()


@Theorem(
    ForAll(
        [f, a, c, b],
        a <= c,
        c <= b,
        Exists(I, has_darboux_integral(f, a, b, I)),
        And(
            Exists(I, has_darboux_integral(f, a, c, I)),
            Exists(I, has_darboux_integral(f, c, b, I)),
        ),
    )
)
def exists_darboux_integral_split(l):
    """Darboux integrability restricts to both sides of a cut."""
    f, a, c, b = l.fixes()
    l.intros()
    l.rw(darboux_partition_integrability_criterion(f, a, c))
    l.rw(darboux_partition_integrability_criterion(f, c, b))
    l.split()
    for _ in range(2):
        with l:
            epsilon = l.fix()
            l.intro()
            l.have(
                _partition_gap(f, a, b, epsilon),
                by=[partition_gap_of_integrable(f, a, b, epsilon)],
            )
            l.auto(by=[partition_gap_split(f, a, c, b, epsilon)])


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
        l.beta()
        l.exists(xs, n, lo)
        l.auto()
    l.have(upper[t])
    with l:
        l.unfold(upper_sum_values)
        l.beta()
        l.exists(xs, n, hi)
        l.auto()
    l.unfold(has_darboux_integral, at=integrable)
    l.have(rset.is_ub(lower, I), by=[rset.is_ub_of_is_lub(lower, I)])
    l.have(rset.is_lb(upper, I), by=[rset.is_glb.defn(upper, I)])
    l.auto(by=[rset.is_ub.defn(lower, I), rset.is_lb.defn(upper, I)])


@Theorem(
    ForAll(
        [f, a, c, b, I, J, K],
        a <= c,
        c <= b,
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(f, a, c, J),
        has_darboux_integral(f, c, b, K),
        I == J + K,
    )
)
def darboux_integral_eq_add(l):
    """Abbott 7.4.1. Both candidate values lie between the same Darboux sums."""
    f, a, c, b, I, J, K = l.fixes()
    l.intros()
    l.contra()
    epsilon = real.abs(I - (J + K))
    l.have(epsilon > 0, by=[real.abs.defn(I - (J + K))])
    l.have(Exists(s, has_darboux_integral(f, a, b, s)))
    with l:
        l.exists(I)
        l.assumption()
    gap = l.have(
        _partition_gap(f, a, b, epsilon),
        by=[partition_gap_of_integrable(f, a, b, epsilon)],
    )
    (xs, n, lo, hi), _ = l.obtain(gap)
    low, high = weighted_sum(xs, lo, n), weighted_sum(xs, hi, n)
    l.have(
        _rectangle_pair(f, xs, n, a, b, lo, hi, low, high),
        by=[_rectangle_pair.defn(f, xs, n, a, b, lo, hi, low, high)],
    )
    l.have(
        And(low <= I, I <= high),
        by=[_integral_between_rectangle_sums(f, xs, n, a, b, lo, hi, low, high, I)],
    )
    split = l.have(
        _split_certificates(f, xs, n, a, c, b, lo, hi),
        by=[_rectangle_pair_split(f, xs, n, a, c, b, lo, hi)],
    )
    l.andE(split)
    for side, u, v, value in ((True, a, c, J), (False, c, b, K)):
        points = _clip_points(xs, c, side)
        lower, upper = (
            _clip_heights(xs, lo, c, f[c], side),
            _clip_heights(xs, hi, c, f[c], side),
        )
        lo_sum, hi_sum = weighted_sum(points, lower, n), weighted_sum(points, upper, n)
        l.have(
            And(lo_sum <= value, value <= hi_sum),
            by=[
                _integral_between_rectangle_sums(
                    f, points, n, u, v, lower, upper, lo_sum, hi_sum, value
                )
            ],
        )
    l.auto(by=[real.abs.defn(I - (J + K))])


@Theorem(
    ForAll(
        [f, a, c, b, I],
        a <= c,
        c <= b,
        has_darboux_integral(f, a, b, I),
        Exists(
            [J, K],
            has_darboux_integral(f, a, c, J),
            has_darboux_integral(f, c, b, K),
            I == J + K,
        ),
    )
)
def has_darboux_integral_split(l):
    """Restrict the integral to the two subintervals and recover the total."""
    f, a, c, b, I = l.fixes()
    l.intros()
    l.have(Exists(s, has_darboux_integral(f, a, b, s)))
    with l:
        l.exists(I)
        l.assumption()
    parts = l.have(
        And(
            Exists(J, has_darboux_integral(f, a, c, J)),
            Exists(K, has_darboux_integral(f, c, b, K)),
        ),
        by=[exists_darboux_integral_split(f, a, c, b)],
    )
    left, right = l.andE(parts)
    left_value, _ = l.obtain(left)
    right_value, _ = l.obtain(right)
    l.exists(left_value, right_value)
    l.auto(by=[darboux_integral_eq_add(f, a, c, b, I, left_value, right_value)])


@Theorem(
    ForAll(
        [f, a, c, b, J, K],
        a <= c,
        c <= b,
        has_darboux_integral(f, a, c, J),
        has_darboux_integral(f, c, b, K),
        has_darboux_integral(f, a, b, J + K),
    )
)
def has_darboux_integral_join(l):
    """Join adjacent intervals and add their Darboux integral values."""
    f, a, c, b, J, K = l.fixes()
    l.intros()
    l.have(Exists(I, has_darboux_integral(f, a, c, I)))
    with l:
        l.exists(J)
        l.assumption()
    l.have(Exists(I, has_darboux_integral(f, c, b, I)))
    with l:
        l.exists(K)
        l.assumption()
    total = l.have(
        Exists(I, has_darboux_integral(f, a, b, I)),
        by=[exists_darboux_integral_join(f, a, c, b)],
    )
    I_value, _ = l.obtain(total)
    l.auto(by=[darboux_integral_eq_add(f, a, c, b, I_value, J, K)])
