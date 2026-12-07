"""Linearity and order properties of the Darboux integral."""

from kdrag import Theorem
from kdrag.smt import (
    And,
    Consts,
    Exists,
    ForAll,
    If,
    Ints,
    IntVal,
    Lambda,
    Reals,
    RealVal,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rset

from .darboux_integral import (
    _integral_between_rectangle_sums,
    _partition_gap,
    _rectangle_pair,
    exists_darboux_integral_of_small_partition_gaps,
    has_darboux_integral,
    is_partition,
    lower_heights,
    lower_sum_values,
    partition_gap_of_integrable,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .integral import le_of_monotone_steps
from .darboux_refinement import (
    _common_refinement,
    exists_common_partition_refinement,
    lower_heights_refinement,
    partition_refinement,
    refined_heights,
    upper_heights_refinement,
    weighted_sum_refinement,
    cells,
)

f, g = Consts("f g", real.RFun)
xs, ys, zs, lo, hi, lg, hg = Consts("xs ys zs lo hi lg hg", real.RSeq)
i, n, m, k = Ints("i n m k")
a, b, x, r, u, v, I, J, eps = Reals("a b x r u v I J eps")
y, L = Reals("y L")


def _small_rectangle_pair(f, xs, n, a, b, lo, hi, I, eps):
    low, high = weighted_sum(xs, lo, n), weighted_sum(xs, hi, n)
    return And(
        _rectangle_pair(f, xs, n, a, b, lo, hi, low, high),
        low <= I,
        I <= high,
        high - low < eps,
    )


def _small_rectangle_pairs(f, a, b, I, eps):
    return Exists(
        [xs, n, lo, hi], _small_rectangle_pair(f, xs, n, a, b, lo, hi, I, eps)
    )


@Theorem(
    ForAll(
        [f, a, b, I, eps],
        has_darboux_integral(f, a, b, I),
        eps > 0,
        _small_rectangle_pairs(f, a, b, I, eps),
    )
)
def _exists_small_rectangle_pair(l):
    f, a, b, I, epsilon = l.fixes()
    l.intros()
    l.have(Exists(J, has_darboux_integral(f, a, b, J)))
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
    l.exists(xs, n, lo, hi)
    l.auto(by=[_integral_between_rectangle_sums(f, xs, n, a, b, lo, hi, low, high, I)])


@Theorem(
    ForAll(
        [f, a, b, I],
        ForAll(eps, eps > 0, _small_rectangle_pairs(f, a, b, I, eps)),
        has_darboux_integral(f, a, b, I),
    )
)
def _has_integral_of_small_rectangle_pairs(l):
    f, a, b, I = l.fixes()
    pairs = l.intro()
    l.have(ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)))
    with l:
        epsilon = l.fix()
        positive = l.intro()
        (xs, n, lo, hi), _ = l.obtain(l.specialize(pairs, epsilon, positive))
        low, high = weighted_sum(xs, lo, n), weighted_sum(xs, hi, n)
        l.exists(xs, n, lo, hi)
        l.auto(by=[_rectangle_pair.defn(f, xs, n, a, b, lo, hi, low, high)])
    integral = l.have(
        Exists(J, has_darboux_integral(f, a, b, J)),
        by=[exists_darboux_integral_of_small_partition_gaps(f, a, b)],
    )
    value, _ = l.obtain(integral)
    l.have(value == I)
    with l:
        l.contra()
        distance = real.abs(value - I)
        positive = l.have(distance > 0, by=[real.abs.defn(value - I)])
        (xs, n, lo, hi), _ = l.obtain(l.specialize(pairs, distance, positive))
        l.auto(
            by=[
                _integral_between_rectangle_sums(
                    f,
                    xs,
                    n,
                    a,
                    b,
                    lo,
                    hi,
                    weighted_sum(xs, lo, n),
                    weighted_sum(xs, hi, n),
                    value,
                ),
                real.abs.defn(value - I),
            ]
        )
    l.auto()


@Theorem(
    ForAll(
        [xs, lo, hi, n],
        n >= 0,
        weighted_sum(xs, Lambda(i, lo[i] + hi[i]), n)
        == weighted_sum(xs, lo, n) + weighted_sum(xs, hi, n),
    )
)
def weighted_sum_add(l):
    xs, lo, hi, n = l.fixes()
    l.intro()
    heights = Lambda(i, lo[i] + hi[i])
    l.induct(n, using=int_.induct_nat)
    l.auto(
        by=[
            weighted_sum_zero(xs, heights),
            weighted_sum_zero(xs, lo),
            weighted_sum_zero(xs, hi),
        ]
    )
    cell = l.fix()
    l.intros()
    l.auto(
        by=[
            weighted_sum_succ(xs, heights, cell),
            weighted_sum_succ(xs, lo, cell),
            weighted_sum_succ(xs, hi, cell),
        ]
    )


@Theorem(
    ForAll(
        [xs, lo, n, r],
        n >= 0,
        weighted_sum(xs, Lambda(i, r * lo[i]), n) == r * weighted_sum(xs, lo, n),
    )
)
def weighted_sum_smul(l):
    xs, lo, n, r = l.fixes()
    l.intro()
    heights = Lambda(i, r * lo[i])
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[weighted_sum_zero(xs, heights), weighted_sum_zero(xs, lo)])
    cell = l.fix()
    l.intros()
    l.auto(by=[weighted_sum_succ(xs, heights, cell), weighted_sum_succ(xs, lo, cell)])


def _heights_add_statement(bounds):
    return ForAll(
        [f, g, xs, n, lo, hi],
        bounds(f, xs, n, lo),
        bounds(g, xs, n, hi),
        bounds(Lambda(x, f[x] + g[x]), xs, n, Lambda(i, lo[i] + hi[i])),
    )


def _prove_heights_add(l, bounds):
    f, g, xs, n, lo, hi = l.fixes()
    l.unfold(bounds)
    left, right = l.intros()
    cell, value = l.fixes()
    l.intros()
    l.specialize(left, cell, value)
    l.specialize(right, cell, value)
    l.auto()


@Theorem(_heights_add_statement(lower_heights))
def _lower_heights_add(l):
    _prove_heights_add(l, lower_heights)


@Theorem(_heights_add_statement(upper_heights))
def _upper_heights_add(l):
    _prove_heights_add(l, upper_heights)


@Theorem(
    ForAll(
        [f, xs, zs, cells, n, k, a, b, lo, hi, I, eps],
        _small_rectangle_pair(f, xs, n, a, b, lo, hi, I, eps),
        is_partition(zs, k, a, b),
        partition_refinement(xs, zs, cells, n, k),
        _small_rectangle_pair(
            f,
            zs,
            k,
            a,
            b,
            refined_heights(lo, cells),
            refined_heights(hi, cells),
            I,
            eps,
        ),
    )
)
def _small_rectangle_pair_refine(l):
    f, xs, zs, cells, n, k, a, b, lo, hi, I, epsilon = l.fixes()
    l.unfold(_rectangle_pair)
    l.intros()
    l.split()
    with l:
        l.split()
        l.auto()
        l.auto(by=[lower_heights_refinement(f, xs, zs, cells, lo, n, k)])
        l.auto(by=[upper_heights_refinement(f, xs, zs, cells, hi, n, k)])
        l.auto()
        l.auto()
    low_eq = weighted_sum_refinement(xs, zs, cells, lo, n, k)
    high_eq = weighted_sum_refinement(xs, zs, cells, hi, n, k)
    with l:
        l.auto(by=[low_eq])
    with l:
        l.auto(by=[high_eq])
    with l:
        l.auto(by=[low_eq, high_eq])


@Theorem(
    ForAll(
        [f, g, xs, n, a, b, lo, hi, lg, hg, I, J, eps],
        _small_rectangle_pair(f, xs, n, a, b, lo, hi, I, eps / 2),
        _small_rectangle_pair(g, xs, n, a, b, lg, hg, J, eps / 2),
        _small_rectangle_pair(
            Lambda(x, f[x] + g[x]),
            xs,
            n,
            a,
            b,
            Lambda(i, lo[i] + lg[i]),
            Lambda(i, hi[i] + hg[i]),
            I + J,
            eps,
        ),
    )
)
def _small_rectangle_pair_add(l):
    f, g, xs, n, a, b, lo, hi, lg, hg, I, J, epsilon = l.fixes()
    l.unfold(_rectangle_pair)
    l.intros()
    l.have(n >= 0, by=[is_partition.defn(xs, n, a, b)])
    l.split()
    with l:
        l.split()
        l.auto()
        l.auto(by=[_lower_heights_add(f, g, xs, n, lo, lg)])
        l.auto(by=[_upper_heights_add(f, g, xs, n, hi, hg)])
        l.auto()
        l.auto()
    with l:
        l.auto(by=[weighted_sum_add(xs, lo, lg, n)])
    with l:
        l.auto(by=[weighted_sum_add(xs, hi, hg, n)])
    with l:
        l.auto(by=[weighted_sum_add(xs, lo, lg, n), weighted_sum_add(xs, hi, hg, n)])


@Theorem(
    ForAll(
        [f, g, a, b, I, J],
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(g, a, b, J),
        has_darboux_integral(Lambda(x, f[x] + g[x]), a, b, I + J),
    )
)
def has_darboux_integral_add(l):
    """Abbott 7.4.2(i). Add the lower and upper heights on a common refinement."""
    f, g, a, b, I, J = l.fixes()
    l.intros()
    total = Lambda(x, f[x] + g[x])
    l.apply(_has_integral_of_small_rectangle_pairs(total, a, b, I + J))
    epsilon = l.fix()
    l.intro()
    half = epsilon / 2
    left = l.have(
        _small_rectangle_pairs(f, a, b, I, half),
        by=[_exists_small_rectangle_pair(f, a, b, I, half)],
    )
    right = l.have(
        _small_rectangle_pairs(g, a, b, J, half),
        by=[_exists_small_rectangle_pair(g, a, b, J, half)],
    )
    (xs, n, lo, hi), _ = l.obtain(left)
    (ys, m, lg, hg), _ = l.obtain(right)
    l.have(
        is_partition(xs, n, a, b),
        by=[
            _rectangle_pair.defn(
                f, xs, n, a, b, lo, hi, weighted_sum(xs, lo, n), weighted_sum(xs, hi, n)
            )
        ],
    )
    l.have(
        is_partition(ys, m, a, b),
        by=[
            _rectangle_pair.defn(
                g, ys, m, a, b, lg, hg, weighted_sum(ys, lg, m), weighted_sum(ys, hg, m)
            )
        ],
    )
    common = l.have(
        _common_refinement(xs, ys, n, m, a, b),
        by=[exists_common_partition_refinement(xs, ys, n, m, a, b)],
    )
    (points, length, left_cells, right_cells), _ = l.obtain(common)
    low_f, high_f = refined_heights(lo, left_cells), refined_heights(hi, left_cells)
    low_g, high_g = refined_heights(lg, right_cells), refined_heights(hg, right_cells)
    l.have(
        _small_rectangle_pair(f, points, length, a, b, low_f, high_f, I, half),
        by=[
            _small_rectangle_pair_refine(
                f, xs, points, left_cells, n, length, a, b, lo, hi, I, half
            )
        ],
    )
    l.have(
        _small_rectangle_pair(g, points, length, a, b, low_g, high_g, J, half),
        by=[
            _small_rectangle_pair_refine(
                g, ys, points, right_cells, m, length, a, b, lg, hg, J, half
            )
        ],
    )
    l.exists(
        points, length, Lambda(i, low_f[i] + low_g[i]), Lambda(i, high_f[i] + high_g[i])
    )
    l.auto(
        by=[
            _small_rectangle_pair_add(
                f, g, points, length, a, b, low_f, high_f, low_g, high_g, I, J, epsilon
            )
        ]
    )


def _smul_heights(r, lo, hi):
    source = If(r >= 0, lo, hi)
    return Lambda(i, r * source[i])


@Theorem(
    ForAll(
        [f, xs, n, r, lo, hi],
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        And(
            lower_heights(Lambda(x, r * f[x]), xs, n, _smul_heights(r, lo, hi)),
            upper_heights(Lambda(x, r * f[x]), xs, n, _smul_heights(r, hi, lo)),
        ),
    )
)
def _heights_smul(l):
    f, xs, n, r, lo, hi = l.fixes()
    l.unfold(lower_heights, upper_heights)
    lower, upper = l.intros()
    l.split()
    for _ in range(2):
        with l:
            cell, point = l.fixes()
            l.intros()
            l.specialize(lower, cell, point)
            l.specialize(upper, cell, point)
            l.auto()


@Theorem(
    ForAll(
        [xs, n, r, lo, hi],
        n >= 0,
        weighted_sum(xs, _smul_heights(r, lo, hi), n)
        == r * If(r >= 0, weighted_sum(xs, lo, n), weighted_sum(xs, hi, n)),
    )
)
def _weighted_sum_smul_signed(l):
    xs, n, r, lo, hi = l.fixes()
    l.intro()
    l.auto(by=[weighted_sum_smul(xs, If(r >= 0, lo, hi), n, r)])


@Theorem(
    ForAll(
        [f, xs, n, a, b, lo, hi, I, r, eps],
        _small_rectangle_pair(f, xs, n, a, b, lo, hi, I, eps),
        eps > 0,
        _small_rectangle_pair(
            Lambda(x, r * f[x]),
            xs,
            n,
            a,
            b,
            _smul_heights(r, lo, hi),
            _smul_heights(r, hi, lo),
            r * I,
            (real.abs(r) + 1) * eps,
        ),
    )
)
def _small_rectangle_pair_smul(l):
    f, xs, n, a, b, lo, hi, I, r, epsilon = l.fixes()
    l.unfold(_rectangle_pair)
    l.intros()
    l.have(n >= 0, by=[is_partition.defn(xs, n, a, b)])
    low_eq = _weighted_sum_smul_signed(xs, n, r, lo, hi)
    high_eq = _weighted_sum_smul_signed(xs, n, r, hi, lo)
    l.split()
    with l:
        l.auto(by=[_heights_smul(f, xs, n, r, lo, hi)])
    with l:
        l.auto(by=[low_eq])
    with l:
        l.auto(by=[high_eq])
    with l:
        l.auto(by=[low_eq, high_eq, real.abs.defn(r)])


@Theorem(
    ForAll(
        [f, a, b, I, r],
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(Lambda(x, r * f[x]), a, b, r * I),
    )
)
def has_darboux_integral_smul(l):
    """Abbott 7.4.2(ii). Negative scaling exchanges lower and upper estimates."""
    f, a, b, I, r = l.fixes()
    l.intro()
    scaled = Lambda(x, r * f[x])
    l.apply(_has_integral_of_small_rectangle_pairs(scaled, a, b, r * I))
    epsilon = l.fix()
    l.intro()
    smaller = l.have(Exists(v, v > 0, (real.abs(r) + 1) * v == epsilon))
    with l:
        l.exists(epsilon / (real.abs(r) + 1))
        l.auto(by=[real.abs.defn(r)])
    tolerance, _ = l.obtain(smaller)
    pair = l.have(
        _small_rectangle_pairs(f, a, b, I, tolerance),
        by=[_exists_small_rectangle_pair(f, a, b, I, tolerance)],
    )
    (xs, n, lo, hi), _ = l.obtain(pair)
    l.exists(xs, n, _smul_heights(r, lo, hi), _smul_heights(r, hi, lo))
    l.auto(by=[_small_rectangle_pair_smul(f, xs, n, a, b, lo, hi, I, r, tolerance)])


@Theorem(
    ForAll(
        [f, g, xs, n, lo, a, b],
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        ForAll(x, a <= x, x <= b, f[x] <= g[x]),
        lower_heights(g, xs, n, lo),
    )
)
def _lower_heights_of_le(l):
    f, g, xs, n, lo, a, b = l.fixes()
    l.unfold(is_partition, lower_heights)
    _, lower, comparison = l.intros()
    l.have(
        ForAll(i, i >= 0, i <= n, And(a <= xs[i], xs[i] <= b)),
        by=[le_of_monotone_steps(xs, n)],
    )
    cell, point = l.fixes()
    l.intros()
    l.specialize(lower, cell, point)
    l.specialize(comparison, point)
    l.auto()


@Theorem(
    ForAll(
        [f, g, a, b, I, J],
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(g, a, b, J),
        ForAll(x, a <= x, x <= b, f[x] <= g[x]),
        I <= J,
    )
)
def darboux_integral_mono(l):
    """Abbott 7.4.2(iv). Every lower estimate for f is one for g."""
    f, g, a, b, I, J = l.fixes()
    l.unfold(has_darboux_integral)
    l.intros()
    low_f, low_g = lower_sum_values(f, a, b), lower_sum_values(g, a, b)
    l.have(rset.is_ub(low_g, J), by=[rset.is_ub_of_is_lub(low_g, J)])
    l.have(rset.is_ub(low_f, J))
    with l:
        l.unfold(rset.is_ub)
        value = l.fix()
        below = l.intro()
        l.have(low_g[value])
        with l:
            l.unfold(lower_sum_values, at=below)
            l.unfold(lower_sum_values)
            certificate = l.have(
                Exists(
                    [xs, n, lo],
                    is_partition(xs, n, a, b),
                    lower_heights(f, xs, n, lo),
                    value == weighted_sum(xs, lo, n),
                ),
                by=[],
            )
            (points, length, heights), _ = l.obtain(certificate)
            l.exists(points, length, heights)
            l.auto(by=[_lower_heights_of_le(f, g, points, length, heights, a, b)])
        l.auto(by=[rset.is_ub.defn(low_g, J)])
    l.auto(by=[rset.le_of_is_lub_of_is_ub(low_f, I, J)])


@Theorem(
    ForAll(
        [a, b, r],
        a <= b,
        has_darboux_integral(Lambda(x, r), a, b, r * (b - a)),
    )
)
def has_darboux_integral_const(l):
    """A constant integrates to its height times the interval length."""
    a, b, r = l.fixes()
    l.intro()
    constant = Lambda(x, r)
    l.apply(_has_integral_of_small_rectangle_pairs(constant, a, b, r * (b - a)))
    l.fix()
    l.intro()
    points = Lambda(i, If(i <= 0, a, b))
    heights = Lambda(i, r)
    l.exists(points, IntVal(1), heights, heights)
    l.unfold(_rectangle_pair)
    l.unfold(is_partition, lower_heights, upper_heights)
    l.auto(
        by=[weighted_sum_succ(points, heights, 0), weighted_sum_zero(points, heights)]
    )


@Theorem(
    ForAll(
        [f, a, b, I, u, v],
        a <= b,
        has_darboux_integral(f, a, b, I),
        ForAll(x, a <= x, x <= b, And(u <= f[x], f[x] <= v)),
        And(u * (b - a) <= I, I <= v * (b - a)),
    )
)
def darboux_integral_bounds(l):
    """Abbott 7.4.2(iii). Constant bounds integrate to bounds on the value."""
    f, a, b, I, u, v = l.fixes()
    l.intros()
    l.split()
    with l:
        l.have(ForAll(x, a <= x, x <= b, u <= f[x]), by=[])
        l.auto(
            by=[
                has_darboux_integral_const(a, b, u),
                darboux_integral_mono(Lambda(x, u), f, a, b, u * (b - a), I),
            ]
        )
    with l:
        l.have(ForAll(x, a <= x, x <= b, f[x] <= v), by=[])
        l.auto(
            by=[
                has_darboux_integral_const(a, b, v),
                darboux_integral_mono(f, Lambda(x, v), a, b, I, v * (b - a)),
            ]
        )


@Theorem(
    ForAll(
        [f, u, v, I, L, eps],
        u <= v,
        has_darboux_integral(f, u, v, I),
        ForAll(y, u <= y, y <= v, real.abs(f[y] - L) <= eps),
        real.abs(I - L * (v - u)) <= eps * (v - u),
    )
)
def abs_darboux_integral_sub_const_le(l):
    """Integrating a uniform error from a constant multiplies it by the width."""
    f, u, v, I, L, epsilon = l.fixes()
    _, _, close = l.intros()
    l.have(ForAll(y, u <= y, y <= v, And(L - epsilon <= f[y], f[y] <= L + epsilon)))
    with l:
        point = l.fix()
        l.intros()
        l.specialize(close, point)
        l.auto(by=[real.abs.defn(f[point] - L)])
    l.auto(
        by=[
            darboux_integral_bounds(f, u, v, I, L - epsilon, L + epsilon),
            real.abs.defn(I - L * (v - u)),
        ]
    )


def _abs_lower(u, v):
    return If(u >= 0, u, If(v <= 0, -v, 0))


def _abs_upper(u, v):
    return If(-u >= v, -u, v)


@Theorem(
    ForAll(
        [u, v, x],
        u <= x,
        x <= v,
        And(
            _abs_lower(u, v) <= real.abs(x),
            real.abs(x) <= _abs_upper(u, v),
            _abs_upper(u, v) - _abs_lower(u, v) <= v - u,
        ),
    )
)
def _abs_range(l):
    u, v, x = l.fixes()
    l.intros()
    l.auto(by=[real.abs.defn(x)])


@Theorem(
    ForAll(
        [xs, n, lo, hi, lg, hg],
        n >= 0,
        ForAll(
            i, i >= 0, i < n, And(xs[i] <= xs[i + 1], hg[i] - lg[i] <= hi[i] - lo[i])
        ),
        weighted_sum(xs, hg, n) - weighted_sum(xs, lg, n)
        <= weighted_sum(xs, hi, n) - weighted_sum(xs, lo, n),
    )
)
def _weighted_gap_le(l):
    xs, n, lo, hi, lg, hg = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(xs, h) for h in (lo, hi, lg, hg)])
    cell = l.fix()
    _, _, bounded = l.intros()
    l.have(
        ForAll(
            i, i >= 0, i < cell, And(xs[i] <= xs[i + 1], hg[i] - lg[i] <= hi[i] - lo[i])
        ),
        by=[],
    )
    l.specialize(bounded, cell)
    l.auto(by=[weighted_sum_succ(xs, h, cell) for h in (lo, hi, lg, hg)])


@Theorem(
    ForAll(
        [f, xs, n, lo, hi],
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        ForAll(
            [i, x],
            i >= 0,
            i < n,
            xs[i] <= x,
            x <= xs[i + 1],
            And(
                _abs_lower(lo[i], hi[i]) <= real.abs(f[x]),
                real.abs(f[x]) <= _abs_upper(lo[i], hi[i]),
                _abs_upper(lo[i], hi[i]) - _abs_lower(lo[i], hi[i]) <= hi[i] - lo[i],
            ),
        ),
    )
)
def _abs_ranges_on_cells(l):
    f, xs, n, lo, hi = l.fixes()
    l.unfold(lower_heights, upper_heights)
    lower, upper = l.intros()
    cell, point = l.fixes()
    l.intros()
    l.specialize(lower, cell, point)
    l.specialize(upper, cell, point)
    l.auto(by=[_abs_range(lo[cell], hi[cell], f[point])])


@Theorem(
    ForAll(
        [f, xs, n, a, b, lo, hi],
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        And(
            lower_heights(
                Lambda(x, real.abs(f[x])), xs, n, Lambda(i, _abs_lower(lo[i], hi[i]))
            ),
            upper_heights(
                Lambda(x, real.abs(f[x])), xs, n, Lambda(i, _abs_upper(lo[i], hi[i]))
            ),
            weighted_sum(xs, Lambda(i, _abs_upper(lo[i], hi[i])), n)
            - weighted_sum(xs, Lambda(i, _abs_lower(lo[i], hi[i])), n)
            <= weighted_sum(xs, hi, n) - weighted_sum(xs, lo, n),
        ),
    )
)
def _abs_partition_bounds(l):
    f, xs, n, a, b, lo, hi = l.fixes()
    l.intros()
    l.have(
        And(n >= 0, ForAll(i, i >= 0, i < n, xs[i] <= xs[i + 1])),
        by=[is_partition.defn(xs, n, a, b)],
    )
    low = Lambda(i, _abs_lower(lo[i], hi[i]))
    high = Lambda(i, _abs_upper(lo[i], hi[i]))
    ranges = l.have(
        ForAll(
            [i, x],
            i >= 0,
            i < n,
            xs[i] <= x,
            x <= xs[i + 1],
            And(
                low[i] <= real.abs(f[x]),
                real.abs(f[x]) <= high[i],
                high[i] - low[i] <= hi[i] - lo[i],
            ),
        ),
        by=[_abs_ranges_on_cells(f, xs, n, lo, hi)],
    )
    l.have(
        ForAll(
            i, i >= 0, i < n, And(xs[i] <= xs[i + 1], high[i] - low[i] <= hi[i] - lo[i])
        )
    )
    with l:
        cell = l.fix()
        l.intros()
        l.specialize(ranges, cell, xs[cell])
        l.auto()
    l.split()
    for bounds in (lower_heights, upper_heights):
        with l:
            l.unfold(bounds)
            cell, point = l.fixes()
            l.intros()
            l.specialize(ranges, cell, point)
            l.auto()
    with l:
        l.auto(by=[_weighted_gap_le(xs, n, lo, hi, low, high)])


@Theorem(
    ForAll(
        [f, a, b, eps],
        _partition_gap(f, a, b, eps),
        _partition_gap(Lambda(x, real.abs(f[x])), a, b, eps),
    )
)
def _partition_gap_abs(l):
    f, a, b, epsilon = l.fixes()
    (xs, n, lo, hi), _ = l.obtain(l.intro())
    low = Lambda(i, _abs_lower(lo[i], hi[i]))
    high = Lambda(i, _abs_upper(lo[i], hi[i]))
    l.exists(xs, n, low, high)
    l.auto(by=[_abs_partition_bounds(f, xs, n, a, b, lo, hi)])


@Theorem(
    ForAll(
        [f, a, b, I],
        has_darboux_integral(f, a, b, I),
        Exists(
            J,
            has_darboux_integral(Lambda(x, real.abs(f[x])), a, b, J),
            real.abs(I) <= J,
        ),
    )
)
def has_darboux_integral_abs(l):
    """Abbott 7.4.2(v). Absolute value can only shrink a cell's oscillation."""
    f, a, b, I = l.fixes()
    l.intro()
    absolute = Lambda(x, real.abs(f[x]))
    l.have(Exists(J, has_darboux_integral(f, a, b, J)))
    with l:
        l.exists(I)
        l.assumption()
    l.have(ForAll(eps, eps > 0, _partition_gap(absolute, a, b, eps)))
    with l:
        epsilon = l.fix()
        l.intro()
        l.have(
            _partition_gap(f, a, b, epsilon),
            by=[partition_gap_of_integrable(f, a, b, epsilon)],
        )
        l.auto(by=[_partition_gap_abs(f, a, b, epsilon)])
    integral = l.have(
        Exists(J, has_darboux_integral(absolute, a, b, J)),
        by=[exists_darboux_integral_of_small_partition_gaps(absolute, a, b)],
    )
    value, _ = l.obtain(integral)
    l.have(ForAll(x, a <= x, x <= b, f[x] <= real.abs(f[x])))
    with l:
        point = l.fix()
        l.intros()
        l.auto(by=[real.abs.defn(f[point])])
    l.have(I <= value, by=[darboux_integral_mono(f, absolute, a, b, I, value)])
    negative = Lambda(x, RealVal(-1) * f[x])
    l.have(
        has_darboux_integral(negative, a, b, -I),
        by=[has_darboux_integral_smul(f, a, b, I, -1)],
    )
    l.have(ForAll(x, a <= x, x <= b, RealVal(-1) * f[x] <= real.abs(f[x])))
    with l:
        point = l.fix()
        l.intros()
        l.auto(by=[real.abs.defn(f[point])])
    l.have(-I <= value, by=[darboux_integral_mono(negative, absolute, a, b, -I, value)])
    l.exists(value)
    l.auto(by=[real.abs.defn(I)])


@Theorem(
    ForAll(
        [f, g, a, b, I, J, r, L],
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(g, a, b, J),
        has_darboux_integral(Lambda(x, r * f[x] + L * g[x]), a, b, r * I + L * J),
    )
)
def has_darboux_integral_linear_combination(l):
    """Integrate a fixed linear combination term by term."""
    f, g, a, b, I, J, r, s = l.fixes()
    left, right = l.intros()
    scaled_f = l.specialize(has_darboux_integral_smul, f, a, b, I, r, left)
    scaled_g = l.specialize(has_darboux_integral_smul, g, a, b, J, s, right)
    l.auto(
        by=[
            has_darboux_integral_add(
                scaled_f.arg(0), scaled_g.arg(0), a, b, r * I, s * J
            )
        ]
    )
