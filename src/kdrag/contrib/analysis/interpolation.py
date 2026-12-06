"""Polygonal interpolation on equally spaced grids."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    Const,
    Exists,
    ForAll,
    If,
    Ints,
    Lambda,
    RealVal,
    Reals,
    ToInt,
    ToReal,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .compact import is_compact, is_compact_icc, uniform_cont_on_of_is_compact
from .cont import cont_on, cont_within_at, uniform_cont_on
from ._approximation import (
    _abs_mix_sub_le,
    _exists_abs_bound_of_cont_on_compact,
    _exists_uniform_radius,
)

a = rseq.a
f, g = real.f, real.g
x, y, lo, hi, eps, M, slope, intercept = Reals("x y lo hi eps M slope intercept")
n, k = Ints("n k")


def _clip(x):
    return real.max(0, real.min(1, x))


@Theorem(ForAll([x, y], real.abs(_clip(x) - _clip(y)) <= real.abs(x - y)))
def _abs_clip_sub_le(l):
    x, y = l.fixes()
    l.auto(
        by=[
            real.min.defn(1, x),
            real.min.defn(1, y),
            real.max.defn(0, real.min(1, x)),
            real.max.defn(0, real.min(1, y)),
            real.abs.defn(_clip(x) - _clip(y)),
            real.abs.defn(x - y),
        ]
    )


_clipped_increments = define(
    "analysis.clipped_increments",
    [a, x],
    Lambda(k, (a[k + 1] - a[k]) * _clip(x - ToReal(k))),
)

interpolate = define(
    "analysis.interpolate",
    [a, n, x],
    a[0] + rseq.cumsum(_clipped_increments(a, x))[n],
)


@Theorem(ForAll([a, x], interpolate(a, 0, x) == a[0]))
def interpolate_zero(l):
    a, x = l.fixes()
    l.unfold(interpolate)
    l.auto(by=[rseq.cumsum.defn(_clipped_increments(a, x))])


@Theorem(
    ForAll(
        [a, n, x],
        interpolate(a, n + 1, x)
        == interpolate(a, n, x) + (a[n + 1] - a[n]) * _clip(x - ToReal(n)),
    )
)
def interpolate_succ(l):
    a, n, x = l.fixes()
    l.unfold(interpolate)
    l.auto(
        by=[
            rseq.cumsum_succ(_clipped_increments(a, x), n),
            _clipped_increments.defn(a, x),
        ]
    )


@Theorem(ForAll([a, x, n], n >= 0, x >= ToReal(n), interpolate(a, n, x) == a[n]))
def _interpolate_at_or_above_last_node(l):
    a, x, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[interpolate_zero(a, x)])
    j = l.fix()
    l.intros()
    z = x - ToReal(j)
    l.auto(
        by=[
            interpolate_succ(a, j, x),
            real.min.defn(1, z),
            real.max.defn(0, real.min(1, z)),
        ]
    )
    l.auto()


@Theorem(
    ForAll(
        [a, x, n],
        n >= 0,
        ForAll(
            k,
            k >= 0,
            k < n,
            ToReal(k) <= x,
            x <= ToReal(k + 1),
            interpolate(a, n, x) == a[k] + (x - ToReal(k)) * (a[k + 1] - a[k]),
        ),
    )
)
def interpolate_on_cell(l):
    a, x, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        l.fix()
        l.intros()
        l.auto()
    j = l.fix()
    _, previous = l.intros()
    k = l.fix()
    l.intros()
    z = x - ToReal(j)
    l.cases(k < j, k == j)
    with l.case(k < j):
        l.specialize(previous, k)
        l.auto(
            by=[
                interpolate_succ(a, j, x),
                real.min.defn(1, z),
                real.max.defn(0, real.min(1, z)),
            ]
        )
    with l.case(k == j):
        l.auto(
            by=[
                interpolate_succ(a, j, x),
                _interpolate_at_or_above_last_node(a, x, j),
                real.min.defn(1, z),
                real.max.defn(0, real.min(1, z)),
            ]
        )
    l.auto()


@Theorem(
    ForAll(
        [a, x, y, M, n],
        M >= 0,
        n >= 0,
        ForAll(k, k >= 0, k < n, real.abs(a[k + 1] - a[k]) <= M),
        real.abs(interpolate(a, n, x) - interpolate(a, n, y))
        <= ToReal(n) * M * real.abs(x - y),
    )
)
def abs_interpolate_sub_le(l):
    a, x, y, M, n = l.fixes()
    l.intro()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        l.intro()
        l.auto(by=[interpolate_zero(a, x), interpolate_zero(a, y), real.abs.defn(0)])
    with l:
        j = l.fix()
        _, prior, slopes = l.intros()
        prior_slopes = l.have(
            ForAll(k, k >= 0, k < j, real.abs(a[k + 1] - a[k]) <= M), by=[]
        )
        l.specialize(prior, prior_slopes)
        l.specialize(slopes, j)
        c = a[j + 1] - a[j]
        left, right = x - ToReal(j), y - ToReal(j)
        d = _clip(left) - _clip(right)
        previous = interpolate(a, j, x) - interpolate(a, j, y)
        l.have(
            interpolate(a, j + 1, x) - interpolate(a, j + 1, y) == previous + c * d,
            by=[interpolate_succ(a, j, x), interpolate_succ(a, j, y)],
        )
        l.have(real.abs(d) <= real.abs(x - y), by=[_abs_clip_sub_le(left, right)])
        l.have(
            real.abs(c * d) <= M * real.abs(x - y),
            by=[real.abs_mul(c, d), real.abs_pos(c), real.abs_pos(x - y)],
        )
        l.auto(by=[real.abs_add(previous, c * d)])
    l.auto()


def _node(lo, hi, n, k):
    return lo + (hi - lo) * ToReal(k) / ToReal(n)


def _coordinate(lo, hi, n, x):
    return ToReal(n) * ((x - lo) / (hi - lo))


grid_interpolant = define(
    "analysis.grid_interpolant",
    [a, lo, hi, n],
    Lambda(x, interpolate(a, n, _coordinate(lo, hi, n, x))),
)


@Theorem(
    ForAll(
        [a, lo, hi, n, M],
        lo < hi,
        n > 0,
        M >= 0,
        ForAll(k, k >= 0, k < n, real.abs(a[k + 1] - a[k]) <= M),
        cont_on(grid_interpolant(a, lo, hi, n), real.icc(lo, hi)),
    )
)
def _cont_on_grid_interpolant(l):
    a, lo, hi, n, M = l.fixes()
    _, _, mass_nonnegative, slopes = l.intros()
    l.unfold(cont_on)
    p = l.fix()
    l.intro()
    l.unfold(cont_within_at)
    eps = l.fix()
    l.intro()
    L = ToReal(n) * M * (ToReal(n) / (hi - lo))
    l.have(L >= 0, by=[])
    radius = eps / (L + 1)
    l.exists(radius)
    l.split()
    l.auto()
    q = l.fix()
    l.intros()
    s = ToReal(n) / (hi - lo)
    u, v = _coordinate(lo, hi, n, p), _coordinate(lo, hi, n, q)
    l.have(u - v == s * (p - q), by=[])
    l.have(
        real.abs(u - v) == s * real.abs(p - q),
        by=[
            real.abs_mul(s, p - q),
            real.abs.defn(s),
        ],
    )
    count_nonnegative = l.have(n >= 0, by=[])
    l.specialize(
        abs_interpolate_sub_le,
        a,
        u,
        v,
        M,
        n,
        mass_nonnegative,
        count_nonnegative,
        slopes,
    )
    l.unfold(grid_interpolant)
    l.auto()


knots = Const("knots", rseq.RSeq)
polygonal_on = define(
    "analysis.polygonal_on",
    [g, lo, hi],
    And(
        cont_on(g, real.icc(lo, hi)),
        Exists(
            [n, knots],
            n > 0,
            knots[0] == lo,
            knots[n] == hi,
            ForAll(
                k,
                k >= 0,
                k < n,
                And(
                    knots[k] < knots[k + 1],
                    Exists(
                        [slope, intercept],
                        ForAll(
                            x,
                            knots[k] <= x,
                            x <= knots[k + 1],
                            g[x] == slope * x + intercept,
                        ),
                    ),
                ),
            ),
        ),
    ),
)


@Theorem(
    ForAll(
        [a, lo, hi, n, M],
        lo < hi,
        n > 0,
        M >= 0,
        ForAll(k, k >= 0, k < n, real.abs(a[k + 1] - a[k]) <= M),
        polygonal_on(grid_interpolant(a, lo, hi, n), lo, hi),
    )
)
def grid_interpolant_polygonal(l):
    a, lo, hi, n, M = l.fixes()
    l.intros()
    l.unfold(polygonal_on)
    l.split()
    l.auto(by=[_cont_on_grid_interpolant(a, lo, hi, n, M)])
    l.exists(n, Lambda(k, _node(lo, hi, n, k)))
    l.split()
    l.auto()
    l.auto()
    l.auto()
    cell_index = l.fix()
    l.intros()
    l.split()
    l.auto()
    slope = (a[cell_index + 1] - a[cell_index]) * ToReal(n) / (hi - lo)
    intercept = a[cell_index] - slope * _node(lo, hi, n, cell_index)
    l.exists(slope, intercept)
    point = l.fix()
    l.intros()
    u = _coordinate(lo, hi, n, point)
    l.have(And(ToReal(cell_index) <= u, u <= ToReal(cell_index + 1)), by=[])
    cells = l.have(
        ForAll(
            k,
            k >= 0,
            k < n,
            ToReal(k) <= u,
            u <= ToReal(k + 1),
            interpolate(a, n, u) == a[k] + (u - ToReal(k)) * (a[k + 1] - a[k]),
        ),
        by=[interpolate_on_cell(a, u, n)],
    )
    l.specialize(cells, cell_index)
    l.unfold(grid_interpolant)
    l.auto()


@Theorem(
    ForAll(
        [lo, hi, n, x],
        lo < hi,
        n > 0,
        lo <= x,
        x <= hi,
        Exists(
            k, k >= 0, k < n, _node(lo, hi, n, k) <= x, x <= _node(lo, hi, n, k + 1)
        ),
    )
)
def _exists_grid_cell(l):
    lo, hi, n, x = l.fixes()
    l.intros()
    u = _coordinate(lo, hi, n, x)
    k = If(x == hi, n - 1, ToInt(u))
    l.have(And(u >= 0, u <= ToReal(n)), by=[])
    l.have(And(k >= 0, k < n), by=[])
    l.have(And(ToReal(k) <= u, u <= ToReal(k + 1)), by=[])
    l.exists(k)
    l.auto()


@Theorem(
    ForAll(
        [lo, hi, n, k],
        lo < hi,
        n > 0,
        k >= 0,
        k <= n,
        real.icc(lo, hi)[_node(lo, hi, n, k)],
    )
)
def _grid_node_mem(l):
    lo, hi, n, k = l.fixes()
    l.intros()
    l.auto(by=[real.icc.defn(lo, hi)])


@Theorem(
    ForAll(
        [f, lo, hi, eps],
        lo < hi,
        cont_on(f, real.icc(lo, hi)),
        eps > 0,
        Exists(
            g,
            polygonal_on(g, lo, hi),
            ForAll(x, real.icc(lo, hi)[x], real.abs(f[x] - g[x]) < eps),
        ),
    )
)
def polygonal_approximation(l):
    """Abbott 6.7.3. Interpolating on a sufficiently fine mesh gives a uniform estimate."""
    f, lo, hi, eps = l.fixes()
    l.intros()
    interval = real.icc(lo, hi)
    l.have(is_compact(interval), by=[is_compact_icc(lo, hi)])
    l.have(Exists(x, interval[x]), by=[real.icc.defn(lo, hi)])
    bound = l.have(
        Exists(M, M > 0, ForAll(x, interval[x], real.abs(f[x]) <= M)),
        by=[_exists_abs_bound_of_cont_on_compact(f, interval)],
    )
    mass, facts = l.obtain(bound)
    _, bounded = l.andE(facts)
    uniform = l.have(
        uniform_cont_on(f, interval), by=[uniform_cont_on_of_is_compact(f, interval)]
    )
    half = l.have(eps / 2 > 0, by=[])
    delta, near = l.obtain(
        l.specialize(_exists_uniform_radius, f, interval, eps / 2, uniform, half)
    )
    _, near = l.andE(near)
    width = hi - lo
    mesh = l.have(
        Exists(n, width < delta * ToReal(n)), by=[real.archimedes(delta, width)]
    )
    count, _ = l.obtain(mesh)
    l.have(count > 0, by=[])
    l.have(width / ToReal(count) < delta, by=[])
    samples = Lambda(k, f[_node(lo, hi, count, k)])
    l.have(
        ForAll(k, k >= 0, k < count, real.abs(samples[k + 1] - samples[k]) <= 2 * mass)
    )
    with l:
        index = l.fix()
        l.intros()
        left, right = _node(lo, hi, count, index), _node(lo, hi, count, index + 1)
        in_left = l.have(interval[left], by=[_grid_node_mem(lo, hi, count, index)])
        in_right = l.have(
            interval[right], by=[_grid_node_mem(lo, hi, count, index + 1)]
        )
        l.specialize(bounded, left, in_left, keep=True)
        l.specialize(bounded, right, in_right)
        l.auto(
            by=[real.abs_triangle(f[right], f[left], RealVal(0)), real.abs_neg(f[left])]
        )

    interpolant = grid_interpolant(samples, lo, hi, count)
    l.exists(interpolant)
    l.split()
    l.auto(by=[grid_interpolant_polygonal(samples, lo, hi, count, 2 * mass)])
    point = l.fix()
    member = l.intro()
    cell = l.have(
        Exists(
            k,
            k >= 0,
            k < count,
            _node(lo, hi, count, k) <= point,
            point <= _node(lo, hi, count, k + 1),
        ),
        by=[_exists_grid_cell(lo, hi, count, point), real.icc.defn(lo, hi)],
    )
    index, _ = l.obtain(cell)
    left, right = _node(lo, hi, count, index), _node(lo, hi, count, index + 1)
    u = _coordinate(lo, hi, count, point)
    weight = u - ToReal(index)
    l.have(And(weight >= 0, weight <= 1), by=[])
    l.have(real.abs(left - point) < delta, by=[real.abs.defn(left - point)])
    l.have(real.abs(right - point) < delta, by=[real.abs.defn(right - point)])
    in_left = l.have(interval[left], by=[_grid_node_mem(lo, hi, count, index)])
    in_right = l.have(interval[right], by=[_grid_node_mem(lo, hi, count, index + 1)])
    l.specialize(near, left, point, in_left, member, keep=True)
    l.specialize(near, right, point, in_right, member)
    nonnegative = l.have(count >= 0, by=[])
    cells = l.specialize(interpolate_on_cell, samples, u, count, nonnegative)
    l.specialize(cells, index)
    mixed = (1 - weight) * f[left] + weight * f[right]
    l.have(
        interpolant[point] == mixed, by=[grid_interpolant.defn(samples, lo, hi, count)]
    )
    l.auto(
        by=[
            _abs_mix_sub_le(weight, f[left], f[right], f[point], eps / 2, eps / 2),
            real.abs_neg(mixed - f[point]),
        ]
    )
