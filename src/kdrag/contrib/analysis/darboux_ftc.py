"""The fundamental theorem of calculus for the Darboux integral."""

from kdrag import Theorem
from kdrag.smt import And, Consts, Exists, ForAll, Implies, Ints, Lambda, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rset

from ._choice import axiom_of_choice
from .cont import cont_on, cont_on_mono, cont_within_at
from .darboux_algebra import (
    _exists_small_rectangle_pair,
    _small_rectangle_pairs,
    darboux_integral_bounds,
)
from .darboux_integral import (
    _rectangle_pair,
    has_darboux_integral,
    is_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .darboux_split import (
    has_darboux_integral_split,
    has_darboux_integral_sub_of_prefixes,
)
from .deriv import has_deriv_at, has_deriv_at_iff_remainder, has_deriv_at_unique
from .integral import le_of_monotone_steps
from .mvt import mean_value_theorem

f, F, G = Consts("f F G", real.RFun)
xs, lo, hi = Consts("xs lo hi", real.RSeq)
n, i = Ints("n i")
a, b, c, x, y, u, v, L, U, I, J, eps = Reals("a b c x y u v L U I J eps")


@Theorem(
    ForAll(
        [F, f, a, b, u, v],
        cont_on(F, real.icc(a, b)),
        ForAll(x, a < x, x < b, has_deriv_at(F, f[x], x)),
        a <= u,
        u < v,
        v <= b,
        Exists(x, u < x, x < v, F[v] - F[u] == f[x] * (v - u)),
    )
)
def _exists_cell_increment(l):
    F, f, a, b, u, v = l.fixes()
    _, derivatives, *_ = l.intros()
    domain, cell = real.icc(a, b), real.icc(u, v)
    l.have(
        cont_on(F, cell),
        by=[rset.icc_subset_icc_iff(u, v, a, b), cont_on_mono(F, domain, cell)],
    )
    l.have(ForAll(x, u < x, x < v, has_deriv_at(F, f[x], x)))
    with l:
        point = l.fix()
        l.intros()
        l.specialize(derivatives, point)
        l.auto()
    slope = (F[v] - F[u]) / (v - u)
    tag = l.have(
        Exists(x, u < x, x < v, has_deriv_at(F, slope, x)),
        by=[mean_value_theorem(F, f, u, v)],
    )
    point, _ = l.obtain(tag)
    l.specialize(derivatives, point)
    l.exists(point)
    l.auto(by=[has_deriv_at_unique(F, point, f[point], slope)])


def _increment_bounds(F, xs, lo, hi, i):
    width = xs[i + 1] - xs[i]
    step = F[xs[i + 1]] - F[xs[i]]
    return And(lo[i] * width <= step, step <= hi[i] * width)


@Theorem(
    ForAll(
        [F, xs, lo, hi, n],
        n >= 0,
        ForAll(i, i >= 0, i < n, _increment_bounds(F, xs, lo, hi, i)),
        And(
            weighted_sum(xs, lo, n) <= F[xs[n]] - F[xs[0]],
            F[xs[n]] - F[xs[0]] <= weighted_sum(xs, hi, n),
        ),
    )
)
def _sum_increment_bounds(l):
    F, xs, lo, hi, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(xs, lo), weighted_sum_zero(xs, hi)])
    cell = l.fix()
    _, _, bounded = l.intros()
    l.have(ForAll(i, i >= 0, i < cell, _increment_bounds(F, xs, lo, hi, i)), by=[])
    l.specialize(bounded, cell)
    l.auto(by=[weighted_sum_succ(xs, lo, cell), weighted_sum_succ(xs, hi, cell)])


@Theorem(
    ForAll(
        [F, f, a, b, xs, n, lo, hi],
        cont_on(F, real.icc(a, b)),
        ForAll(x, a < x, x < b, has_deriv_at(F, f[x], x)),
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        And(
            weighted_sum(xs, lo, n) <= F[b] - F[a],
            F[b] - F[a] <= weighted_sum(xs, hi, n),
        ),
    )
)
def _increment_between_partition_sums(l):
    F, f, a, b, xs, n, lo, hi = l.fixes()
    _, _, part, _, _ = l.intros()
    l.unfold(is_partition, at=part)
    l.have(
        ForAll(i, i >= 0, i <= n, And(a <= xs[i], xs[i] <= b)),
        by=[le_of_monotone_steps(xs, n)],
    )
    l.have(ForAll(i, i >= 0, i < n, _increment_bounds(F, xs, lo, hi, i)))
    with l:
        cell = l.fix()
        l.intros()
        left, right = xs[cell], xs[cell + 1]
        l.have(left <= right, by=[])
        l.cases(left == right, left < right)
        with l.case(left == right):
            l.auto()
        with l.case(left < right):
            tag = l.have(
                Exists(
                    x, left < x, x < right, F[right] - F[left] == f[x] * (right - left)
                ),
                by=[_exists_cell_increment(F, f, a, b, left, right)],
            )
            point, _ = l.obtain(tag)
            l.have(lo[cell] <= f[point], by=[lower_heights.defn(f, xs, n, lo)])
            l.have(f[point] <= hi[cell], by=[upper_heights.defn(f, xs, n, hi)])
            l.auto()
    l.auto(by=[_sum_increment_bounds(F, xs, lo, hi, n)])


@Theorem(
    ForAll(
        [F, f, a, b, I],
        cont_on(F, real.icc(a, b)),
        ForAll(x, a < x, x < b, has_deriv_at(F, f[x], x)),
        has_darboux_integral(f, a, b, I),
        I == F[b] - F[a],
    )
)
def darboux_integral_eq_sub_of_has_deriv_at(l):
    """Abbott 7.5.1(i). The mean value bounds telescope to the net change."""
    F, f, a, b, I = l.fixes()
    l.intros()
    l.contra()
    increment = F[b] - F[a]
    distance = real.abs(I - increment)
    l.have(distance > 0, by=[real.abs.defn(I - increment)])
    gap = l.have(
        _small_rectangle_pairs(f, a, b, I, distance),
        by=[_exists_small_rectangle_pair(f, a, b, I, distance)],
    )
    (xs, n, lo, hi), _ = l.obtain(gap)
    low, high = weighted_sum(xs, lo, n), weighted_sum(xs, hi, n)
    l.have(
        And(low <= increment, increment <= high),
        by=[
            _rectangle_pair.defn(f, xs, n, a, b, lo, hi, low, high),
            _increment_between_partition_sums(F, f, a, b, xs, n, lo, hi),
        ],
    )
    l.auto(by=[real.abs.defn(I - increment)])


@Theorem(
    ForAll(
        [f, u, v, I, L, eps],
        u <= v,
        has_darboux_integral(f, u, v, I),
        ForAll(y, u <= y, y <= v, real.abs(f[y] - L) <= eps),
        real.abs(I - L * (v - u)) <= eps * (v - u),
    )
)
def _abs_darboux_integral_sub_const_le(l):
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


def _has_prefix_integrals(f, G, a, b):
    return ForAll(x, a <= x, x <= b, has_darboux_integral(f, a, x, G[x]))


@Theorem(
    ForAll(
        [f, G, a, b, c],
        a < c,
        c < b,
        _has_prefix_integrals(f, G, a, b),
        cont_within_at(f, real.icc(a, b), c),
        has_deriv_at(G, f[c], c),
    )
)
def has_deriv_at_of_darboux_prefix_integrals(l):
    """Abbott 7.5.1(ii). The prefix integral has derivative f at continuity points."""
    f, G, a, b, c = l.fixes()
    _, _, prefixes, _ = l.intros()
    l.rw(has_deriv_at_iff_remainder(G, f[c], c))
    epsilon = l.fix()
    positive = l.intro()
    domain = real.icc(a, b)
    radius_var = Reals("delta")[0]
    continuous = l.have(
        ForAll(
            eps,
            eps > 0,
            Exists(
                radius_var,
                radius_var > 0,
                ForAll(
                    x,
                    domain[x],
                    real.abs(c - x) < radius_var,
                    real.abs(f[c] - f[x]) < eps,
                ),
            ),
        ),
        by=[cont_within_at.defn(f, domain, c)],
    )
    radius, facts = l.obtain(l.specialize(continuous, epsilon, positive))
    _, close = l.andE(facts)
    # Work inside the original interval and inside the continuity radius.
    delta = real.min(radius, real.min(c - a, b - c))
    l.have(
        And(delta > 0, delta <= radius, delta <= c - a, delta <= b - c),
        by=[real.min.defn(radius, real.min(c - a, b - c)), real.min.defn(c - a, b - c)],
    )
    l.exists(delta)
    l.split()
    with l:
        l.auto()
    with l:
        point = l.fix()
        l.intro()
        left, right = real.min(point, c), real.max(point, c)
        l.have(
            And(
                a <= left,
                left <= right,
                right <= b,
                right - left == real.abs(point - c),
            ),
            by=[
                real.min.defn(point, c),
                real.max.defn(point, c),
                real.abs.defn(point - c),
            ],
        )
        l.specialize(prefixes, left, keep=True)
        l.specialize(prefixes, right)
        l.have(
            has_darboux_integral(f, left, right, G[right] - G[left]),
            by=[
                has_darboux_integral_sub_of_prefixes(
                    f, a, left, right, G[left], G[right]
                )
            ],
        )
        l.have(ForAll(y, left <= y, y <= right, real.abs(f[y] - f[c]) <= epsilon))
        with l:
            sample = l.fix()
            l.intros()
            l.specialize(close, sample)
            l.have(
                real.abs(c - sample) < radius,
                by=[
                    real.abs.defn(c - sample),
                    real.abs.defn(point - c),
                    real.min.defn(point, c),
                    real.max.defn(point, c),
                ],
            )
            l.auto(by=[real.icc.defn(a, b), real.abs_neg(f[sample] - f[c])])
        remainder = G[right] - G[left] - f[c] * (right - left)
        l.have(
            real.abs(remainder) <= epsilon * (right - left),
            by=[
                _abs_darboux_integral_sub_const_le(
                    f, left, right, G[right] - G[left], f[c], epsilon
                )
            ],
        )
        l.auto(
            by=[
                real.min.defn(point, c),
                real.max.defn(point, c),
                real.abs_neg(G[point] - G[c] - f[c] * (point - c)),
            ]
        )


@Theorem(
    ForAll(
        [f, a, b, I],
        a <= b,
        has_darboux_integral(f, a, b, I),
        Exists(G, _has_prefix_integrals(f, G, a, b)),
    )
)
def exists_darboux_prefix_integrals(l):
    """An integrable function has an accumulated integral on the whole interval."""
    f, a, b, I = l.fixes()
    l.intros()
    selector = Lambda(
        [x, y], Implies(And(a <= x, x <= b), has_darboux_integral(f, a, x, y))
    )
    available = l.have(ForAll(x, Exists(y, selector[x, y])))
    with l:
        point = l.fix()
        l.beta()
        in_interval = And(a <= point, point <= b)
        l.cases(in_interval, ~in_interval)
        with l.case(in_interval):
            parts = l.have(
                Exists(
                    [L, U],
                    has_darboux_integral(f, a, point, L),
                    has_darboux_integral(f, point, b, U),
                    I == L + U,
                ),
                by=[has_darboux_integral_split(f, a, point, b, I)],
            )
            (left, _), _ = l.obtain(parts)
            l.exists(left)
            l.auto()
        with l.case(~in_interval):
            l.exists(a)
            l.auto()
    chosen = l.specialize(axiom_of_choice, selector, available)
    accumulation, _ = l.obtain(chosen)
    l.exists(accumulation)
    point = l.fix()
    l.intros()
    l.auto()
