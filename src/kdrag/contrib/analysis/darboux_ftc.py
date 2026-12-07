"""The fundamental theorem of calculus for the Darboux integral."""

from kdrag import Theorem
from kdrag.smt import And, Consts, Exists, ForAll, If, Implies, Ints, Lambda, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rset
from kdrag.theories.real.cont import cont_at_of_is_cont

from ._choice import axiom_of_choice
from .cont import (
    cont_on,
    cont_on_mono,
    cont_within_at,
    cont_within_at_of_cont_at,
    exists_interval_bounds_of_cont_within_at,
)
from .darboux_algebra import (
    _exists_small_rectangle_pair,
    _small_rectangle_pairs,
    abs_darboux_integral_sub_const_le,
)
from .darboux_integral import (
    _rectangle_pair,
    exists_darboux_integral_of_cont_on,
    has_darboux_integral,
    has_darboux_integral_unique,
    is_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .darboux_split import (
    has_darboux_integral_join,
    has_darboux_integral_split,
    has_darboux_integral_sub_of_prefixes,
)
from .deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_const,
    has_deriv_at_iff_remainder,
    has_deriv_at_sub,
    has_deriv_at_unique,
)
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
    lo, hi, prefixes, continuous = l.intros()
    l.rw(has_deriv_at_iff_remainder(G, f[c], c))
    epsilon = l.fix()
    positive = l.intro()
    radius, facts = l.obtain(
        l.specialize(
            exists_interval_bounds_of_cont_within_at,
            f,
            a,
            b,
            c,
            epsilon,
            lo,
            hi,
            continuous,
            positive,
        )
    )
    _, local = l.andE(facts)
    l.exists(radius)
    l.split()
    l.assumption()
    point = l.fix()
    near = l.intro()
    l.andE(l.specialize(local, point, near))
    left, right = real.min(point, c), real.max(point, c)
    endpoints = [real.min.defn(point, c), real.max.defn(point, c)]
    l.have(
        And(left <= right, right - left == real.abs(point - c)),
        by=[*endpoints, real.abs.defn(point - c)],
    )
    l.specialize(prefixes, left, keep=True)
    l.specialize(prefixes, right)
    value = G[right] - G[left]
    l.have(
        has_darboux_integral(f, left, right, value),
        by=[has_darboux_integral_sub_of_prefixes(f, a, left, right, G[left], G[right])],
    )
    l.auto(
        by=[
            abs_darboux_integral_sub_const_le(f, left, right, value, f[c], epsilon),
            *endpoints,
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


t, base = Reals("t base")


def _oriented_integral(f, base, t, value):
    return If(
        base <= t,
        has_darboux_integral(f, base, t, value),
        has_darboux_integral(f, t, base, -value),
    )


@Theorem(
    ForAll(
        [f, a, b], real.is_cont(f), a <= b, Exists(I, has_darboux_integral(f, a, b, I))
    )
)
def _continuous_integral_exists(l):
    f, a, b = l.fixes()
    l.intros()
    interval = real.icc(a, b)
    l.have(cont_on(f, interval))
    with l:
        l.unfold(cont_on)
        t = l.fix()
        l.intro()
        l.auto(by=[cont_at_of_is_cont(f, t), cont_within_at_of_cont_at(f, interval, t)])
    l.auto(by=[exists_darboux_integral_of_cont_on(f, a, b)])


@Theorem(
    ForAll(
        [F, f, a, b],
        a <= b,
        real.is_cont(f),
        ForAll(x, a <= x, x <= b, has_deriv_at(F, f[x], x)),
        has_darboux_integral(f, a, b, F[b] - F[a]),
    )
)
def has_darboux_integral_of_primitive(l):
    """Integrate a continuous function by taking the increment of its primitive."""
    F, f, a, b = l.fixes()
    _, _, derivative = l.intros()
    interval = real.icc(a, b)
    l.have(cont_on(F, interval))
    with l:
        l.unfold(cont_on)
        point = l.fix()
        l.intro()
        l.andE(l.have(And(a <= point, point <= b), by=[real.icc.defn(a, b)]))
        l.specialize(derivative, point)
        l.auto(
            by=[
                cont_at_of_has_deriv_at(F, point, f[point]),
                cont_within_at_of_cont_at(F, interval, point),
            ]
        )
    l.have(ForAll(x, a < x, x < b, has_deriv_at(F, f[x], x)), by=[])
    value, _ = l.obtain(
        l.have(
            Exists(I, has_darboux_integral(f, a, b, I)),
            by=[_continuous_integral_exists(f, a, b)],
        )
    )
    l.auto(by=[darboux_integral_eq_sub_of_has_deriv_at(F, f, a, b, value)])


@Theorem(
    ForAll(
        [f, G, base, a, t],
        a < base,
        a <= t,
        _oriented_integral(f, base, a, G[a]),
        _oriented_integral(f, base, t, G[t]),
        has_darboux_integral(f, a, t, G[t] - G[a]),
    )
)
def _prefix_from_oriented_integrals(l):
    f, G, base, a, t = l.fixes()
    l.intros()
    l.have(has_darboux_integral(f, a, base, -G[a]), by=[])
    l.cases(base <= t, t < base)
    l.auto(by=[has_darboux_integral_join(f, a, base, t, -G[a], G[t])])
    components = l.have(
        Exists(
            [I, J],
            has_darboux_integral(f, a, t, I),
            has_darboux_integral(f, t, base, J),
            -G[a] == I + J,
        ),
        by=[has_darboux_integral_split(f, a, t, base, -G[a])],
    )
    (_, right), _ = l.obtain(components)
    l.auto(by=[has_darboux_integral_unique(f, t, base, right, -G[t])])


@Theorem(
    ForAll(
        [f, base],
        real.is_cont(f),
        Exists(G, G[base] == 0, ForAll(t, has_deriv_at(G, f[t], t))),
    )
)
def exists_normalized_primitive(l):
    """A continuous function has a primitive on ℝ vanishing at the base point."""
    f, base = l.fixes()
    l.intro()
    selector = Lambda([x, y], _oriented_integral(f, base, x, y))
    available = l.have(ForAll(x, Exists(y, selector[x, y])))
    with l:
        point = l.fix()
        l.cases(base <= point, point < base)
        for left, right, sign in ((base, point, 1), (point, base, -1)):
            value, _ = l.obtain(
                l.have(
                    Exists(I, has_darboux_integral(f, left, right, I)),
                    by=[_continuous_integral_exists(f, left, right)],
                )
            )
            l.exists(sign * value)
            l.auto(by=[])
    G, integrals = l.obtain(l.specialize(axiom_of_choice, selector, available))
    normalized = Lambda(t, G[t] - G[base])
    l.exists(normalized)
    l.split()
    l.auto(by=[])

    # Rebase around the point of differentiation to apply the local prefix FTC.
    point = l.fix()
    left, right = real.min(base, point) - 1, point + 1
    l.have(left < base, by=[real.min.defn(base, point)])
    l.have(left < point, by=[real.min.defn(base, point)])
    l.specialize(integrals, left, keep=True)
    prefix = Lambda(t, G[t] - G[left])
    l.have(
        ForAll(x, left <= x, x <= right, has_darboux_integral(f, left, x, prefix[x]))
    )
    with l:
        s = l.fix()
        l.intros()
        l.specialize(integrals, s)
        l.auto(by=[_prefix_from_oriented_integrals(f, G, base, left, s)])
    interval = real.icc(left, right)
    l.have(
        cont_within_at(f, interval, point),
        by=[
            cont_at_of_is_cont(f, point),
            cont_within_at_of_cont_at(f, interval, point),
        ],
    )
    l.have(
        has_deriv_at(prefix, f[point], point),
        by=[
            has_deriv_at_of_darboux_prefix_integrals(f, prefix, left, right, point),
        ],
    )
    offset = G[base] - G[left]
    shifted = Lambda(t, prefix[t] - offset)
    l.have(normalized == shifted)
    with l:
        l.ext()
        l.fix()
        l.auto(by=[])
    l.auto(
        by=[
            has_deriv_at_const(offset, point),
            has_deriv_at_sub(prefix, Lambda(t, offset), point, f[point], 0),
        ]
    )
