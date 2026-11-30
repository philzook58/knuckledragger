"""Uniform limits and the Darboux integral."""

from kdrag import Theorem
from kdrag.smt import And, Consts, Exists, ForAll, If, Ints, Lambda, RealVal, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from ._choice import exists_seq_of_forall_exists
from .darboux_algebra import (
    darboux_integral_bounds,
    has_darboux_integral_add,
    has_darboux_integral_smul,
)
from .darboux_integral import (
    _partition_gap,
    exists_darboux_integral_of_small_partition_gaps,
    has_darboux_integral,
    is_partition,
    lower_heights,
    partition_gap_of_integrable,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .funseq import F, exists_uniform_lim_cutoff, has_uniform_lim_on
from .integral import le_of_monotone_steps

f, g = Consts("f g", real.RFun)
xs, h, lo, hi, values = Consts("xs h lo hi values", real.RSeq)
i, n, N = Ints("i n N")
a, b, x, y, I, J, eps, eta = Reals("a b x y I J eps eta")


def _uniform_error(f, g, a, b, eta):
    return ForAll(x, real.icc(a, b)[x], real.abs(f[x] - g[x]) <= eta)


@Theorem(
    ForAll(
        [xs, h, n, eta],
        n >= 0,
        weighted_sum(xs, Lambda(i, h[i] + eta), n)
        == weighted_sum(xs, h, n) + eta * (xs[n] - xs[0]),
    )
)
def weighted_sum_add_const(l):
    """Shifting every height adds the shift times the total width."""
    xs, h, n, eta = l.fixes()
    l.intro()
    shifted = Lambda(i, h[i] + eta)
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[weighted_sum_zero(xs, shifted), weighted_sum_zero(xs, h)])
    cell = l.fix()
    l.intros()
    l.auto(by=[weighted_sum_succ(xs, shifted, cell), weighted_sum_succ(xs, h, cell)])


@Theorem(
    ForAll(
        [f, g, xs, n, a, b, lo, hi, eta],
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        _uniform_error(f, g, a, b, eta),
        And(
            lower_heights(g, xs, n, Lambda(i, lo[i] + (-eta))),
            upper_heights(g, xs, n, Lambda(i, hi[i] + eta)),
        ),
    )
)
def _heights_of_uniform_approximation(l):
    f, g, xs, n, a, b, lo, hi, eta = l.fixes()
    l.unfold(is_partition, lower_heights, upper_heights)
    l.beta()
    _, lower, upper, close = l.intros()
    vertices = l.have(
        ForAll(i, i >= 0, i <= n, And(a <= xs[i], xs[i] <= b)),
        by=[le_of_monotone_steps(xs, n)],
    )
    l.split()
    for bounds in (lower, upper):
        with l:
            cell, point = l.fixes()
            l.intros()
            l.specialize(vertices, cell, keep=True)
            l.specialize(vertices, cell + 1)
            l.specialize(close, point)
            l.specialize(bounds, cell, point)
            l.auto(by=[real.icc.defn(a, b), real.abs.defn(f[point] - g[point])])


@Theorem(
    ForAll(
        [f, g, a, b, eta, eps],
        _uniform_error(f, g, a, b, eta),
        _partition_gap(f, a, b, eps),
        _partition_gap(g, a, b, eps + 2 * eta * (b - a)),
    )
)
def partition_gap_of_uniform_approximation(l):
    """Widen the rectangles by eta at the top and bottom."""
    f, g, a, b, eta, epsilon = l.fixes()
    _, gap = l.intros()
    (xs, n, lo, hi), _ = l.obtain(gap)
    l.have(
        And(n >= 0, xs[0] == a, xs[n] == b),
        by=[is_partition.defn(xs, n, a, b)],
    )
    l.exists(xs, n, Lambda(i, lo[i] + (-eta)), Lambda(i, hi[i] + eta))
    l.auto(
        by=[
            _heights_of_uniform_approximation(f, g, xs, n, a, b, lo, hi, eta),
            weighted_sum_add_const(xs, lo, n, -eta),
            weighted_sum_add_const(xs, hi, n, eta),
        ]
    )


@Theorem(
    ForAll(
        [f, g, a, b, I, J, eta],
        a <= b,
        has_darboux_integral(f, a, b, I),
        has_darboux_integral(g, a, b, J),
        _uniform_error(f, g, a, b, eta),
        real.abs(I - J) <= eta * (b - a),
    )
)
def abs_sub_darboux_integral_le_of_uniform_error(l):
    """A uniform error bound integrates to the error times the interval length."""
    f, g, a, b, I, J, eta = l.fixes()
    _, _, _, close = l.intros()
    minus_g = Lambda(x, RealVal(-1) * g[x])
    difference = Lambda(x, f[x] - g[x])
    l.have(
        has_darboux_integral(minus_g, a, b, -J),
        by=[has_darboux_integral_smul(g, a, b, J, -1)],
    )
    l.have(
        has_darboux_integral(difference, a, b, I - J),
        by=[has_darboux_integral_add(f, minus_g, a, b, I, -J)],
    )
    l.have(ForAll(x, a <= x, x <= b, And(-eta <= f[x] - g[x], f[x] - g[x] <= eta)))
    with l:
        point = l.fix()
        l.intros()
        l.specialize(close, point)
        l.auto(by=[real.icc.defn(a, b), real.abs.defn(f[point] - g[point])])
    l.auto(
        by=[
            darboux_integral_bounds(difference, a, b, I - J, -eta, eta),
            real.abs.defn(I - J),
        ]
    )


@Theorem(
    ForAll(
        [F, f, a, b],
        a <= b,
        has_uniform_lim_on(F, f, real.icc(a, b)),
        ForAll(n, n >= 0, Exists(I, has_darboux_integral(F[n], a, b, I))),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_has_uniform_lim_on(l):
    """An integrable approximant supplies a small-gap partition for the limit."""
    F, f, a, b = l.fixes()
    _, uniform, integrable = l.intros()
    l.apply(exists_darboux_integral_of_small_partition_gaps(f, a, b))
    epsilon = l.fix()
    l.intro()
    tolerance = epsilon / (4 * (b - a + 1))
    positive = l.have(tolerance > 0, by=[])
    cutoff, close = l.obtain(
        l.specialize(
            exists_uniform_lim_cutoff,
            F,
            f,
            real.icc(a, b),
            tolerance,
            uniform,
            positive,
        )
    )
    index = If(cutoff >= 0, cutoff + 1, 0)
    beyond = l.have(index > cutoff, by=[])
    nonnegative = l.have(index >= 0, by=[])
    l.specialize(close, index, beyond)
    l.specialize(integrable, index, nonnegative)
    l.have(_uniform_error(F[index], f, a, b, tolerance), by=[])
    l.have(
        _partition_gap(F[index], a, b, epsilon / 2),
        by=[partition_gap_of_integrable(F[index], a, b, epsilon / 2)],
    )
    # Increase the gap by less than the remaining half of the error budget.
    widened = epsilon / 2 + 2 * tolerance * (b - a)
    gap = l.have(
        _partition_gap(f, a, b, widened),
        by=[
            partition_gap_of_uniform_approximation(
                F[index], f, a, b, tolerance, epsilon / 2
            )
        ],
    )
    (xs, n, lo, hi), _ = l.obtain(gap)
    l.exists(xs, n, lo, hi)
    l.auto()


@Theorem(
    ForAll(
        [F, f, a, b, values, I],
        a <= b,
        has_uniform_lim_on(F, f, real.icc(a, b)),
        ForAll(n, n >= 0, has_darboux_integral(F[n], a, b, values[n])),
        has_darboux_integral(f, a, b, I),
        rseq.has_lim(values, I),
    )
)
def has_lim_darboux_integrals_of_has_uniform_lim_on(l):
    """The same uniform cutoff controls the errors in the integral values."""
    F, f, a, b, values, I = l.fixes()
    _, uniform, integrable, _ = l.intros()
    l.unfold(rseq.has_lim)
    epsilon = l.fix()
    l.intro()
    tolerance = epsilon / (b - a + 1)
    positive = l.have(tolerance > 0, by=[])
    cutoff, close = l.obtain(
        l.specialize(
            exists_uniform_lim_cutoff,
            F,
            f,
            real.icc(a, b),
            tolerance,
            uniform,
            positive,
        )
    )
    l.exists(If(cutoff >= 0, cutoff, 0))
    index = l.fix()
    l.intro()
    beyond = l.have(index > cutoff, by=[])
    nonnegative = l.have(index >= 0, by=[])
    l.specialize(close, index, beyond)
    l.specialize(integrable, index, nonnegative)
    l.have(_uniform_error(F[index], f, a, b, tolerance), by=[])
    l.auto(
        by=[
            abs_sub_darboux_integral_le_of_uniform_error(
                F[index], f, a, b, values[index], I, tolerance
            )
        ]
    )


@Theorem(
    ForAll(
        [F, f, a, b],
        a <= b,
        has_uniform_lim_on(F, f, real.icc(a, b)),
        ForAll(n, n >= 0, Exists(y, has_darboux_integral(F[n], a, b, y))),
        Exists(
            [I, values],
            has_darboux_integral(f, a, b, I),
            ForAll(n, n >= 0, has_darboux_integral(F[n], a, b, values[n])),
            rseq.has_lim(values, I),
        ),
    )
)
def darboux_integrable_limit(l):
    """Abbott 7.4.4. The integrals converge to the integral of the uniform limit."""
    F, f, a, b = l.fixes()
    l.intros()
    integrable = l.have(
        Exists(I, has_darboux_integral(f, a, b, I)),
        by=[exists_darboux_integral_of_has_uniform_lim_on(F, f, a, b)],
    )
    value, _ = l.obtain(integrable)
    relation = Lambda([n, y], has_darboux_integral(F[n], a, b, y))
    available = l.have(ForAll(n, n >= 0, Exists(y, relation[n, y])))
    with l:
        l.beta()
        l.assumption()
    choice = l.specialize(exists_seq_of_forall_exists, relation, available)
    integrals, _ = l.obtain(choice)
    l.have(ForAll(n, n >= 0, has_darboux_integral(F[n], a, b, integrals[n])), by=[])
    l.exists(value, integrals)
    l.auto(
        by=[
            has_lim_darboux_integrals_of_has_uniform_lim_on(
                F, f, a, b, integrals, value
            )
        ]
    )
