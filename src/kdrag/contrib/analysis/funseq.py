"""Uniform convergence of real-valued function sequences."""

from kdrag import Theorem, define
from kdrag.smt import (
    Array,
    Const,
    Eq,
    Exists,
    ForAll,
    If,
    IntSort,
    IntVal,
    Ints,
    Lambda,
    Reals,
)
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .cauchy import is_cauchy_iff_exists_has_lim
from .cont import cont_on, cont_within_at
from .rseq import abs_sub_le_of_has_lim

F = Array("F", IntSort(), real.RFun)
f = Const("f", real.RFun)
A = real.A
n, m, N = Ints("n m N")
x, eps, p, delta = Reals("x eps p delta")
g = Const("g", real.RFun)

has_pointwise_lim_on = define(
    "analysis.has_pointwise_lim_on",
    [F, f, A],
    ForAll(x, A[x], rseq.has_lim(Lambda(n, F[n][x]), f[x])),
)

# Abbott 6.2.3. The cutoff in eventually is shared by every x in A.
has_uniform_lim_on = define(
    "analysis.has_uniform_lim_on",
    [F, f, A],
    ForAll(
        eps,
        eps > 0,
        rseq.eventually(Lambda(n, ForAll(x, A[x], real.abs(F[n][x] - f[x]) < eps))),
    ),
)

uniform_cauchy_on = define(
    "analysis.uniform_cauchy_on",
    [F, A],
    ForAll(
        eps,
        eps > 0,
        Exists(
            N,
            ForAll(
                [n, m], n > N, m > N, ForAll(x, A[x], real.abs(F[n][x] - F[m][x]) < eps)
            ),
        ),
    ),
)


@Theorem(
    ForAll(
        [F, f, A, eps],
        has_uniform_lim_on(F, f, A),
        eps > 0,
        Exists(N, ForAll(n, n > N, ForAll(x, A[x], real.abs(F[n][x] - f[x]) < eps))),
    )
)
def exists_uniform_lim_cutoff(l):
    """Expose the cutoff and its estimate from uniform convergence."""
    _, _, _, eps = l.fixes()
    l.unfold(has_uniform_lim_on)
    l.unfold(rseq.eventually)
    l.beta()
    uniform, positive = l.intros()
    l.specialize(uniform, eps, positive)
    l.assumption()


@Theorem(ForAll([F, f, A], has_uniform_lim_on(F, f, A), has_pointwise_lim_on(F, f, A)))
def has_pointwise_lim_on_of_has_uniform_lim_on(l):
    """The common cutoff works at each point of the domain."""
    F, f, A = l.fixes()
    uniform = l.intro()
    l.unfold(has_pointwise_lim_on)
    point = l.fix()
    member = l.intro()
    l.unfold(rseq.has_lim)
    l.beta()
    eps = l.fix()
    positive = l.intro()
    cutoff, close = l.obtain(
        l.specialize(exists_uniform_lim_cutoff, F, f, A, eps, uniform, positive)
    )
    l.exists(cutoff)
    j = l.fix()
    late = l.intro()
    estimate = l.specialize(close, j, late)
    l.specialize(estimate, point, member)
    l.auto()


@Theorem(ForAll([F, f, A], has_uniform_lim_on(F, f, A), uniform_cauchy_on(F, A)))
def uniform_cauchy_on_of_has_uniform_lim_on(l):
    """Use the same cutoff for both terms, each within eps/2 of the limit."""
    F, f, A = l.fixes()
    l.unfold(has_uniform_lim_on, uniform_cauchy_on)
    l.unfold(rseq.eventually)
    l.beta()
    converges = l.intro()
    eps = l.fix()
    l.intro()
    half = l.have(eps / 2 > 0, by=[])
    cutoff, close = l.obtain(l.specialize(converges, eps / 2, half))
    l.exists(cutoff)
    n, m = l.fixes()
    late_n, late_m = l.intros()
    near_n = l.specialize(close, n, late_n, keep=True)
    near_m = l.specialize(close, m, late_m)
    x = l.fix()
    member = l.intro()
    l.specialize(near_n, x, member)
    l.specialize(near_m, x, member)
    l.auto(by=[real.abs_triangle(F[n][x], F[m][x], f[x]), real.abs_neg(F[m][x] - f[x])])


@Theorem(
    ForAll(
        [F, A, eps],
        uniform_cauchy_on(F, A),
        eps > 0,
        Exists(
            N,
            ForAll(
                [n, m], n > N, m > N, ForAll(x, A[x], real.abs(F[n][x] - F[m][x]) < eps)
            ),
        ),
    )
)
def exists_uniform_cauchy_cutoff(l):
    """Expose the common cutoff for a uniformly Cauchy family."""
    _, _, eps = l.fixes()
    l.unfold(uniform_cauchy_on)
    cauchy, positive = l.intros()
    l.specialize(cauchy, eps, positive)
    l.assumption()


@Theorem(
    ForAll([F, A], Eq(uniform_cauchy_on(F, A), Exists(f, has_uniform_lim_on(F, f, A))))
)
def uniform_cauchy_on_iff_exists_has_uniform_lim_on(l):
    """Abbott 6.2.5. Uniformly Cauchy function sequences have a uniform limit."""
    F, A = l.fixes()
    l.split()
    l.unfold(uniform_cauchy_on)
    tails = l.intro()

    # Each x in A determines a Cauchy sequence of real numbers.
    limit = Lambda(x, rseq.lim(Lambda(n, F[n][x])))
    pointwise = l.have(ForAll(x, A[x], rseq.has_lim(Lambda(n, F[n][x]), limit[x])))
    point = l.fix()
    member = l.intro()
    values = Lambda(n, F[n][point])
    l.have(rseq.is_cauchy(values))
    l.unfold(rseq.is_cauchy)
    l.beta()
    eps = l.fix()
    positive = l.intro()
    cutoff, close = l.obtain(l.specialize(tails, eps, positive))
    l.exists(cutoff)
    left, right = l.fixes()
    late_n, late_m = l.intros()
    at_point = l.specialize(close, left, right, late_n, late_m)
    l.specialize(at_point, point, member)
    l.assumption()
    l.beta()
    l.auto(
        by=[
            is_cauchy_iff_exists_has_lim(values),
            rseq.is_conv.defn(values),
            rseq.lim_defn.forall([rseq.A])(values),
        ]
    )

    # For n past the common cutoff, send m to infinity in the tail bound.
    l.exists(limit)
    l.unfold(has_uniform_lim_on)
    l.unfold(rseq.eventually)
    l.beta()
    eps = l.fix()
    l.intro()
    half = l.have(eps / 2 > 0, by=[])
    cutoff, close = l.obtain(l.specialize(tails, eps / 2, half))
    l.exists(cutoff)
    index = l.fix()
    l.intro()
    point = l.fix()
    member = l.intro()
    l.specialize(pointwise, point, member)
    values = Lambda(n, F[n][point])
    l.have(
        ForAll(m, m >= cutoff + 1, real.abs(F[m][point] - F[index][point]) <= eps / 2)
    )
    other = l.fix()
    l.intro()
    l.specialize(close, other, index)
    l.auto()
    l.auto(
        by=[
            abs_sub_le_of_has_lim(
                values, limit[point], F[index][point], eps / 2, cutoff + 1
            ),
            real.abs_neg(limit[point] - F[index][point]),
        ]
    )

    f, _ = l.obtain(l.intro())
    l.auto(by=[uniform_cauchy_on_of_has_uniform_lim_on(F, f, A)])


def _continuity_radius(f, A, p, eps):
    return Exists(
        delta,
        delta > 0,
        ForAll(x, A[x], real.abs(p - x) < delta, real.abs(f[p] - f[x]) < eps),
    )


@Theorem(
    ForAll(
        [f, g, A, p, eps],
        A[p],
        eps > 0,
        cont_within_at(g, A, p),
        ForAll(x, A[x], real.abs(g[x] - f[x]) < eps / 3),
        _continuity_radius(f, A, p, eps),
    )
)
def _continuity_radius_of_uniform_approximation(l):
    f, g, A, p, eps = l.fixes()
    l.unfold(cont_within_at)
    member, _, continuous, close = l.intros()
    third = l.have(eps / 3 > 0, by=[])
    radius, witness = l.obtain(l.specialize(continuous, eps / 3, third))
    _, nearby = l.andE(witness)
    l.exists(radius)
    l.split()
    l.auto()
    q = l.fix()
    in_set, _ = l.intros()
    l.specialize(nearby, q, in_set)
    l.specialize(close, p, member, keep=True)
    l.specialize(close, q, in_set)
    l.auto(
        by=[
            real.abs_neg(g[p] - f[p]),
            real.abs_triangle(f[p], f[q], g[p]),
            real.abs_triangle(g[p], f[q], g[q]),
        ]
    )


@Theorem(
    ForAll(
        [F, f, A],
        ForAll(n, n >= 0, cont_on(F[n], A)),
        has_uniform_lim_on(F, f, A),
        cont_on(f, A),
    )
)
def cont_on_of_has_uniform_lim_on(l):
    """A uniform limit of continuous functions is continuous."""
    F, f, A = l.fixes()
    continuous, uniform = l.intros()
    l.unfold(cont_on)
    p = l.fix()
    member = l.intro()
    l.unfold(cont_within_at)
    eps = l.fix()
    l.intro()
    third = l.have(eps / 3 > 0, by=[])
    cutoff, close = l.obtain(
        l.specialize(exists_uniform_lim_cutoff, F, f, A, eps / 3, uniform, third)
    )
    index = If(cutoff >= 0, cutoff, IntVal(0)) + 1
    after_cutoff = l.have(index > cutoff, by=[])
    nonnegative = l.have(index >= 0, by=[])
    term_cont = l.specialize(continuous, index, nonnegative)
    l.unfold(cont_on, at=term_cont)
    l.specialize(cont_on.defn(F[index], A).thm.arg(1), p, member)
    l.specialize(close, index, after_cutoff)
    l.auto(by=[_continuity_radius_of_uniform_approximation(f, F[index], A, p, eps)])
