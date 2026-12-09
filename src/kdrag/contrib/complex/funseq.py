"""Uniform convergence of complex-valued functions on planar sets."""

from kdrag import Theorem, define
from kdrag.smt import ArraySort, Consts, Exists, ForAll, If, IntSort, Ints, Lambda
from kdrag.tactics import choose_fun
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.cont import (
    CFun,
    _continuity_radius,
    cont_on,
    cont_within_at,
    exists_continuity_radius,
    exists_lim_cutoff,
    f,
)
from kdrag.contrib.complex.topology import A, dist, dist_comm, dist_triangle, eps, x, y

F = Consts("F", ArraySort(IntSort(), CFun))[0]
g = Consts("g", CFun)[0]
n, m, cutoff = Ints("n m cutoff")


def _uniform_tail(F, f, A, eps):
    return Exists(
        cutoff, ForAll(n, n > cutoff, ForAll(x, A[x], dist(F[n][x], f[x]) < eps))
    )


has_uniform_lim_on = define(
    "CFunSeq.has_uniform_lim_on",
    [F, f, A],
    ForAll(eps, eps > 0, _uniform_tail(F, f, A, eps)),
)
uniform_cauchy_on = define(
    "CFunSeq.uniform_cauchy_on",
    [F, A],
    ForAll(
        eps,
        eps > 0,
        Exists(
            cutoff,
            ForAll(
                [n, m],
                n > cutoff,
                m > cutoff,
                ForAll(x, A[x], dist(F[n][x], F[m][x]) < eps),
            ),
        ),
    ),
)


@Theorem(
    ForAll([F, A, x], uniform_cauchy_on(F, A), A[x], cseq.is_cauchy(Lambda(n, F[n][x])))
)
def _is_cauchy_at(l):
    F, A, x = l.fixes()
    l.unfold(uniform_cauchy_on)
    uniform, member = l.intros()
    l.unfold(cseq.is_cauchy)
    eps = l.fix()
    positive = l.intro()
    cutoff, close = l.obtain(l.specialize(uniform, eps, positive))
    l.exists(cutoff)
    n, m = l.fixes()
    after_n, after_m = l.intros()
    l.specialize(close, n, m, after_n, after_m, x, member)
    l.auto(by=[dist.defn(F[n][x], F[m][x])])


(_choose_limit,), _choose_limit_spec = choose_fun(
    [F, x], Exists(y, cseq.has_lim(Lambda(n, F[n][x]), y))
)


@Theorem(
    ForAll([F, A], uniform_cauchy_on(F, A), Exists(f, has_uniform_lim_on(F, f, A)))
)
def exists_uniform_lim_of_uniform_cauchy(l):
    """A uniformly Cauchy sequence of functions has a uniform limit."""
    F, A = l.fixes()
    uniform = l.intro()
    f = Lambda(x, _choose_limit(F, x))
    l.exists(f)
    pointwise = l.have(ForAll(x, A[x], cseq.has_lim(Lambda(n, F[n][x]), f[x])))
    with l:
        point = l.fix()
        l.intro()
        sequence = Lambda(n, F[n][point])
        l.have(cseq.is_cauchy(sequence), by=[_is_cauchy_at(F, A, point)])
        l.auto(
            by=[
                cseq.is_cauchy_iff_exists_has_lim(sequence),
                _choose_limit_spec(F, point),
            ]
        )
    l.unfold(has_uniform_lim_on)
    l.unfold(uniform_cauchy_on, at=uniform)
    eps = l.fix()
    l.intro()
    half = l.have(eps / 2 > 0, by=[])
    first, close = l.obtain(
        l.specialize(uniform_cauchy_on.defn(F, A).thm.arg(1), eps / 2, half)
    )
    l.exists(first)
    index = l.fix()
    late = l.intro()
    point = l.fix()
    member = l.intro()
    tends = l.specialize(pointwise, point, member)
    sequence = Lambda(n, F[n][point])
    second, near = l.obtain(
        l.specialize(exists_lim_cutoff, sequence, f[point], eps / 2, tends, half)
    )
    k = If(first < second, second, first) + 1
    l.specialize(close, index, k, late)
    l.specialize(near, k)
    l.auto(by=[dist_triangle(F[index][point], F[k][point], f[point])])


@Theorem(
    ForAll(
        [f, g, A, x, eps],
        A[x],
        eps > 0,
        cont_within_at(g, A, x),
        ForAll(y, A[y], dist(g[y], f[y]) < eps / 3),
        _continuity_radius(f, A, x, eps),
    )
)
def _continuity_radius_of_uniform_approximation(l):
    f, g, A, x, eps = l.fixes()
    member, _, at_x, bounds = l.intros()
    third = l.have(eps / 3 > 0, by=[])
    radius, witness = l.obtain(
        l.specialize(exists_continuity_radius, g, A, x, eps / 3, at_x, third)
    )
    _, nearby = l.andE(witness)
    l.exists(radius)
    l.split()
    l.auto()
    y = l.fix()
    inside, small = l.intros()
    l.specialize(bounds, x, member, keep=True)
    l.specialize(bounds, y, inside)
    l.specialize(nearby, y, inside, small)
    l.auto(
        by=[
            dist_comm(f[y], g[y]),
            dist_triangle(f[y], g[y], f[x]),
            dist_triangle(g[y], g[x], f[x]),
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
    l.unfold(has_uniform_lim_on)
    continuous, uniform = l.intros()
    l.unfold(cont_on).unfold(cont_within_at)
    x = l.fix()
    member = l.intro()
    eps = l.fix()
    l.intro()
    third = l.have(eps / 3 > 0, by=[])
    cutoff, close = l.obtain(l.specialize(uniform, eps / 3, third))
    k = If(cutoff < 0, 0, cutoff) + 1
    nonnegative = l.have(k >= 0, by=[])
    term = l.specialize(continuous, k, nonnegative)
    l.unfold(cont_on, at=term)
    l.specialize(cont_on.defn(F[k], A).thm.arg(1), x, member)
    late = l.have(k > cutoff, by=[])
    l.specialize(close, k, late)
    l.auto(by=[_continuity_radius_of_uniform_approximation(f, F[k], A, x, eps)])
