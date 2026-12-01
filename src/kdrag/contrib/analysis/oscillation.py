"""Local oscillation and the closed sets used in Abbott's integrability criterion."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    Exists,
    ForAll,
    If,
    Ints,
    Lambda,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .compact import (
    is_compact,
    is_compact_of_is_closed_of_is_bounded,
    is_bounded_of_is_compact,
    is_closed_of_is_compact,
    is_bounded,
)
from .cont import cont_within_at, exists_cont_within_at_radius
from .topology import is_closed_of_seq_limits, mem_of_has_lim_of_eventually_mem

f = real.f
A = real.A
seq = rseq.a
p, q, x, y, alpha, beta, delta, eps = Reals("p q x y alpha beta delta eps")
n, N = Ints("n N")


def _oscillation_bound(f, A, p, alpha, delta):
    return ForAll(
        [x, y],
        A[x],
        A[y],
        real.abs(p - x) < delta,
        real.abs(p - y) < delta,
        real.abs(f[x] - f[y]) < alpha,
    )


alpha_cont_within_at = define(
    "analysis.alpha_cont_within_at",
    [f, A, p, alpha],
    Exists(delta, delta > 0, _oscillation_bound(f, A, p, alpha, delta)),
)


@Theorem(
    ForAll(
        [f, A, p, alpha, beta],
        alpha <= beta,
        alpha_cont_within_at(f, A, p, alpha),
        alpha_cont_within_at(f, A, p, beta),
    )
)
def alpha_cont_within_at_mono(l):
    f, A, p, alpha, beta = l.fixes()
    l.unfold(alpha_cont_within_at)
    _, small = l.intros()
    radius, facts = l.obtain(small)
    _, bound = l.andE(facts)
    l.exists(radius)
    l.split()
    l.assumption()
    x, y = l.fixes()
    l.intros()
    l.specialize(bound, x, y)
    l.auto()


@Theorem(
    ForAll(
        [f, A, p, alpha],
        cont_within_at(f, A, p),
        alpha > 0,
        alpha_cont_within_at(f, A, p, alpha),
    )
)
def alpha_cont_within_at_of_cont_within_at(l):
    f, A, p, alpha = l.fixes()
    continuous, _ = l.intros()
    half = l.have(alpha / 2 > 0, by=[])
    radius, facts = l.obtain(
        l.specialize(exists_cont_within_at_radius, f, A, p, alpha / 2, continuous, half)
    )
    _, close = l.andE(facts)
    l.unfold(alpha_cont_within_at)
    l.exists(radius)
    l.split()
    l.assumption()
    x, y = l.fixes()
    l.intros()
    l.specialize(close, x, keep=True)
    l.specialize(close, y)
    l.auto(
        by=[
            real.abs.defn(f[p] - f[x]),
            real.abs.defn(f[x] - f[p]),
            real.abs_triangle(f[x], f[y], f[p]),
        ]
    )


@Theorem(
    ForAll(
        [f, A, p],
        A[p],
        ForAll(alpha, alpha > 0, alpha_cont_within_at(f, A, p, alpha)),
        cont_within_at(f, A, p),
    )
)
def cont_within_at_of_forall_alpha_cont_within_at(l):
    f, A, p = l.fixes()
    _, at_every_scale = l.intros()
    l.unfold(cont_within_at)
    epsilon = l.fix()
    positive = l.intro()
    l.specialize(at_every_scale, epsilon, positive)
    radius_exists = l.have(
        Exists(delta, delta > 0, _oscillation_bound(f, A, p, epsilon, delta)),
        by=[alpha_cont_within_at.defn(f, A, p, epsilon)],
    )
    radius, facts = l.obtain(radius_exists)
    _, bound = l.andE(facts)
    l.exists(radius)
    l.split()
    l.assumption()
    point = l.fix()
    l.intros()
    l.specialize(bound, p, point)
    l.auto(by=[real.abs.defn(p - p)])


@Theorem(
    ForAll(
        [f, A, p, alpha],
        alpha_cont_within_at(f, A, p, alpha),
        Exists(
            delta,
            delta > 0,
            ForAll(q, real.abs(p - q) < delta, alpha_cont_within_at(f, A, q, alpha)),
        ),
    )
)
def exists_alpha_cont_within_at_neighborhood(l):
    """A smaller neighborhood inherits the same oscillation bound."""
    f, A, p, alpha = l.fixes()
    l.intro()
    witness = l.have(
        Exists(delta, delta > 0, _oscillation_bound(f, A, p, alpha, delta)),
        by=[alpha_cont_within_at.defn(f, A, p, alpha)],
    )
    radius, facts = l.obtain(witness)
    _, bound = l.andE(facts)
    l.exists(radius / 2)
    l.split()
    l.auto()
    center = l.fix()
    l.intro()
    l.unfold(alpha_cont_within_at)
    l.exists(radius / 2)
    l.split()
    l.auto()
    x, y = l.fixes()
    l.intros()
    l.specialize(bound, x, y)
    l.auto(by=[real.abs_triangle(p, x, center), real.abs_triangle(p, y, center)])


oscillation_set = define(
    "analysis.oscillation_set",
    [f, A, alpha],
    Lambda(p, And(A[p], ~alpha_cont_within_at(f, A, p, alpha))),
)


discontinuity_set = define(
    "analysis.discontinuity_set",
    [f, A],
    Lambda(p, And(A[p], ~cont_within_at(f, A, p))),
)


@Theorem(
    ForAll(
        [f, A, alpha, beta],
        alpha <= beta,
        oscillation_set(f, A, beta) <= oscillation_set(f, A, alpha),
    )
)
def oscillation_set_antitone(l):
    f, A, alpha, beta = l.fixes()
    l.intro()
    small, large = oscillation_set(f, A, alpha), oscillation_set(f, A, beta)
    l.have(ForAll(x, large[x], small[x]))
    with l:
        l.unfold(oscillation_set)
        l.beta()
        point = l.fix()
        l.intro()
        l.auto(by=[alpha_cont_within_at_mono(f, A, point, alpha, beta)])
    l.auto()


@Theorem(
    ForAll(
        [f, A, alpha], real.is_closed(A), real.is_closed(oscillation_set(f, A, alpha))
    )
)
def is_closed_oscillation_set(l):
    """Abbott 7.6.8. A convergent sequence of bad points has a bad limit."""
    f, A, alpha = l.fixes()
    l.intro()
    bad = oscillation_set(f, A, alpha)
    l.apply(is_closed_of_seq_limits(bad))
    sequence, point = l.fixes()
    bad_terms, limit = l.intros()
    l.have(ForAll(n, n >= 0, A[sequence[n]]))
    with l:
        index = l.fix()
        nonnegative = l.intro()
        l.specialize(bad_terms, index, nonnegative)
        l.auto(by=[oscillation_set.defn(f, A, alpha)])
    l.have(
        rseq.eventually(Lambda(n, A[sequence[n]])),
        by=[rseq.eventually_of_forall_nonneg(Lambda(n, A[sequence[n]]))],
    )
    l.have(A[point], by=[mem_of_has_lim_of_eventually_mem(A, sequence, point)])
    l.unfold(oscillation_set)
    l.beta()
    l.split()
    l.assumption()
    l.contra()
    l.have(alpha_cont_within_at(f, A, point, alpha), by=[])
    nearby = l.have(
        Exists(
            delta,
            delta > 0,
            ForAll(
                q, real.abs(point - q) < delta, alpha_cont_within_at(f, A, q, alpha)
            ),
        ),
        by=[exists_alpha_cont_within_at_neighborhood(f, A, point, alpha)],
    )
    radius, facts = l.obtain(nearby)
    _, good_near = l.andE(facts)
    l.have(
        rseq.eventually(rseq.near(sequence, point, radius)),
        by=[rseq.eventually_near(sequence, point, radius)],
    )
    cutoff_exists = l.have(
        Exists(N, ForAll(n, n > N, real.abs(sequence[n] - point) < radius)),
        by=[rseq.eventually.defn(rseq.near(sequence, point, radius))],
    )
    cutoff, close = l.obtain(cutoff_exists)
    index = If(cutoff >= 0, cutoff + 1, 0)
    nonnegative = l.have(index >= 0, by=[])
    beyond = l.have(index > cutoff, by=[])
    l.specialize(bad_terms, index, nonnegative)
    l.specialize(close, index, beyond)
    l.specialize(good_near, sequence[index])
    l.auto(
        by=[oscillation_set.defn(f, A, alpha), real.abs_neg(sequence[index] - point)]
    )


@Theorem(ForAll([f, A, alpha], is_compact(A), is_compact(oscillation_set(f, A, alpha))))
def is_compact_oscillation_set(l):
    f, A, alpha = l.fixes()
    l.intro()
    bad = oscillation_set(f, A, alpha)
    l.apply(is_compact_of_is_closed_of_is_bounded(bad))
    l.split()
    l.auto(by=[is_closed_oscillation_set(f, A, alpha), is_closed_of_is_compact(A)])
    l.have(is_bounded(A), by=[is_bounded_of_is_compact(A)])
    bounds = l.have(is_bounded.defn(A).thm.arg(1), by=[is_bounded.defn(A)])
    bound, facts = l.obtain(bounds)
    _, contains = l.andE(facts)
    l.unfold(is_bounded)
    l.exists(bound)
    l.split()
    l.assumption()
    point = l.fix()
    l.intro()
    l.specialize(contains, point)
    l.auto(by=[oscillation_set.defn(f, A, alpha)])


def _alpha_at_index(n):
    return RealVal(1) / (ToReal(n) + 1)


@Theorem(
    ForAll(
        [f, A, p],
        A[p],
        ForAll(n, n >= 0, alpha_cont_within_at(f, A, p, _alpha_at_index(n))),
        cont_within_at(f, A, p),
    )
)
def cont_within_at_of_alpha_cont_within_at_inv_succ(l):
    f, A, p = l.fixes()
    _, at_every_scale = l.intros()
    l.apply(cont_within_at_of_forall_alpha_cont_within_at(f, A, p))
    l.split()
    l.assumption()
    tolerance = l.fix()
    l.intro()
    large = l.have(
        Exists(N, 1 < tolerance * ToReal(N)),
        by=[real.archimedes(tolerance, 1)],
    )
    index, _ = l.obtain(large)
    nonnegative = l.have(index >= 0, by=[])
    l.specialize(at_every_scale, index, nonnegative)
    l.have(_alpha_at_index(index) <= tolerance, by=[])
    l.auto(by=[alpha_cont_within_at_mono(f, A, p, _alpha_at_index(index), tolerance)])


@Theorem(
    ForAll(
        [f, A],
        discontinuity_set(f, A)
        == real.iunion(Lambda(n, oscillation_set(f, A, _alpha_at_index(n)))),
    )
)
def discontinuity_set_eq_iunion_oscillation_set(l):
    """Abbott 7.6.7. The discontinuities are the union of the bad scales."""
    f, A = l.fixes()
    l.ext()
    point = l.fix()
    l.unfold(discontinuity_set, real.iunion)
    l.beta()
    l.split()
    with l:
        bad = l.intro()
        l.andE(bad)
        l.contra()
        l.have(ForAll(n, n >= 0, alpha_cont_within_at(f, A, point, _alpha_at_index(n))))
        with l:
            index = l.fix()
            l.intro()
            l.auto(by=[oscillation_set.defn(f, A, _alpha_at_index(index))])
        l.auto(by=[cont_within_at_of_alpha_cont_within_at_inv_succ(f, A, point)])
    with l:
        index, _ = l.obtain(l.intro())
        tolerance = _alpha_at_index(index)
        l.have(tolerance > 0, by=[])
        l.auto(
            by=[
                oscillation_set.defn(f, A, tolerance),
                alpha_cont_within_at_of_cont_within_at(f, A, point, tolerance),
            ]
        )
