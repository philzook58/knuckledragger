"""The real completeness axiom and theorems that depend on it."""

from kdrag import Theorem, axiom
from kdrag.smt import And, Exists, ForAll, Lambda
from kdrag.real import icc, iinter, rseq, rset
from kdrag.real.rset import (
    A,
    I,
    a,
    b,
    m,
    n,
    u,
    x,
    bdd_above,
    bdd_above_neg,
    bdd_below,
    is_glb,
    is_glb_of_is_lub_neg,
    is_lub,
    is_ub,
    is_ub_of_is_lub,
    le_of_is_lub_of_is_ub,
    le_of_mem_of_is_ub,
    nested,
    nested_icc_bounds,
)

exists_is_lub_of_bdd_above = axiom(
    ForAll(A, Exists(x, A[x]), bdd_above(A), Exists(u, is_lub(A, u)))
)


@Theorem(ForAll(A, Exists(x, A[x]), bdd_below(A), Exists(u, is_glb(A, u))))
def exists_is_glb_of_bdd_below(l):
    A = l.fix()
    l.intro()
    l.intro()
    # Each `-A` builds a lambda with fresh binder names, and Z3 treats those
    # alpha-equivalent copies as distinct terms (#138). Build `-A` once so the
    # least-upper-bound step stays propositional.
    negA = -A
    l.have(bdd_above(negA), by=[bdd_above_neg(A)])
    l.have(Exists(x, negA[x]), by=[])
    h = l.have(Exists(u, is_lub(negA, u)), by=[exists_is_lub_of_bdd_above(negA)])
    lub, _ = l.obtain(h)
    l.exists(-lub)
    l.auto(by=[is_glb_of_is_lub_neg(A, -lub)])


@Theorem(
    ForAll(
        [a, b],
        ForAll([n, m], n >= 0, m >= 0, a[n] <= b[m]),
        Exists(x, ForAll(n, n >= 0, And(a[n] <= x, x <= b[n]))),
    )
)
def exists_between_seq(l):
    """Uniformly separated real sequences admit a common interpolant."""
    a, b = l.fixes()
    cross_bounds = l.intro()
    # Ignore negative indices. Every upper-sequence term bounds this range.
    lower = Lambda(x, Exists(n, n >= 0, a[n] == x))
    bounds = l.have(ForAll(m, m >= 0, is_ub(lower, b[m])))
    j = l.fix()
    l.intro()
    l.unfold(is_ub)
    l.fix()
    member = l.intro()
    k, _ = l.obtain(member)
    l.specialize(cross_bounds, k, j)
    l.auto()

    # Take the supremum of the lower sequence, bounded by b[0].
    l.have(lower[a[0]], by=[])
    l.have(Exists(x, lower[x]), by=[])
    l.specialize(bounds, 0, keep=True)
    l.have(bdd_above(lower), by=[bdd_above.defn(lower)])
    supremum = l.have(
        Exists(u, is_lub(lower, u)), by=[exists_is_lub_of_bdd_above(lower)]
    )
    s, _ = l.obtain(supremum)
    l.exists(s)
    j = l.fix()
    l.intro()
    l.specialize(bounds, j)
    # Membership gives the lower inequality; leastness gives the upper one.
    l.have(lower[a[j]], by=[])
    l.have(is_ub(lower, s), by=[is_ub_of_is_lub(lower, s)])
    l.have(a[j] <= s, by=[le_of_mem_of_is_ub(lower, a[j], s)])
    l.auto(by=[le_of_is_lub_of_is_ub(lower, s, b[j])])


@Theorem(
    ForAll([a, b], nested(I), ForAll(n, n >= 0, a[n] <= b[n]), Exists(x, iinter(I)[x]))
)
def nonempty_iinter_icc_of_nested(l):
    a, b = l.fixes()
    decreasing, ordered = l.intros()
    # Nesting separates all lower endpoints from all upper endpoints.
    cross_bounds = l.specialize(nested_icc_bounds, a, b, decreasing, ordered)
    between = l.specialize(exists_between_seq, a, b, cross_bounds)
    s, _ = l.obtain(between)
    l.exists(s)
    l.auto(by=[iinter.defn, icc.defn])


@Theorem(
    ForAll(
        rseq.a,
        rseq.is_monotone(rseq.a),
        rset.bdd_above(rseq.range_nonneg(rseq.a)),
        Exists(x, rseq.has_lim(rseq.a, x)),
    )
)
def exists_has_lim_of_monotone_of_bdd_above(l):
    a = l.fix()
    l.intros()
    values = rseq.range_nonneg(a)
    l.have(values[a[0]], by=[rseq.range_nonneg.defn(a)])
    l.have(Exists(x, values[x]), by=[])
    supremum = l.have(
        Exists(x, rset.is_lub(values, x)), by=[exists_is_lub_of_bdd_above(values)]
    )
    s, _ = l.obtain(supremum)
    l.exists(s)
    l.auto(by=[rseq.has_lim_of_monotone_of_is_lub(a, s)])
