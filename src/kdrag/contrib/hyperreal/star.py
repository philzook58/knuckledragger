"""
Large sets of indices: the free ultrafilter U on ℤ (Goldblatt ch. 2).

A hyperreal is represented by a real sequence indexed by ℤ, and a statement
about hyperreals by an index predicate `P : ℤ → Bool`, Goldblatt's statement
value [φ] (§3.4). The statement holds when its index set is *large*, `U[P]`.

Goldblatt's Facts 2.5(1), 2.5(3) and 2.5(5) say what large means:

- P ∩ Q is large iff P and Q are both large;
- the complement of P is large iff P is not;
- every tail {n | n > N} is large (U is free).

No explicit U can be written down without choice. We assume that one exists
(Goldblatt Corollary 2.6.2, proved there by Zorn's lemma) and pick it with
`kernel.obtain`, as Isabelle defines `FreeUltrafilterNat` with `SOME`.
"""

import functools

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem, axiom, define, prove
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Const,
    Consts,
    Exists,
    ForAll,
    Implies,
    Int,
    IntSort,
    Lambda,
    Not,
    Or,
)
from kdrag.theories.real.rseq import eventually

IdxSet = ArraySort(IntSort(), BoolSort())
n = Int("n")
P, Q = Consts("P Q", IdxSet)
b = smt.Bool("b")
F = Const("U", ArraySort(IdxSet, BoolSort()))

is_free_ultrafilter = define(
    "is_free_ultrafilter",
    [F],
    And(
        ForAll([P, Q], F[Lambda([n], And(P[n], Q[n]))] == And(F[P], F[Q])),
        ForAll([P], F[Lambda([n], Not(P[n]))] == Not(F[P])),
        ForAll([P], eventually(P), F[P]),
    ),
)

# The only axiom of contrib.hyperreal: Goldblatt Corollary 2.6.2.
exists_free_ultrafilter = axiom(Exists([F], is_free_ultrafilter(F)))

# U is chosen from the existence statement, so proving the existence later
# (Zorn's lemma) removes the axiom without changing anything below.
(U,), _U_spec = kd.kernel.obtain(exists_free_ultrafilter.thm)
is_free_ultrafilter_U = prove(
    is_free_ultrafilter(U), by=[_U_spec, exists_free_ultrafilter]
)
_U_facts = [is_free_ultrafilter_U, is_free_ultrafilter.defn]

U_and = prove(
    ForAll([P, Q], U[Lambda([n], And(P[n], Q[n]))] == And(U[P], U[Q])), by=_U_facts
)
U_not = prove(ForAll([P], U[Lambda([n], Not(P[n]))] == Not(U[P])), by=_U_facts)
U_of_eventually = prove(ForAll([P], eventually(P), U[P]), by=_U_facts)


@Theorem(ForAll([b], U[Lambda([n], b)] == b))
def U_const(l):
    """A statement that does not depend on n is large iff it is true."""
    l.fix()
    true = Lambda([n], smt.BoolVal(True))
    # Everything is eventually true, and U[¬true] = ¬U[true].
    l.have(U[true], by=[U_of_eventually(true), eventually.defn])
    l.auto(by=[U_not(true)])


@Theorem(ForAll([P, Q], U[P], ForAll([n], P[n], Q[n]), U[Q]))
def U_mono(l):
    """Goldblatt's superset axiom (§2.3)."""
    P, Q = l.fixes()
    l.intros()
    # P ∩ Q = P, so U[P] = U[P ∩ Q] = U[P] ∧ U[Q].
    l.have(Lambda([n], And(P[n], Q[n])) == P, by=[])
    l.auto(by=[U_and(P, Q)])


@Theorem(ForAll([P, Q], U[Lambda([n], Or(P[n], Q[n]))] == Or(U[P], U[Q])))
def U_or(l):
    """Fact 2.5(3) for unions, by De Morgan."""
    P, Q = l.fixes()
    nP, nQ = Lambda([n], Not(P[n])), Lambda([n], Not(Q[n]))
    nPQ = Lambda([n], And(nP[n], nQ[n]))
    l.auto(by=[U_and(nP, nQ), U_not(P), U_not(Q), U_not(nPQ)])


@Theorem(ForAll([P, Q], U[Lambda([n], Implies(P[n], Q[n]))] == Implies(U[P], U[Q])))
def U_imp(l):
    P, Q = l.fixes()
    l.auto(by=[U_or(Lambda([n], Not(P[n])), Q), U_not(P)])


@Theorem(ForAll([P, Q], U[Lambda([n], P[n] == Q[n])] == (U[P] == U[Q])))
def U_iff(l):
    P, Q = l.fixes()
    PQ = Lambda([n], Implies(P[n], Q[n]))
    QP = Lambda([n], Implies(Q[n], P[n]))
    l.auto(by=[U_and(PQ, QP), U_imp(P, Q), U_imp(Q, P)])


@functools.cache
def choice_seq(T: smt.SortRef):
    """
    Pointwise choice for sequences of T, the step behind ∃ in Łoś's theorem.

    Returns `(pick, spec)`. For `Pn : ℤ → T → Bool`, `pick(Pn)` is a sequence
    with `spec : ∀Pn n. (∃x. Pn[n, x]) → Pn[n, pick(Pn)[n]]`, written with
    `pick` unfolded.
    """
    x = Const("x", T)
    _Pn = kd.FreshVar("Pn", ArraySort(IntSort(), T, BoolSort()))
    _n = kd.FreshVar("n", IntSort())
    (_pick,), _spec = kd.kernel.obtain(Exists([x], _Pn[_n, x]))
    spec = kd.kernel.generalize([_Pn, _n], _spec)

    def pick(Pn: smt.ArrayRef) -> smt.ArrayRef:
        return Lambda([n], smt.substitute(_pick, (_Pn, Pn), (_n, n)))

    return pick, spec
