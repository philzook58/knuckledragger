"""Pointwise choice for gauges and real sequences."""

import kdrag.smt as smt
from kdrag import Theorem
from kdrag.smt import ArraySort, BoolSort, Const, Exists, ForAll, Lambda, Reals
from kdrag.tactics import choose_fun
from kdrag.theories.real import R, RFun
from kdrag.theories.real.rseq import a, n

D = Const("D", RFun)
x, y = Reals("x y")

# A pointwise choice of radii is a gauge function.
P = Const("P", ArraySort(R, R, BoolSort()))
(_choice,), _choice_spec = choose_fun([P, x], Exists(y, P[x, y]))


@Theorem(ForAll(P, ForAll(x, Exists(y, P[x, y])), Exists(D, ForAll(x, P[x, D[x]]))))
def axiom_of_choice(l):
    P = l.fix()
    l.intro()
    l.exists(Lambda(x, _choice(P, x)))
    z = l.fix()
    l.auto(by=[_choice_spec(P, z)])


# Use the same pointwise choice rule for integer-indexed real sequences.
P_seq = Const("P", ArraySort(smt.IntSort(), R, BoolSort()))
(_select_term,), _select_term_spec = choose_fun([P_seq, n], Exists(y, P_seq[n, y]))


@Theorem(
    ForAll(
        P_seq,
        ForAll(n, n >= 0, Exists(y, P_seq[n, y])),
        Exists(a, ForAll(n, n >= 0, P_seq[n, a[n]])),
    )
)
def exists_seq_of_forall_exists(l):
    P = l.fix()
    available = l.intro()
    l.exists(Lambda(n, _select_term(P, n)))
    j = l.fix()
    nonneg = l.intro()
    l.specialize(available, j, nonneg)
    l.auto(by=[_select_term_spec(P, j)])
