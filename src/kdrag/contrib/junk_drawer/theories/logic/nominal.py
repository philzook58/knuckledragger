import kdrag as kd
from kdrag import QImplies
from kdrag.smt import Consts, DeclareSort, ForAll, If, Implies

Atom = DeclareSort("Atom")
a, b, c, x = Consts("a b c x", Atom)
A, B, C, X = Consts("A B C X", Atom)

# fresh is a # x
fresh = kd.notation.SortDispatch("fresh")
fresh.define([x, a], a != x)

not_fresh_idem = ForAll(A, ~fresh(A, A)).by(unfold=1)
disjoint_fresh = ForAll([A, X], Implies(A != X, fresh(X, A))).by(unfold=1)

# swap is (a b) . x
swap = kd.notation.SortDispatch("swap")
swap.define([x, a, b], If(x == a, b, If(x == b, a, x)))


swap_id = ForAll([X, A], swap(X, A, A) == X).by(unfold=1)

equivariant = ForAll(
    [X, A, B], QImplies(fresh(X, A), fresh(X, B), swap(X, A, B) == X)
).by(unfold=1)


def test():
    """
    >>> True
    True
    """
