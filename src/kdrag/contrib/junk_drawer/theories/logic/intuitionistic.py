import kdrag as kd
from kdrag import NewType, QForAll, axiom, define, prove
import kdrag.smt as smt
from kdrag.smt import (
    ArraySort,
    BoolSort,
    BoolVal,
    Consts,
    DeclareSort,
    ForAll,
    Function,
    K,
    Lambda,
)
import kdrag.contrib.junk_drawer.theories.set as set_
import functools
# https://plato.stanford.edu/Entries/logic-intuitionistic/#FormSystMathMath
# https://en.wikipedia.org/wiki/Kripke_semantics#Semantics_of_intuitionistic_logic
# def modus(A : smt.BoolRef, AB : smt.BoolRef) -> kd.Proof:
#    return kd.axiom(smt.Implies(A, smt.Implies(AB, A)))

"""
A different approach. Direct axiomatization of an uninterpreted sort.
Prop = smt.DeclareSort("Prop")
A, B = smt.Consts("A B", Prop)
Implies = smt.Function("Implies", Prop, Prop, Prop)
And = smt.Function("And", Prop, Prop, Prop)
Or = smt.Function("Or", Prop, Prop, Prop)
Not = smt.Function("Not", Prop, Prop)
modus = kd.axiom(kd.QForAll([A, B], Implies(A, Implies(A, B), B)))

Another approach might be to make a datatype of intuitionistic syntax trees.

"""

World = DeclareSort("World")
w, u, v = Consts("w u v", World)
acc = Function("acc", World, World, BoolSort())
# acc0 = smt.Function("acc0", World, smt.BoolSort())
# accplus = smt.TransitiveClosure(acc0)
# acc = smt.Lambda([w,u], smt.Or(w == u, accplus(w,u)))
acc_refl = axiom(ForAll([w], acc(w, w)))
acc_trans = axiom(QForAll([w, u, v], acc(w, u), acc(u, v), acc(w, v)))

Prop = NewType("Prop", ArraySort(World, BoolSort()))
"""
A proposition is a world valuation function. Propositions become monotonically more true as we move to more accessible worlds.
Note that Prop ~ Sort(Unit)
"""


def monotone(p: smt.DatatypeRef) -> smt.BoolRef:
    """Does `p` stay true in the worlds that are accessible from one where it is true?"""
    return ForAll([w, u], acc(w, u), p.val[w], p.val[u])


def And(*ps: smt.DatatypeRef) -> smt.DatatypeRef:
    """
    w |= (A /\\ B)[e] if and only if w |= A[e] and w |= B[e]

    >>> p, q = Consts("p q", Prop)
    >>> And(p,q)
    Prop(Lambda(w, And(val(p)[w], val(q)[w])))
    """
    return Prop(Lambda([w], smt.And(*[p.val[w] for p in ps])))


def Or(*ps: smt.DatatypeRef) -> smt.DatatypeRef:
    """
    w |= (A \\/ B)[e] if and only if w |= A[e] or w |= B[e]

    >>> p, q = Consts("p q", Prop)
    >>> Or(p,q)
    Prop(Lambda(w, Or(val(p)[w], val(q)[w])))
    """
    return Prop(Lambda([w], smt.Or(*[p.val[w] for p in ps])))


def Implies(p: smt.DatatypeRef, q: smt.DatatypeRef) -> smt.DatatypeRef:
    return Prop(Lambda([w], QForAll([u], acc(w, u), smt.Implies(p.val[u], q.val[u]))))


TRUE = Prop(K(World, BoolVal(True)))
FALSE = Prop(K(World, BoolVal(False)))


def Not(p: smt.DatatypeRef) -> smt.DatatypeRef:
    return Implies(p, FALSE)


def Valid(p: smt.DatatypeRef) -> smt.BoolRef:
    return ForAll([w], p.val[w])


@functools.cache
def Sort(sort: smt.SortRef):
    """The value at a world should be a subset of the value at the worlds accessible from it."""
    return NewType(f"I_{sort}", ArraySort(World, set_.Set(sort)))


def Const(name: str, sort: smt.SortRef) -> smt.DatatypeRef:
    raise NotImplementedError


# def Exists(xs, body):

a, b, c = Consts("a b c", Prop)
and_ = define("iand", [a, b], And(a, b))
or_ = define("ior", [a, b], Or(a, b))
impl_ = define("iimpl", [a, b], Implies(a, b))
not_ = define("inot", [a], Not(a))
valid = define("valid", [a], Valid(a))

kd.notation.and_.register(Prop, and_)
kd.notation.or_.register(Prop, or_)
kd.notation.invert.register(Prop, not_)

impl_aba = prove(
    ForAll([a, b], monotone(a), monotone(b), valid(impl_(a, impl_(b, a)))),
    # unfold=1,
    by=[impl_.defn, valid.defn],
)


impl_aba = prove(
    ForAll([a, b], monotone(a), monotone(b), Valid(Implies(a, Implies(b, a))))
)
and_elim1 = prove(
    ForAll([a, b], monotone(a), monotone(b), Valid(Implies(And(a, b), a)))
)
and_elim2 = prove(
    ForAll([a, b], monotone(a), monotone(b), Valid(Implies(And(a, b), b)))
)
or_intro1 = prove(ForAll([a, b], monotone(a), monotone(b), Valid(Implies(a, Or(a, b)))))
or_intro2 = prove(ForAll([a, b], monotone(a), monotone(b), Valid(Implies(b, Or(a, b)))))
# fails dne = kd.prove(kd.QForAll([a], Valid(Implies(Not(Not(a)), a))))

# Non theorems. Raise errors. See Tests

# Mmm. Maybe this isn't enough to show a non provability?
# excluded_middle = kd.prove(
#    smt.Not(kd.QForAll([a], Valid(Or(a, Not(a))))), by=[acc_refl, acc_trans]
# )
# dne = kd.prove(kd.QForAll([a], Valid(Implies(Not(Not(a)), a))))

# Finite model property +
