import kdrag as kd
from kdrag import (
    Enum,
    Inductive,
    InductiveRel,
    Lemma,
    QExists,
    cond,
    define,
    prove,
)
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Const,
    Consts,
    DeclareSort,
    Exists,
    ForAll,
    Function,
    If,
    Int,
    IntSort,
    Ints,
    Lambda,
    SeqSort,
)
from kdrag.int import even

n = Int("n")
div2 = Function("div2", IntSort(), IntSort())
div2 = define(
    "div2", [n], cond((n < 0, 0), (n == 0, 0), (n == 1, 0), default=div2(n - 2) + 1)
)

collatz_f = define("collatz_f", [n], If(even(n), div2(n), 3 * n + 1))
collatz_f2 = define("collatz_f2", [n], If(n % 2 == 0, n / 2, 3 * n + 1))

# TODO: There isn't much point here without a termination checker

from kdrag import Theorem

n, m, k = Ints("n m k")
le = define("le", [n, m], QExists([k], k >= 0, n + k == m))

# kd.prove(kd.QExists([k], k >= 0, n + k == m) == (n <= m))


@Theorem(ForAll([n, m], le(n, m) == (n <= m)))
def le_equiv(l):
    n, m = l.fixes()
    l.unfold(le)
    l.split()

    l.auto()

    l.intro()
    l.exists(m - n)
    l.auto()


S = define("S", [n], 1 + n)

le_n = prove(ForAll([n], le(n, n)), by=le_equiv)
le_S = prove(ForAll([n, m], le(n, m), le(n, 1 + m)), by=le_equiv)
le_S1 = prove(ForAll([n, m], n != m, le(n, m - 1), le(n, m)), by=le_equiv)
le_S2 = prove(ForAll([n, m], le(n, m), le(n, S(m))), by=[S.defn, le_equiv])
# But is this cheating? I'm using
l = Lemma(le(3, 5))
l.auto(by=le_equiv)
le_3_5 = l.qed()

l = Lemma(le(3, 5))
for i in range(2):
    l.apply(le_S1)
    l.split()
    l.auto()
l.simp(unfold=False)
l.apply(le_n)
l.qed()

l = Lemma(le(3, S(S(3))))
l.apply(le_S2)
l.apply(le_S2)
l.apply(le_n)
le_3_5 = l.qed()

# from kdrag.all import *
trans_ev = Inductive("trans_ev")
trans_ev.declare("t_step")
trans_ev.declare("t_trans", ("left", trans_ev), ("right", trans_ev), ("y", IntSort()))
trans_ev = trans_ev.create()

RSort = ArraySort(IntSort(), IntSort(), BoolSort())
ev = Const("ev", trans_ev)
R = Const("R", RSort)
clos_trans = Function("clos_trans", trans_ev, RSort, RSort)
R[(n, m)]
close_trans = define(
    "clos_trans",
    [ev, R],
    Lambda(
        [n, m],
        cond(
            (ev.is_t_step, R[(n, m)]),
            (
                ev.is_t_trans,
                clos_trans(ev.left, R)(n, ev.y) & clos_trans(ev.right, R)(ev.y, m),
            ),
        ),
    ),
)
# awful currying. maybe put that built in to __call__
# or at least fix ArraySort __call__

# z3 actually has a built in transitive closure

Person = Enum("Person", "Sage Cleo Ridley Moss")
p, q = Consts("p q", Person)
parent_of = define(
    "parent_of",
    [p, q],
    kd.notation.conde(
        (p == Person.Sage, q == Person.Cleo),
        (p == Person.Cleo, q == Person.Ridley),
        (p == Person.Ridley, q == Person.Moss),
    ),
)

# ancestor_of

import kdrag as kd
import kdrag.contrib.junk_drawer.theories.seq as seq

# We can use an uninterpreted sort.


def Perm3(X):
    IntSeq = SeqSort(X)

    s1, s2 = Consts("s1 s2", IntSeq)
    Perm3 = InductiveRel("Perm3_0", s1, s2)
    Perm3.declare(
        "perm3_swap12", pred=And(s1[0] == s2[1], s1[1] == s2[0], s1[2] == s2[2])
    )
    Perm3.declare(
        "perm3_swap23", pred=And(s1[0] == s2[0], s1[1] == s2[2], s1[2] == s2[1])
    )
    Perm3.declare(
        "perm3_trans",
        ("ev1", Perm3),
        ("ev2", Perm3),
        ("y", IntSeq),
        pred=lambda ev1, ev2, y: ev1.rel(s1, y) & ev2.rel(y, s2),
    )
    Perm3 = Perm3.create()
    Perm3.rel.defn

    ev = Const("ev", Perm3)

    x1, x2, x3 = Consts("x1 x2 x3", X)
    l = Lemma(Exists([ev], ev.rel(seq.seq(x1, x2, x3), seq.seq(x2, x3, x1))))
    l.exists(
        Perm3.perm3_trans(Perm3.perm3_swap12, Perm3.perm3_swap23, seq.seq(x2, x1, x3))
    )
    l.qed(by=[Perm3.rel.defn])


X = DeclareSort("X")
Perm3(X)

IntSeq = SeqSort(IntSort())

s1, s2 = Consts("s1 s2", IntSeq)
Perm3 = InductiveRel("Perm3", s1, s2)
Perm3.declare("perm3_swap12", pred=And(s1[0] == s2[1], s1[1] == s2[0], s1[2] == s2[2]))
Perm3.declare("perm3_swap23", pred=And(s1[0] == s2[0], s1[1] == s2[2], s1[2] == s2[1]))
Perm3.declare(
    "perm3_trans",
    ("ev1", Perm3),
    ("ev2", Perm3),
    ("y", IntSeq),
    pred=lambda ev1, ev2, y: ev1.rel(s1, y) & ev2.rel(y, s2),
)
Perm3 = Perm3.create()
Perm3.rel.defn

ev = Const("ev", Perm3)

l = Lemma(Exists([ev], ev.rel(seq.seq(1, 2, 3), seq.seq(2, 3, 1))))
l.exists(Perm3.perm3_trans(Perm3.perm3_swap12, Perm3.perm3_swap23, seq.seq(2, 1, 3)))
# l.auto(by=Perm3.rel.defn)
# l.lemmas
l.qed(by=[Perm3.rel.defn])

# TODO: I need to implement unification to repliace their proof.

# l.qed(by=Perm3.rel.defn)
# l.unfold(Perm3.rel)
# l.simp()
# l.split()
#
# l.unfold(Perm3.rel)
# l.simp()
# l.auto()
#
# l.auto(by=Perm3.rel.defn)
# l.qed()

# l.auto(by=Perm3.rel.defn)
