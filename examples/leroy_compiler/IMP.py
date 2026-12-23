import kdrag as kd
from kdrag import Inductive, Lemma, define, prove, simp
import kdrag.smt as smt
from kdrag.smt import (
    ArraySort,
    BoolSort,
    Const,
    Consts,
    ForAll,
    Function,
    IntSort,
    IntVal,
    Lambda,
    Or,
    StringSort,
    StringVal,
)
import functools

ident = StringSort()
x = Const("x", ident)

Z = IntSort()
n = Const("n", Z)

Aexp = Inductive("Aexp")
Aexp.declare("CONST", ("val", IntSort()))
Aexp.declare("VAR", ("name", ident))
Aexp.declare("PLUS", ("plus1", Aexp), ("plus2", Aexp))
Aexp.declare("MINUS", ("minus1", Aexp), ("minus2", Aexp))
Aexp = Aexp.create()

a, a1, a2 = Consts("a a1 a2", Aexp)
kd.notation.add.register(Aexp, Aexp.PLUS)
kd.notation.sub.register(Aexp, Aexp.MINUS)

Store = ArraySort(ident, Z)
s = Const("s", Store)

aeval = Function("aeval", Store, Aexp, IntSort())
aeval = define(
    "aeval",
    [s, a],
    a.match_(
        (Aexp.CONST(n), n),
        (Aexp.VAR(x), s[x]),
        (Aexp.PLUS(a1, a2), aeval(s, a1) + aeval(s, a2)),
        (Aexp.MINUS(a1, a2), aeval(s, a1) - aeval(s, a2)),
    ),
    decreases=a,
)
aeval.defn

xvar = Aexp.VAR(StringVal("x"))
simp(aeval(Lambda([x], IntVal(2)), xvar + (xvar - Aexp.CONST(IntVal(1)))))

xvar = Aexp.VAR(StringVal("x"))
simp(Lambda([s], aeval(s, xvar + (Aexp.CONST(IntVal(10)) - Aexp.CONST(IntVal(1))))))

from kdrag import Theorem


@Theorem(ForAll([s, x], aeval(s, Aexp.VAR(x) + Aexp.CONST(1)) > aeval(s, Aexp.VAR(x))))
def aeval_add_one(l):
    l.fixes()
    l.unfold()
    l.unfold()


free_in_aexp = Function("free_in_aexp", ident, Aexp, BoolSort())
y = Const("y", ident)
free_in_aexp = define(
    "free_in_aexp",
    [x, a],
    a.match_(
        (Aexp.CONST(n), False),
        (Aexp.VAR(y), y == x),
        (Aexp.PLUS(a1, a2), free_in_aexp(x, a1) | free_in_aexp(x, a2)),
        (Aexp.MINUS(a1, a2), free_in_aexp(x, a1) | free_in_aexp(x, a2)),
    ),
    decreases=a,
)
free_in_aexp.defn

print(a2.sort())
prove(
    ForAll(
        [x, a1, a2],
        Or(free_in_aexp(x, a1), free_in_aexp(x, a2))
        == free_in_aexp(x, Aexp.PLUS(a1, a2)),
    ),
    by=[free_in_aexp.defn],
)

s1, s2 = Consts("s1 s2", Store)
l = Lemma(
    ForAll(
        [s1, s2, a],
        ForAll([x], free_in_aexp(x, a), s1[x] == s2[x]),
        aeval(s1, a) == aeval(s2, a),
    )
)
_s1, _s2, _a = l.fixes()
l.induct(_a)

l.fix()
l.intro()
l.simp(unfold=True)
l.auto()

_name = l.fix()
l.intro()
l.simp(unfold=True)
# l.unfold(at=0)
l.have(free_in_aexp(_name, Aexp.VAR(_name)), by=free_in_aexp.defn)
l.auto()

_plus1, _plus2 = l.fixes()
l.intro()
l.intro()
l.unfold()
# l.simp(unfold=False)
l.simp()

# # TODO: Induction lemmas should quantify everything at once.
# _plus2 = l.fix()
# l.intro()
# _plus1 = l.fix()
# l.intro()
# l.intro()
# l.unfold()
# l.simp()
# l.have(smt.Or(free_in_aexp(_name, _plus1), free_in_aexp(_name, _plus2)) ==
#                    free_in_aexp(_name, Aexp.PLUS(_plus1, _plus2)), by=[free_in_aexp.defn])
# l.newgoal(smt.And(aeval(_s1, _plus1) == aeval(_s2, _plus1),
#              aeval(_s1, _plus2) == aeval(_s2, _plus2)))
# l.split()
# #l.apply(1)

Bexp = Inductive("Bexp")
Bexp.declare("TRUE")
Bexp.declare("FALSE")
Bexp.declare("EQ", ("eq1", Aexp), ("eq2", Aexp))
Bexp.declare("LESSEQUAL", ("le1", Aexp), ("le2", Aexp))
Bexp.declare("NOT", ("not1", Bexp))
Bexp.declare("AND", ("and1", Bexp), ("and2", Bexp))
Bexp = Bexp.create()

kd.notation.and_.register(Bexp, Bexp.AND)
kd.notation.invert.register(Bexp, Bexp.NOT)
kd.notation.le.register(Aexp, Bexp.LESSEQUAL)

b, b1, b2 = Consts("b b1 b2", Bexp)
beval = Function("beval", Store, Bexp, BoolSort())
beval = define(
    "beval",
    [s, b],
    b.match_(
        (Bexp.TRUE, True),
        (Bexp.FALSE, False),
        (Bexp.EQ(a1, a2), aeval(s, a1) == aeval(s, a2)),
        (Bexp.LESSEQUAL(a1, a2), aeval(s, a1) <= aeval(s, a2)),
        (Bexp.NOT(b1), ~beval(s, b1)),
        (Bexp.AND(b1, b2), beval(s, b1) & beval(s, b2)),
    ),
    decreases=b,
)
beval.defn


def NOTEQUAL(a1, a2):
    return ~Bexp.EQ(a1, a2)


def GREATEREQUAL(a1, a2):
    return Bexp.LESSEQUAL(a2, a1)


def GREATER(a1, a2):
    return ~Bexp.LESSEQUAL(a1, a2)


def LESS(a1, a2):
    return GREATER(a2, a1)


def OR(b1, b2):
    return ~Bexp.AND(~b1, ~b2)


beval_OR = prove(
    ForAll([s, b1, b2], beval(s, OR(b1, b2)) == (beval(s, b1) | beval(s, b2))),
    by=[beval.defn],
)
beval_OR

Com = Inductive("Com")
Com.declare("SKIP")
Com.declare("ASSIGN", ("name", ident), ("value", Aexp))
Com.declare("SEQ", ("com1", Com), ("com2", Com))
Com.declare("IFTHENELSE", ("if0", Bexp), ("then", Com), ("else", Com))
Com.declare("WHILE", ("while0", Bexp), ("body", Com))
Com = Com.create()

c, c1, c2 = Consts("c c1 c2", Com)


def prog(*cmds):
    if len(cmds) == 0:
        return Com.SKIP()
    return functools.reduce(Com.SEQ, cmds)


def VAR(x):
    x = smt._py2expr(x)
    return Aexp.VAR(x)


def ASSIGN(x, e):
    x = smt._py2expr(x)
    return Com.ASSIGN(x, e)


Euclidean_division = prog(
    ASSIGN("r", VAR("a")),
    ASSIGN("q", Aexp.CONST(0)),
    Com.WHILE(
        VAR("b") <= VAR("r"),
        prog(ASSIGN("r", VAR("r") - VAR("b")), ASSIGN("q", VAR("q") + Aexp.CONST(1))),
    ),
)
