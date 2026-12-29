"""
Small-step semantics of additions, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Smallstep.html
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.relation import Relation
from kdrag.smt import And, Exists, ForAll, Not, Or


@dataclass(frozen=True)
class Num:
    n: int


@dataclass(frozen=True)
class Plus:
    a: "Tm"
    b: "Tm"


type Tm = Num | Plus


@reflect
def value(e: Tm) -> bool:
    match e:
        case Num(_):
            return True
        case Plus(_, _):
            return False


@reflect
def evaluate(e: Tm) -> int:
    match e:
        case Num(n):
            return n
        case Plus(a, b):
            return evaluate(a) + evaluate(b)


# The rules of e --> e1. Each has the evidence of its premises


@dataclass(frozen=True)
class ST_Add:
    pass


@dataclass(frozen=True)
class ST_Plus1:
    d1: "Step"


@dataclass(frozen=True)
class ST_Plus2:
    d1: "Step"


type Step = ST_Add | ST_Plus1 | ST_Plus2


@reflect
def check_step(d: Step, e: Tm, e1: Tm) -> bool:
    match d, e, e1:
        case ST_Add(), Plus(Num(m), Num(n)), Num(k) if k == m + n:
            return True
        case ST_Plus1(d1), Plus(a, b), Plus(a1, b1) if b == b1:
            return check_step(d1, a, a1)
        case ST_Plus2(d1), Plus(a, b), Plus(a1, b1) if a == a1:
            return value(a) and check_step(d1, b, b1)
        case _:
            return False


step = Relation("step", check_step)

E = smt.sort_of(Tm)
e, e1, e2 = smt.Consts("e e1 e2", Tm)
d = smt.Const("d", Step)


# A step keeps the value


@Theorem(
    ForAll([d], ForAll([e, e1], check_step(d, e, e1), evaluate(e) == evaluate(e1)))
)
def step_evaluate(l):
    l.induct(l.fix())
    l.auto(by=[check_step.defn, evaluate.defn])  # ST_Add
    l.auto(by=[check_step.defn, evaluate.defn])  # ST_Plus1
    l.auto(by=[check_step.defn, evaluate.defn])  # ST_Plus2


# A term is a value or has a step


@Theorem(ForAll([e], Or(value(e), Exists([e1], step(e, e1)))))
def strong_progress(l):
    l.induct(l.fix())
    l.auto(by=[value.defn])  # Num
    a, b = l.fixes()
    e = E.Plus(a, b)
    l.intros()
    both, only_a = And(value(a), value(b)), And(value(a), Not(value(b)))
    l.cases(both, only_a, Not(value(a)))
    with l.case(both):
        l.auto(by=[step.intro.ST_Add(e, E.Num(E.Num_n(a) + E.Num_n(b))), value.defn])
    with l.case(only_a):
        b1, _ = l.obtain(Exists([e1], step(b, e1)), by=[])
        l.auto(by=[step.intro.ST_Plus2(e, E.Plus(a, b1))])
    with l.case(Not(value(a))):
        a1, _ = l.obtain(Exists([e1], step(a, e1)), by=[])
        l.auto(by=[step.intro.ST_Plus1(e, E.Plus(a1, b))])


# A value has no step: no rule has one on the left


@Theorem(ForAll([e, e1], step(e, e1), Not(value(e))))
def value_not_step(l):
    l.fixes()
    l.auto(by=[step.defn, check_step.defn, value.defn])


# There is only one step


@Theorem(ForAll([d], ForAll([e, e1, e2], check_step(d, e, e1), step(e, e2), e1 == e2)))
def step_deterministic(l):
    l.induct(l.fix())
    defns = [step.defn, step.of_check, check_step.defn, value.defn]
    for _ in range(
        3
    ):  # one for each rule of the first step. z3 looks at those of the second
        l.auto(by=[*defns, value_not_step])
