"""
Small-step semantics of additions, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Smallstep.html
"""

from dataclasses import dataclass

import kdrag.smt as smt
from kdrag import Theorem
from kdrag.contrib.reflect2 import reflect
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


# The evidence for e --> e1: a constructor for each rule, with the evidence for its premises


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
def step(d: Step, e: Tm, e1: Tm) -> bool:
    """`d` is evidence for e --> e1"""
    match d, e, e1:
        case ST_Add(), Plus(Num(m), Num(n)), Num(k) if k == m + n:
            return True
        case ST_Plus1(d1), Plus(a, b), Plus(a1, b1) if b == b1:
            return step(d1, a, a1)
        case ST_Plus2(d1), Plus(a, b), Plus(a1, b1) if a == a1:
            return value(a) and step(d1, b, b1)
        case _:
            return False


E, D = smt.sort_of(Tm), smt.sort_of(Step)
e, e1, e2 = smt.Consts("e e1 e2", Tm)
d, d2 = smt.Consts("d d2", Step)


# A step keeps the value


@Theorem(ForAll([d], ForAll([e, e1], step(d, e, e1), evaluate(e) == evaluate(e1))))
def step_evaluate(l):
    l.induct(l.fix())
    l.auto(by=[step.defn, evaluate.defn])  # ST_Add
    l.auto(by=[step.defn, evaluate.defn])  # ST_Plus1
    l.auto(by=[step.defn, evaluate.defn])  # ST_Plus2


# A term is a value or has a step


@Theorem(ForAll([e], Or(value(e), Exists([d, e1], step(d, e, e1)))))
def strong_progress(l):
    l.induct(l.fix())
    l.auto(by=[value.defn])  # Num
    a, b = l.fixes()
    e = E.Plus(a, b)
    l.intros()
    both, only_a = And(value(a), value(b)), And(value(a), Not(value(b)))
    l.cases(both, only_a, Not(value(a)))
    # z3 does not find the evidence, so give it
    with l.case(both):
        total = E.Num(E.Num_n(a) + E.Num_n(b))
        l.auto(by=[step.defn(D.ST_Add, e, total), value.defn])
    with l.case(only_a):
        (d2, b1), _ = l.obtain(Exists([d, e1], step(d, b, e1)), by=[])
        l.auto(by=[step.defn(D.ST_Plus2(d2), e, E.Plus(a, b1))])
    with l.case(Not(value(a))):
        (d1, a1), _ = l.obtain(Exists([d, e1], step(d, a, e1)), by=[])
        l.auto(by=[step.defn(D.ST_Plus1(d1), e, E.Plus(a1, b))])


# A value has no step: no rule has one on the left


@Theorem(ForAll([d, e, e1], step(d, e, e1), Not(value(e))))
def value_not_step(l):
    l.fixes()
    l.auto(by=[step.defn, value.defn])


# There is only one step


@Theorem(
    ForAll([d], ForAll([d2, e, e1, e2], step(d, e, e1), step(d2, e, e2), e1 == e2))
)
def step_deterministic(l):
    l.induct(l.fix())
    for _ in range(3):  # a case for each rule of `d`. z3 looks at those of `d2`
        l.auto(by=[step.defn, value.defn])
