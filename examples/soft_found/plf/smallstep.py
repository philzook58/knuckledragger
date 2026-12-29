"""
Small-step semantics of additions, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Smallstep.html
The same in Lean is in `Smallstep.lean`.
"""

from dataclasses import dataclass

import kdrag.smt as smt
from kdrag import Theorem
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import And, Exists, ForAll, Not, Or


type Tm = Num | Plus


@dataclass(frozen=True)
class Num:
    n: int


@dataclass(frozen=True)
class Plus:
    a: Tm
    b: Tm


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


# Every rule is about smaller terms, so this is an ordinary recursive function


@reflect
def step(e: Tm, e1: Tm) -> bool:
    """e --> e1"""
    match e, e1:
        case Plus(Num(m), Num(n)), Num(k):
            return k == m + n
        case Plus(a, b), Plus(a1, b1):
            left = step(a, a1) and b == b1
            right = value(a) and a == a1 and step(b, b1)
            return left or right
        case _:
            return False


E = smt.sort_of(Tm)
e, e1, e2 = smt.Consts("e e1 e2", Tm)


# A step keeps the value


@Theorem(ForAll([e], ForAll([e1], step(e, e1), evaluate(e) == evaluate(e1))))
def step_evaluate(l):
    l.induct(l.fix())
    l.auto(by=[step.defn, evaluate.defn])  # Num
    l.auto(by=[step.defn, evaluate.defn])  # Plus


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
        total = E.Num(E.Num_n(a) + E.Num_n(b))
        l.auto(by=[step.defn(e, total), value.defn])
    with l.case(only_a):
        b1, _ = l.obtain(Exists([e1], step(b, e1)), by=[])
        l.auto(by=[step.defn(e, E.Plus(a, b1))])
    with l.case(Not(value(a))):
        a1, _ = l.obtain(Exists([e1], step(a, e1)), by=[])
        l.auto(by=[step.defn(e, E.Plus(a1, b))])


# A value has no step


@Theorem(ForAll([e, e1], step(e, e1), Not(value(e))))
def value_not_step(l):
    l.fixes()
    l.auto(by=[step.defn, value.defn])


# There is only one step


@Theorem(ForAll([e], ForAll([e1, e2], step(e, e1), step(e, e2), e1 == e2)))
def step_deterministic(l):
    l.induct(l.fix())
    l.auto(by=[step.defn])  # Num
    l.auto(by=[step.defn, value.defn, value_not_step])  # Plus
