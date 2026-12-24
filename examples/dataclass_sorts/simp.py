"""Plain Python on dataclasses, run as Python, run in WebAssembly, and proved correct."""

from dataclasses import dataclass
from typing import Callable

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.adt import sort_of
from kdrag.contrib.reflect2 import reflect


@dataclass(frozen=True)
class Num:
    n: int


@dataclass(frozen=True)
class Var:
    name: int


@dataclass(frozen=True)
class Add:
    left: "Expr"
    right: "Expr"


@dataclass(frozen=True)
class Mul:
    left: "Expr"
    right: "Expr"


type Expr = Num | Var | Add | Mul
type Env = Callable[[int], int]


@reflect(Expr, Env, int)
def evaluate(e, env):
    match e:
        case Num(n):
            return n
        case Var(x):
            return env(x)
        case Add(a, b):
            return evaluate(a, env) + evaluate(b, env)
        case Mul(a, b):
            return evaluate(a, env) * evaluate(b, env)
        case _:
            raise ValueError(f"Unexpected term: {e}")


@reflect(Expr, Expr, Expr)
def add(a, b):
    """Add, dropping zeros."""
    match a, b:
        case Num(0), _:
            return b
        case _, Num(0):
            return a
        case Num(m), Num(n):
            return Num(m + n)
        case _:
            return Add(a, b)


@reflect(Expr, Expr)
def simp(e):
    match e:
        case Add(a, b):
            return add(simp(a), simp(b))
        case Mul(a, b):
            return Mul(simp(a), simp(b))
        case _:
            return e


e = Add(Mul(Num(3), Var(0)), Add(Num(0), Num(0)))
assert simp(e) == Mul(Num(3), Var(0))
assert simp.agrees(e) and add.agrees(Num(1), Num(2))

E = sort_of(Expr)
x, a, b = smt.Consts("x a b", E)
env = smt.Const("env", sort_of(Env))
print(evaluate.defn, add.defn, simp.defn, sep="\n")

add_ok = kd.prove(
    smt.ForAll(
        [a, b, env],
        evaluate(add(a, b), env) == evaluate(a, env) + evaluate(b, env),
    ),
    by=[add.defn, evaluate.defn],
)


@kd.Theorem(smt.ForAll(x, smt.ForAll(env, evaluate(simp(x), env) == evaluate(x, env))))
def simp_ok(l):
    x = l.fix()
    l.induct(x)
    l.auto(by=[simp.defn])
    l.auto(by=[simp.defn])
    for node, more in [(E.Add, [add_ok]), (E.Mul, [])]:
        a, b = l.fixes()
        l.intros()
        env = l.fix()
        e = node(a, b)
        l.have(evaluate(simp(a), env) == evaluate(a, env), by=[])
        l.have(evaluate(simp(b), env) == evaluate(b, env), by=[])
        # Instances, since z3 is unreliable with quantifiers beside a nonlinear product
        more = [pf(simp(a), simp(b), env) for pf in more]
        steps = [simp.defn(e), evaluate.defn(e, env), evaluate.defn(simp(e), env)]
        l.auto(by=[*steps, evaluate.defn(node(simp(a), simp(b)), env), *more])


print(simp_ok)
