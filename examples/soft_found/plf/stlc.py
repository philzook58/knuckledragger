"""
The simply typed lambda calculus, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html

This is the language. There are three ways to say that a term has a type:

- `stlc_evidence.py`: a function checks evidence, which is a datatype with a constructor for each rule.
- `stlc_exists.py`: recursion on the term. What the term does not say is under an `Exists`.
- `stlc_bidirectional.py`: some terms are checked and others synthesize their type, so it is a program.

Each file has the same in Lean next to it, like `Stlc.lean`. Check them with `lake build`.
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import ForAll, Store


type Ty = TBool | Arrow


@dataclass(frozen=True)
class TBool: ...


@dataclass(frozen=True)
class Arrow:
    dom: Ty
    cod: Ty


type Ctx = dict[str, Ty]


type Term = Var | Abs | App | Tru | Fls | Ite


@dataclass(frozen=True)
class Var:
    x: str


@dataclass(frozen=True)
class Abs:
    x: str
    t: Ty
    b: Term


@dataclass(frozen=True)
class App:
    f: Term
    a: Term


@dataclass(frozen=True)
class Tru: ...


@dataclass(frozen=True)
class Fls: ...


@dataclass(frozen=True)
class Ite:
    c: Term
    a: Term
    b: Term


@reflect
def value(e: Term) -> bool:
    match e:
        case Abs(_, _, _):
            return True
        case Tru():
            return True
        case Fls():
            return True
        case _:
            return False


@reflect
def subst(e: Term, x: str, v: Term) -> Term:
    """`e` with the closed term `v` for `x`"""
    match e:
        case Var(y):
            return v if x == y else e
        case Abs(y, t, b):
            return e if x == y else Abs(y, t, subst(b, x, v))
        case App(f, a):
            return App(subst(f, x, v), subst(a, x, v))
        case Ite(c, a, b):
            return Ite(subst(c, x, v), subst(a, x, v), subst(b, x, v))
        case _:
            return e


@reflect
def step(e: Term) -> Term | None:
    """The term after one step, or None if there is none"""
    match e:
        case App(f, a):
            if not value(f):
                f1 = step(f)
                return None if f1 is None else App(f1, a)
            if not value(a):
                a1 = step(a)
                return None if a1 is None else App(f, a1)
            match f:
                case Abs(x, _, b):
                    return subst(b, x, a)
                case _:
                    return None
        case Ite(c, a, b):
            match c:
                case Tru():
                    return a
                case Fls():
                    return b
                case _:
                    c1 = step(c)
                    return None if c1 is None else Ite(c1, a, b)
        case _:
            return None


# Contexts

T, Opt = smt.sort_of(Ty), smt.sort_of(Ty | None)
Some, None_ = Opt.Some, Opt.None_
empty = smt.K(smt.StringSort(), None_)


def put(g, x, t):
    return Store(g, x, Some(t))


t, u = smt.Consts("t u", T)
g, h = smt.Consts("g h", Ctx)
x, y = smt.Strings("x y")

incl = kd.define("incl", [g, h], ForAll([x], g[x] != None_, h[x] == g[x]))
incl_put = kd.prove(
    ForAll([g, h, x, t], incl(g, h), incl(put(g, x, t), put(h, x, t))), by=[incl.defn]
)
incl_empty = kd.prove(ForAll([h], incl(empty, h)), by=[incl.defn])
put_shadow = kd.prove(ForAll([g, x, t, u], put(put(g, x, t), x, u) == put(g, x, u)))
put_permute = kd.prove(
    ForAll([g, x, y, t, u], x != y, put(put(g, x, t), y, u) == put(put(g, y, u), x, t))
)


def induct(l, by):
    """
    Prove `ForAll([d], ForAll(vs, ...))` by induction on `d`. For each constructor, `by(d, *vs)` gives the lemmas.

    Unfolding a definition at the terms that matter is much faster than giving z3 all of it.
    """
    d = l.fix()
    l.induct(d)
    for i in range(d.sort().num_constructors()):
        c = d.sort().constructor(i)
        fields = l.fixes() if c.arity() else []
        if any(x.sort() == d.sort() for x in fields):
            l.intros()  # induction hypotheses
        vs = l.fixes()
        l.intros()
        l.auto(by=by(c(*fields), *vs))
