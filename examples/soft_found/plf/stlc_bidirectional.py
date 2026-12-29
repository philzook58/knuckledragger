"""
Typing as a program, with the discipline of McBride: introductions are checked against a type, and
eliminations synthesize theirs. `Ann` makes the first into the second, and `Emb` the second into the first.

An argument is checked against the type that the function synthesizes, so nothing has to be guessed.

Knuckledragger has no mutual datatypes, so `Moded` has both kinds of terms. One in the wrong place has no
type. Checking and synthesizing are one function, since it has no mutual recursion either.
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import ForAll, Or

from .stlc import (
    Arrow,
    Ctx,
    TBool,
    Ty,
    empty,
    incl,
    incl_empty,
    incl_put,
    induct,
    put,
    put_permute,
    put_shadow,
)

# Introductions, and `Ite`


@dataclass(frozen=True)
class Lam:
    x: str
    b: "Moded"


@dataclass(frozen=True)
class Tru:
    pass


@dataclass(frozen=True)
class Fls:
    pass


@dataclass(frozen=True)
class Ite:
    c: "Moded"
    a: "Moded"
    b: "Moded"


@dataclass(frozen=True)
class Emb:
    e: "Moded"


# Variables and eliminations


@dataclass(frozen=True)
class Var:
    x: str


@dataclass(frozen=True)
class App:
    f: "Moded"
    a: "Moded"


@dataclass(frozen=True)
class Ann:
    e: "Moded"
    t: Ty


type Moded = Lam | Tru | Fls | Ite | Emb | Var | App | Ann


@reflect
def ty(e: Moded, g: Ctx, want: Ty | None) -> Ty | None:
    """The type of `e`: check it against `want`, or synthesize it if that is None"""
    if want is None:
        match e:
            case Var(x):
                return g.get(x)
            case App(f, a):
                match ty(f, g, None):
                    case None:
                        return None
                    case Arrow(s, t):
                        return None if ty(a, g, s) is None else t
                    case _:
                        return None
            case Ann(e1, t):
                return ty(e1, g, t)
            case _:
                return None
    match e, want:
        case Lam(x, b), Arrow(s, t):
            return None if ty(b, g | {x: s}, t) is None else want
        case Tru(), TBool():
            return want
        case Fls(), TBool():
            return want
        case Ite(c, a, b), _:
            if ty(c, g, TBool()) is None or ty(a, g, want) is None:
                return None
            return ty(b, g, want)
        case Emb(s), _:
            return want if ty(s, g, None) == want else None
        case _:
            return None


@reflect
def value(e: Moded) -> bool:
    match e:
        case Lam(_, _):
            return True
        case Tru():
            return True
        case Fls():
            return True
        case Ann(v, _):
            return value(v)
        case _:
            return False


@reflect
def subst(e: Moded, x: str, s: Moded) -> Moded:
    """`e` with the closed term `s`, which synthesizes its type, for `x`"""
    match e:
        case Var(y):
            return s if x == y else e
        case Lam(y, b):
            return e if x == y else Lam(y, subst(b, x, s))
        case App(f, a):
            return App(subst(f, x, s), subst(a, x, s))
        case Ite(c, a, b):
            return Ite(subst(c, x, s), subst(a, x, s), subst(b, x, s))
        case Emb(e1):
            return Emb(subst(e1, x, s))
        case Ann(e1, t):
            return Ann(subst(e1, x, s), t)
        case _:
            return e


@reflect
def step(e: Moded) -> Moded | None:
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
                case Ann(Lam(x, b), Arrow(s, t)):
                    return Ann(subst(b, x, Ann(a, s)), t)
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
        case Ann(e1, t):
            e2 = step(e1)
            return None if e2 is None else Ann(e2, t)
        case Emb(s):
            match s:
                case Ann(v, _):
                    if value(v):
                        return v
                case _:
                    pass
            s1 = step(s)
            return None if s1 is None else Emb(s1)
        case _:
            return None


# (lambda x. x : bool -> bool) true
_id = Ann(Lam("x", Emb(Var("x"))), Arrow(TBool(), TBool()))
assert ty(App(_id, Tru()), {}, None) == TBool()
assert ty(App(_id, _id), {}, None) is None

T, E = smt.sort_of(Ty), smt.sort_of(Moded)
Opt, OptTerm = smt.sort_of(Ty | None), smt.sort_of(Moded | None)
Some, None_ = Opt.Some, Opt.None_
t, u = smt.Consts("t u", Ty)
want = smt.Const("want", Ty | None)
e, v = smt.Consts("e v", Moded)
g, h = smt.Consts("g h", Ctx)
x = smt.String("x")


# A term that is checked has the type that it is checked against


@Theorem(
    ForAll(
        [e], ForAll([g, t], ty(e, g, Some(t)) != None_, ty(e, g, Some(t)) == Some(t))
    )
)
def checked(l):
    induct(l, lambda e, g, t: [ty.defn(e, g, Some(t))])


# A term keeps its type in a larger context


@Theorem(
    ForAll(
        [e],
        ForAll(
            [g, h, want],
            ty(e, g, want) != None_,
            incl(g, h),
            ty(e, h, want) == ty(e, g, want),
        ),
    )
)
def weakening(l):
    contexts = [incl.defn, incl_put]
    induct(
        l, lambda e, g, h, want: [ty.defn(e, g, want), ty.defn(e, h, want), *contexts]
    )


weakening_empty = kd.prove(
    ForAll(
        [e, h, want], ty(e, empty, want) != None_, ty(e, h, want) == ty(e, empty, want)
    ),
    by=[weakening, incl_empty],
)


# Substitution


@Theorem(
    ForAll(
        [e],
        ForAll(
            [g, x, u, v, want],
            ty(v, empty, None_) == Some(u),
            ty(e, put(g, x, u), want) != None_,
            ty(subst(e, x, v), g, want) == ty(e, put(g, x, u), want),
        ),
    )
)
def substitution(l):
    def by(e, g, x, u, v, want):
        return [
            ty.defn(e, put(g, x, u), want),
            ty.defn(subst(e, x, v), g, want),
            subst.defn(e, x, v),
            weakening_empty(v, g, None_),
            put_shadow,
            put_permute,
        ]

    induct(l, by)


# A step keeps the type


@Theorem(
    ForAll(
        [e],
        ForAll(
            [want],
            ty(e, empty, want) != None_,
            step(e) != OptTerm.None_,
            ty(OptTerm.val(step(e)), empty, want) == ty(e, empty, want),
        ),
    )
)
def preservation(l):
    def by(e, want):
        e1 = OptTerm.val(step(e))
        by = [step.defn(e), ty.defn(e, empty, want), ty.defn(e1, empty, want), checked]
        if e.decl() == E.App:  # the function may be a lambda with a type
            f, a = e.children()
            lam, t = E.Ann_e(f), E.Ann_t(f)
            v = E.Ann(a, T.Arrow_dom(t))
            by += [ty.defn(f, empty, None_), ty.defn(lam, empty, Some(t))]
            by += [ty.defn(v, empty, None_), substitution]
        if e.decl() == E.Emb:  # a value with a type loses it
            by += [ty.defn(E.Emb_e(e), empty, None_)]
        return by

    induct(l, by)


# A closed term with a type is a value or has a step


@Theorem(
    ForAll(
        [e],
        ForAll(
            [want], ty(e, empty, want) != None_, Or(value(e), step(e) != OptTerm.None_)
        ),
    )
)
def progress(l):
    def by(e, want):
        by = [step.defn(e), value.defn(e), ty.defn(e, empty, want)]
        if e.decl() == E.App:  # a value that is a function is a lambda with a type
            f = E.App_f(e)
            lam, t = E.Ann_e(f), E.Ann_t(f)
            by += [value.defn(f), ty.defn(f, empty, None_)]
            by += [value.defn(lam), ty.defn(lam, empty, Some(t))]
        if e.decl() == E.Emb:  # a value that synthesizes has a type on it
            s = E.Emb_e(e)
            by += [value.defn(s), ty.defn(s, empty, None_)]
        if e.decl() == E.Ite:  # a value that is a boolean is true or false
            c = E.Ite_c(e)
            by += [value.defn(c), ty.defn(c, empty, Some(T.TBool))]
        return by

    induct(l, by)
