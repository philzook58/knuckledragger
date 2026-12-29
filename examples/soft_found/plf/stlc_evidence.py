"""
Typing as a function that checks evidence, a datatype with a constructor for each rule.

A theorem that gives new evidence is a program that computes it, and a proof that the result is right.
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import ForAll, Or

from .stlc import (
    Abs,
    App,
    Arrow,
    Ctx,
    Fls,
    Ite,
    TBool,
    Term,
    Tru,
    Ty,
    Var,
    empty,
    incl,
    incl_empty,
    incl_put,
    induct,
    put,
    put_permute,
    put_shadow,
    step,
    subst,
    value,
)


@dataclass(frozen=True)
class T_Var:
    pass


@dataclass(frozen=True)
class T_Abs:
    d1: "Has"


@dataclass(frozen=True)
class T_App:
    s: Ty
    d1: "Has"
    d2: "Has"


@dataclass(frozen=True)
class T_Tru:
    pass


@dataclass(frozen=True)
class T_Fls:
    pass


@dataclass(frozen=True)
class T_Ite:
    d1: "Has"
    d2: "Has"
    d3: "Has"


type Has = T_Var | T_Abs | T_App | T_Tru | T_Fls | T_Ite


@reflect
def has(d: Has, g: Ctx, e: Term, t: Ty) -> bool:
    """`d` is evidence for g |- e : t"""
    match d, e, t:
        case T_Var(), Var(x), _:
            return g.get(x) == t
        case T_Abs(d1), Abs(x, s, b), Arrow(s1, t1) if s == s1:
            return has(d1, g | {x: s}, b, t1)
        case T_App(s, d1, d2), App(f, a), _:
            return has(d1, g, f, Arrow(s, t)) and has(d2, g, a, s)
        case T_Tru(), Tru(), TBool():
            return True
        case T_Fls(), Fls(), TBool():
            return True
        case T_Ite(d1, d2, d3), Ite(c, a, b), _:
            return has(d1, g, c, TBool()) and has(d2, g, a, t) and has(d3, g, b, t)
        case _:
            return False


# (lambda x: bool. x) true
_e = App(Abs("x", TBool(), Var("x")), Tru())
assert has(T_App(TBool(), T_Abs(T_Var()), T_Tru()), {}, _e, TBool())

T, D, E = smt.sort_of(Ty), smt.sort_of(Has), smt.sort_of(Term)
d, dv = smt.Consts("d dv", Has)
e, v = smt.Consts("e v", Term)
t, u = smt.Consts("t u", Ty)
g, h = smt.Consts("g h", Ctx)
x = smt.String("x")


# The same evidence holds in a larger context


@Theorem(
    ForAll([d], ForAll([g, h, e, t], has(d, g, e, t), incl(g, h), has(d, h, e, t)))
)
def weakening(l):
    contexts = [incl.defn, incl_put]
    induct(
        l, lambda d, g, h, e, t: [has.defn(d, g, e, t), has.defn(d, h, e, t), *contexts]
    )


weakening_empty = kd.prove(
    ForAll([d, h, e, t], has(d, empty, e, t), has(d, h, e, t)),
    by=[weakening, incl_empty],
)

# Substitution


@reflect
def subst_has(d: Has, e: Term, x: str, dv: Has) -> Has:
    """Evidence for the type of `subst(e, x, v)`, from that for `e` and `v`"""
    match d, e:
        case T_Var(), Var(y):
            return dv if x == y else d
        case T_Abs(d1), Abs(y, _, b):
            return d if x == y else T_Abs(subst_has(d1, b, x, dv))
        case T_App(s, d1, d2), App(f, a):
            return T_App(s, subst_has(d1, f, x, dv), subst_has(d2, a, x, dv))
        case T_Ite(d1, d2, d3), Ite(c, a, b):
            return T_Ite(
                subst_has(d1, c, x, dv),
                subst_has(d2, a, x, dv),
                subst_has(d3, b, x, dv),
            )
        case _:
            return d


@Theorem(
    ForAll(
        [d],
        ForAll(
            [dv, g, x, u, e, v, t],
            has(dv, empty, v, u),
            has(d, put(g, x, u), e, t),
            has(subst_has(d, e, x, dv), g, subst(e, x, v), t),
        ),
    )
)
def substitution(l):
    def by(d, dv, g, x, u, e, v, t):
        d1, e1 = subst_has(d, e, x, dv), subst(e, x, v)
        return [
            has.defn(d, put(g, x, u), e, t),
            has.defn(d1, g, e1, t),
            subst.defn(e, x, v),
            subst_has.defn(d, e, x, dv),
            weakening_empty(dv, g, v, u),
            put_shadow,
            put_permute,
        ]

    induct(l, by)


# A step keeps the type


@reflect
def step_has(d: Has, e: Term) -> Has:
    """Evidence for the type of `step(e)`, from that for `e`"""
    match d, e:
        case T_App(s, d1, d2), App(f, a):
            if not value(f):
                return T_App(s, step_has(d1, f), d2)
            if not value(a):
                return T_App(s, d1, step_has(d2, a))
            match d1, f:
                case T_Abs(d3), Abs(x, _, b):
                    return subst_has(d3, b, x, d2)
                case _:
                    return d
        case T_Ite(d1, d2, d3), Ite(c, _, _):
            match c:
                case Tru():
                    return d2
                case Fls():
                    return d3
                case _:
                    return T_Ite(step_has(d1, c), d2, d3)
        case _:
            return d


OptTerm = smt.sort_of(Term | None)


@Theorem(
    ForAll(
        [d],
        ForAll(
            [e, t],
            has(d, empty, e, t),
            step(e) != OptTerm.None_,
            has(step_has(d, e), empty, OptTerm.val(step(e)), t),
        ),
    )
)
def preservation(l):
    def by(d, e, t):
        d1, e1 = step_has(d, e), OptTerm.val(step(e))
        by = [has.defn(d, empty, e, t), has.defn(d1, empty, e1, t)]
        by += [step.defn(e), step_has.defn(d, e)]
        if d.decl() == D.T_App:  # the function may be a lambda
            _, d1, _ = d.children()
            f, s = E.App_f(e), D.T_App_s(d)
            by += [has.defn(d1, empty, f, T.Arrow(s, t)), substitution]
        return by

    induct(l, by)


# A closed term with a type is a value or has a step


@Theorem(
    ForAll(
        [d],
        ForAll([e, t], has(d, empty, e, t), Or(value(e), step(e) != OptTerm.None_)),
    )
)
def progress(l):
    def by(d, e, t):
        by = [has.defn(d, empty, e, t), step.defn(e), value.defn(e)]
        if d.decl() == D.T_App:  # a value that is a function is a lambda
            d1, f, s = D.T_App_d1(d), E.App_f(e), D.T_App_s(d)
            by += [has.defn(d1, empty, f, T.Arrow(s, t)), value.defn(f)]
        if d.decl() == D.T_Ite:  # a value that is a boolean is true or false
            d1, c = D.T_Ite_d1(d), E.Ite_c(e)
            by += [has.defn(d1, empty, c, T.TBool), value.defn(c)]
        return by

    induct(l, by)
