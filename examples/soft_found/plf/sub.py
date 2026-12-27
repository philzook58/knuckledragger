"""
The simply typed lambda calculus with subtyping, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Sub.html
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.relation import relation
from kdrag.smt import And, Exists, ForAll, Implies, Not, Or, Store


# Types
@dataclass(frozen=True)
class TBool: ...


@dataclass(frozen=True)
class Top: ...


@dataclass(frozen=True)
class Arrow:
    dom: "Ty"
    cod: "Ty"


type Ty = TBool | Top | Arrow


# Terms
@dataclass(frozen=True)
class Var:
    x: str


@dataclass(frozen=True)
class App:
    f: "Tm"
    a: "Tm"


@dataclass(frozen=True)
class Abs:
    x: str
    ty: Ty
    body: "Tm"


@dataclass(frozen=True)
class Tru: ...


@dataclass(frozen=True)
class Fls: ...


@dataclass(frozen=True)
class Ite:
    c: "Tm"
    t: "Tm"
    e: "Tm"


type Tm = Var | App | Abs | Tru | Fls | Ite
type Ctx = dict[str, Ty]


@relation
def sub(d, s: Ty, t: Ty) -> bool:
    """s <: t"""
    match d, s, t:
        case d.S_Refl(), _, _ if s == t:
            return True
        case d.S_Trans(u, d1, d2), _, _:
            return sub(d1, s, u) and sub(d2, u, t)
        case d.S_Top(), _, Top():
            return True
        case d.S_Arrow(d1, d2), Arrow(s1, s2), Arrow(t1, t2):
            return sub(d1, t1, s1) and sub(d2, s2, t2)
        case _:
            return False


@relation
def has(d, g: Ctx, e: Tm, t: Ty) -> bool:
    """g |- e : t"""
    match d, e, t:
        case d.T_Var(), Var(x), _:
            return g.get(x) == t
        case d.T_Abs(d1), Abs(x, a, b), Arrow(a1, t1) if a == a1:
            return has(d1, g | {x: a}, b, t1)
        case d.T_App(s, d1, d2), App(f, a), _:
            return has(d1, g, f, Arrow(s, t)) and has(d2, g, a, s)
        case d.T_Tru(), Tru(), TBool():
            return True
        case d.T_Fls(), Fls(), TBool():
            return True
        case d.T_Ite(d1, d2, d3), Ite(c, a, b), _:
            return has(d1, g, c, TBool()) and has(d2, g, a, t) and has(d3, g, b, t)
        case d.T_Sub(s, d1, d2), _, _:
            return has(d1, g, e, s) and sub(d2, s, t)
        case _:
            return False


@reflect
def value(e: Tm) -> bool:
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
def subst(e: Tm, x: str, v: Tm) -> Tm:
    """e with the closed term v for x"""
    match e:
        case Var(y):
            return v if x == y else e
        case Abs(y, a, b):
            return e if x == y else Abs(y, a, subst(b, x, v))
        case App(f, a):
            return App(subst(f, x, v), subst(a, x, v))
        case Tru():
            return e
        case Fls():
            return e
        case Ite(c, t, f):
            return Ite(subst(c, x, v), subst(t, x, v), subst(f, x, v))


@relation
def step(d, e: Tm, e1: Tm) -> bool:
    """e --> e1"""
    match d, e, e1:
        case d.ST_Beta(), App(Abs(x, _, b), v), _ if e1 == subst(b, x, v):
            return value(v)
        case d.ST_App1(d1), App(f, a), App(f1, a1) if a == a1:
            return step(d1, f, f1)
        case d.ST_App2(d1), App(f, a), App(f1, a1) if f == f1:
            return value(f) and step(d1, a, a1)
        case d.ST_IfTru(), Ite(Tru(), a, _), _ if e1 == a:
            return True
        case d.ST_IfFls(), Ite(Fls(), _, b), _ if e1 == b:
            return True
        case d.ST_If(d1), Ite(c, a, b), Ite(c1, a1, b1) if (a, b) == (a1, b1):
            return step(d1, c, c1)
        case _:
            return False


T, E = smt.sort_of(Ty), smt.sort_of(Tm)
Some, None_ = smt.sort_of(Ty | None).Some, smt.sort_of(Ty | None).None_
empty = smt.K(smt.StringSort(), None_)


def put(g, x, a):
    return Store(g, x, Some(a))


s, t, a, t1, t2, u = smt.Consts("s t a t1 t2 u", Ty)
e, e1, b, v = smt.Consts("e e1 b v", Tm)
g, h = smt.Consts("g h", Ctx)
x, y = smt.Strings("x y")

# What is below a type


@kd.Theorem(ForAll([s], sub(s, T.TBool), s == T.TBool))
def sub_bool(l):
    l.fix()
    sub.induct(l, on=l.intro())
    sub.auto(l)


@kd.Theorem(
    ForAll(
        [s, t1, t2],
        sub(s, T.Arrow(t1, t2)),
        Exists([a, u], s == T.Arrow(a, u), sub(t1, a), sub(u, t2)),
    )
)
def sub_arrow(l):
    _, t1, t2 = l.fixes()
    sub.induct(l, on=l.intro(), generalizing=[t1, t2])
    sub.auto(l, by=[sub.intro.S_Trans])


# The values of a type


@kd.Theorem(ForAll([g, e], has(g, e, T.TBool), value(e), Or(e == E.Tru, e == E.Fls)))
def canonical_bool(l):
    l.fixes()
    h, _ = l.intros()
    has.induct(l, on=h)
    has.auto(l, by=[sub_bool, value.defn])


@kd.Theorem(ForAll([g, e, t1, t2], has(g, e, T.Arrow(t1, t2)), value(e), E.is_Abs(e)))
def canonical_arrow(l):
    *_, t1, t2 = l.fixes()
    h, _ = l.intros()
    has.induct(l, on=h, generalizing=[t1, t2])
    has.auto(l, by=[sub_arrow, value.defn])


# A term keeps its type in a larger context

incl = kd.define("incl", [g, h], ForAll([x], g[x] != None_, h[x] == g[x]))
incl_put = kd.prove(
    ForAll([g, h, x, a], incl(g, h), incl(put(g, x, a), put(h, x, a))), by=[incl.defn]
)
incl_empty = kd.prove(ForAll([h], incl(empty, h)), by=[incl.defn])


@kd.Theorem(ForAll([g, h, e, t], has(g, e, t), incl(g, h), has(h, e, t)))
def weakening(l):
    _, h, _, _ = l.fixes()
    typed, _ = l.intros()
    has.induct(l, on=typed, generalizing=[h])
    with l.case(has.T_Var):
        l.auto(by=[has.intro.T_Var, incl.defn])
    has.auto(l, by=[incl_put])


weakening_empty = kd.prove(
    ForAll([v, t, h], has(empty, v, t), has(h, v, t)), by=[weakening, incl_empty]
)

# Substitution


def subst_eq(c):
    """`subst` of the constructor `c`. Unlike `subst.defn`, this does not unfold it on a variable"""
    args = [smt.Const(f"e{i}", c.domain(i)) for i in range(c.arity())]
    thm = subst.defn(c(*args), x, v).thm
    return kd.prove(
        ForAll([*args, x, v], thm.arg(0) == smt.simplify(thm.arg(1))), by=[subst.defn]
    )


subst_eqs = [subst_eq(E.constructor(i)) for i in range(E.num_constructors())]
put_shadow = kd.prove(ForAll([h, x, a, u], put(put(h, x, a), x, u) == put(h, x, u)))
put_permute = kd.prove(
    ForAll([h, x, y, a, u], x != y, put(put(h, x, a), y, u) == put(put(h, y, u), x, a))
)


@kd.Theorem(
    ForAll(
        [x, u, v, h, e, t],
        has(empty, v, u),
        has(put(h, x, u), e, t),
        has(h, subst(e, x, v), t),
    )
)
def substitution(l):
    x, u, _, h, _, _ = l.fixes()
    _, typed = l.intros()
    has.induct(l, on=typed, generalizing=[h])
    with l.case(has.T_Abs):  # y is the variable of the lambda
        y, a, _, _, h = l.fixes()
        l.intros()
        l.cases(y == x)
        l.auto(by=[has.intro.T_Abs, *subst_eqs, put_shadow(h, x, u, a)])
        l.auto(by=[has.intro.T_Abs, *subst_eqs, put_permute(h, x, y, u, a)])
    has.auto(l, by=[*subst_eqs, weakening_empty])


# A step keeps the type


@kd.Theorem(
    ForAll(
        [g, x, a, b, t1, t2],
        has(g, E.Abs(x, a, b), T.Arrow(t1, t2)),
        And(sub(t1, a), has(put(g, x, a), b, t2)),
    )
)
def abs_inversion(l):
    *_, t1, t2 = l.fixes()
    has.induct(l, on=l.intro(), generalizing=[t1, t2])
    has.auto(l, by=[sub.intro.S_Refl, sub.intro.S_Trans, sub_arrow])


@kd.Theorem(
    ForAll(
        [x, a, b, v, s, t],
        has(empty, E.Abs(x, a, b), T.Arrow(s, t)),
        has(empty, v, s),
        has(empty, subst(b, x, v), t),
    )
)
def beta(l):
    x, a, b, v, s, t = l.fixes()
    l.intros()
    typed = has.intro.T_Sub(empty, v, a, s)
    l.auto(by=[abs_inversion, typed, substitution(x, a, v, empty, b, t)])


@kd.Theorem(ForAll([e, e1], step(e, e1), Not(value(e))))
def value_not_step(l):
    l.fixes()
    step.cases(l, on=l.intro())
    step.auto(l, by=[value.defn])


@kd.Theorem(ForAll([e, e1, t], has(empty, e, t), step(e, e1), has(empty, e1, t)))
def preservation(l):
    _, e1, _ = l.fixes()
    typed, _ = l.intros()
    has.induct(l, on=typed, generalizing=[e1])
    with l.case(has.T_App):
        l.fixes()
        *_, steps = l.intros()
        step.cases(l, on=steps)  # which rule can make this term step?
        with l.case(step.ST_Beta):
            l.auto(by=[beta])
        with l.case(step.ST_App1):
            l.auto(by=[has.intro.T_App])
        with l.case(step.ST_App2):
            l.auto(by=[has.intro.T_App])
    with l.case(has.T_Ite):
        l.fixes()
        *_, steps = l.intros()
        step.cases(l, on=steps)  # which rule can make this term step?
        with l.case(step.ST_IfTru):
            l.auto()
        with l.case(step.ST_IfFls):
            l.auto()
        with l.case(step.ST_If):
            l.auto(by=[has.intro.T_Ite])
    with l.case(has.T_Sub):
        l.auto(by=[has.intro.T_Sub])
    has.auto(l, by=[value_not_step, value.defn])


# A closed term is a value or has a step


@kd.Theorem(ForAll([e, t], has(empty, e, t), Or(value(e), Exists([e1], step(e, e1)))))
def progress(l):
    l.fixes()
    has.induct(l, on=l.intro())
    with l.case(has.T_App):
        f, a, _, _ = l.fixes()
        l.intros()
        both, only_f = And(value(f), value(a)), And(value(f), Not(value(a)))
        l.cases(both, only_f, Not(value(f)))
        with l.case(both):  # f is a lambda
            l.auto(by=[canonical_arrow, step.intro.ST_Beta])
        with l.case(only_f):
            a1, _ = l.obtain(Exists([e1], step(a, e1)), by=[])
            l.auto(by=[step.intro.ST_App2(f, a, a1)])
        with l.case(Not(value(f))):
            f1, _ = l.obtain(Exists([e1], step(f, e1)), by=[])
            l.auto(by=[step.intro.ST_App1(f, a, f1)])
    with l.case(has.T_Ite):
        c, a, b, _ = l.fixes()
        l.intros()
        l.cases(value(c), Not(value(c)))
        with l.case(value(c)):  # c is true or false
            ifs = [step.intro.ST_IfTru(a, b), step.intro.ST_IfFls(a, b)]
            l.auto(by=[canonical_bool, *ifs])
        with l.case(Not(value(c))):
            c1, _ = l.obtain(Exists([e1], step(c, e1)), by=[])
            l.auto(by=[step.intro.ST_If(c, a, b, c1)])
    has.auto(l, by=[value.defn])
