"""
The simply typed lambda calculus with subtyping, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Sub.html
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.relation import equations, relation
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
        case d.S_Refl(), _, _:
            return s == t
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
        case d.T_Abs(d1), Abs(x, a, b), Arrow(a1, t1):
            return a == a1 and has(d1, g | {x: a}, b, t1)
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
        case d.ST_Beta(), App(Abs(x, _, b), v), _:
            return value(v) and e1 == subst(b, x, v)
        case d.ST_App1(d1), App(f, a), App(f1, a1):
            return a == a1 and step(d1, f, f1)
        case d.ST_App2(d1), App(f, a), App(f1, a1):
            return f == f1 and value(f) and step(d1, a, a1)
        case d.ST_IfTru(), Ite(Tru(), a, _), _:
            return e1 == a
        case d.ST_IfFls(), Ite(Fls(), _, b), _:
            return e1 == b
        case d.ST_If(d1), Ite(c, a, b), Ite(c1, a1, b1):
            return a == a1 and b == b1 and step(d1, c, c1)
        case _:
            return False


T, E = smt.sort_of(Ty), smt.sort_of(Tm)
s, t, a, t1, t2, u = smt.Consts("s t a t1 t2 u", Ty)
e, e1, b, v = smt.Consts("e e1 b v", Tm)
g, h = smt.Consts("g h", Ctx)
x, y = smt.Strings("x y")
p = smt.Const("p", sub.evidence)
q = smt.Const("q", has.evidence)
r = smt.Const("r", step.evidence)

Some = smt.sort_of(Ty | None).Some
empty = smt.K(smt.StringSort(), smt.sort_of(Ty | None).None_)
values = equations(value).values()
substs = equations(subst).values()


def put(g, x, a):
    return Store(g, x, Some(a))


# What is below a type


@kd.Theorem(ForAll([p], ForAll([s], Implies(sub(p, s, T.TBool), s == T.TBool))))
def sub_bool(l):
    l.induct(l.fix())
    sub.auto(l)


@kd.Theorem(
    ForAll(
        [p],
        ForAll(
            [s, t1, t2],
            Implies(
                sub(p, s, T.Arrow(t1, t2)),
                And(T.is_Arrow(s), sub(t1, T.Arrow_dom(s)), sub(T.Arrow_cod(s), t2)),
            ),
        ),
    )
)
def sub_arrow(l):
    l.induct(l.fix())
    sub.auto(l, by=[sub.holds_intro, sub.intro.S_Refl, sub.intro.S_Trans])


# The values of a type


@kd.Theorem(
    ForAll(
        [q],
        ForAll(
            [g, e],
            Implies(And(has(q, g, e, T.TBool), value(e)), Or(e == E.Tru, e == E.Fls)),
        ),
    )
)
def canonical_bool(l):
    l.induct(l.fix())
    has.auto(l, by=[sub_bool, *values])


@kd.Theorem(
    ForAll(
        [q],
        ForAll(
            [g, e, t1, t2],
            Implies(And(has(q, g, e, T.Arrow(t1, t2)), value(e)), E.is_Abs(e)),
        ),
    )
)
def canonical_arrow(l):
    l.induct(l.fix())
    has.auto(l, by=[sub_arrow, *values])


# A term keeps its type in a larger context

incl = kd.define("incl", [g, h], ForAll([x], Implies(g[x] != empty[x], h[x] == g[x])))
incl_put = kd.prove(
    ForAll([g, h, x, a], Implies(incl(g, h), incl(put(g, x, a), put(h, x, a)))),
    by=[incl.defn],
)
incl_empty = kd.prove(ForAll([h], incl(empty, h)), by=[incl.defn])


@kd.Theorem(
    ForAll(
        [q],
        ForAll([g, h, e, t], Implies(And(has(q, g, e, t), incl(g, h)), has(h, e, t))),
    )
)
def weakening(l):
    l.induct(l.fix())
    with l.case(has.T_Var):
        l.auto(by=[has.intro.T_Var, incl.defn])
    with l.case(has.T_Abs):
        l.fixes()
        l.intros()
        g, h, x, a, b, t = l.fixes()
        l.auto(by=[has.intro.T_Abs, incl_put(g, h, x, a)])
    has.auto(l, by=[sub.holds_intro])


weakening_empty = kd.prove(
    ForAll([v, t, h], Implies(has(empty, v, t), has(h, v, t))),
    by=[weakening, incl_empty, has.holds.defn],
)

# Substitution

put_shadow = kd.prove(ForAll([h, x, a, u], put(put(h, x, a), x, u) == put(h, x, u)))
put_permute = kd.prove(
    ForAll(
        [h, x, y, a, u],
        Implies(x != y, put(put(h, x, a), y, u) == put(put(h, y, u), x, a)),
    )
)


@kd.Theorem(
    ForAll(
        [x, u, v],
        Implies(
            has(empty, v, u),
            ForAll(
                [q],
                ForAll(
                    [h, e, t],
                    Implies(has(q, put(h, x, u), e, t), has(h, subst.term(e, x, v), t)),
                ),
            ),
        ),
    )
)
def substitution(l):
    x, u, v = l.fixes()
    l.intros()
    l.induct(l.fix())
    with l.case(has.T_Abs):  # y is the variable of the lambda
        l.fixes()
        l.intros()
        h, y, a, b, t = l.fixes()
        l.intros()
        l.cases(y == x)
        l.auto(by=[has.intro.T_Abs, has.holds_intro, *substs, put_shadow(h, x, u, a)])
        l.auto(by=[has.intro.T_Abs, *substs, put_permute(h, x, y, u, a)])
    has.auto(l, by=[*substs, weakening_empty, sub.holds_intro])


# A step keeps the type


@kd.Theorem(
    ForAll(
        [q],
        ForAll(
            [g, x, a, b, t1, t2],
            Implies(
                has(q, g, E.Abs(x, a, b), T.Arrow(t1, t2)),
                And(sub(t1, a), has(put(g, x, a), b, t2)),
            ),
        ),
    )
)
def abs_inversion(l):
    l.induct(l.fix())
    by = [sub.intro.S_Refl, sub.intro.S_Trans, has.intro.T_Sub, sub_arrow]
    has.auto(l, by=[*by, has.holds_intro, sub.holds_intro])


@kd.Theorem(
    ForAll(
        [x, a, b, v, s, t],
        Implies(
            And(has(empty, E.Abs(x, a, b), T.Arrow(s, t)), has(empty, v, s)),
            has(empty, subst.term(b, x, v), t),
        ),
    )
)
def beta(l):
    x, a, b, v, s, t = l.fixes()
    l.auto(by=[abs_inversion, has.intro.T_Sub, substitution(x, a, v), has.holds.defn])


@kd.Theorem(ForAll([r], ForAll([e, e1], Implies(step(r, e, e1), Not(value(e))))))
def value_not_step(l):
    l.induct(l.fix())
    step.auto(l, by=values)


@kd.Theorem(
    ForAll(
        [q],
        ForAll(
            [r, e, e1, t],
            Implies(And(has(q, empty, e, t), step(r, e, e1)), has(empty, e1, t)),
        ),
    )
)
def preservation(l):
    l.induct(l.fix())
    with l.case(has.T_App):
        s, *_ = l.fixes()
        l.intros()
        r, *vs = l.fixes()
        l.generalize(*vs)
        l.induct(r)
        with l.case(step.ST_Beta):
            l.auto(by=[beta, has.holds_intro])
        with l.case(step.ST_App1):  # f a --> f1 a
            l.fixes()
            l.intros()
            t, f, a, f1 = l.fixes()
            l.auto(by=[has.intro.T_App(s, empty, t, f1, a), has.holds_intro])
        with l.case(step.ST_App2):  # f a --> f a1
            l.fixes()
            l.intros()
            t, f, a, a1 = l.fixes()
            l.auto(by=[has.intro.T_App(s, empty, t, f, a1), has.holds_intro])
        step.auto(l)  # the other steps are not of an App
    with l.case(has.T_Ite):
        l.fixes()
        l.intros()
        r, *vs = l.fixes()
        l.generalize(*vs)
        l.induct(r)
        step.auto(l, by=[has.intro.T_Ite, has.holds_intro])
    with l.case(has.T_Sub):
        l.auto(by=[has.intro.T_Sub, sub.holds_intro])
    has.auto(l, by=[value_not_step, *values, step.holds_intro])


# A closed term is a value or has a step

can_step = kd.define("can_step", [e], Exists([e1], step(e, e1)))


def can(rule):
    """A rule of `step`, for `can_step`"""
    vs, body = kd.utils.open_binder_unhygienic(rule.thm)
    prem, concl = body.children() if smt.is_implies(body) else (True, body)
    l = kd.Lemma(ForAll(vs, Implies(prem, can_step(concl.arg(0)))))
    new = l.fixes()
    l.auto(by=[rule(*new), can_step.defn(smt.substitute(concl.arg(0), *zip(vs, new)))])
    return l.qed()


@kd.Theorem(
    ForAll([q], ForAll([e, t], Implies(has(q, empty, e, t), Or(value(e), can_step(e)))))
)
def progress(l):
    l.induct(l.fix())
    with l.case(has.T_App):
        rules = [step.intro.ST_Beta, step.intro.ST_App1, step.intro.ST_App2]
        l.auto(by=[canonical_arrow, can_step.defn, *values, *map(can, rules)])
    with l.case(has.T_Ite):
        rules = [step.intro.ST_IfTru, step.intro.ST_IfFls, step.intro.ST_If]
        l.auto(by=[canonical_bool, can_step.defn, *values, *map(can, rules)])
    has.auto(l, by=values)
