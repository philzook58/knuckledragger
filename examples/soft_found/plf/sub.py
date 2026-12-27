"""
The simply typed lambda calculus with subtyping, after the chapter
https://softwarefoundations.cis.upenn.edu/plf-current/Sub.html
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.relation import InductiveRelation, Rule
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


T, E = smt.sort_of(Ty), smt.sort_of(Tm)
Some, None_ = smt.sort_of(Ty | None).Some, smt.sort_of(Ty | None).None_
empty = smt.K(smt.StringSort(), None_)


def put(g, x, a):
    return Store(g, x, Some(a))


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


# s <: t

sub = InductiveRelation("sub", Ty, Ty)


@sub.rule
def S_Refl(s: Ty):
    return Rule(sub(s, s))


@sub.rule
def S_Trans(s: Ty, u: Ty, t: Ty):
    return Rule(sub(s, t), premises=[sub(s, u), sub(u, t)])


@sub.rule
def S_Top(s: Ty):
    return Rule(sub(s, T.Top))


@sub.rule
def S_Arrow(s1: Ty, s2: Ty, t1: Ty, t2: Ty):
    return Rule(
        sub(T.Arrow(s1, s2), T.Arrow(t1, t2)), premises=[sub(t1, s1), sub(s2, t2)]
    )


# g |- e : t

has = InductiveRelation("has", Ctx, Tm, Ty)


@has.rule
def T_Var(g: Ctx, x: str, t: Ty):
    return Rule(has(g, E.Var(x), t), premises=[g[x] == Some(t)])


@has.rule
def T_Abs(g: Ctx, x: str, a: Ty, b: Tm, t: Ty):
    return Rule(
        has(g, E.Abs(x, a, b), T.Arrow(a, t)), premises=[has(put(g, x, a), b, t)]
    )


@has.rule
def T_App(g: Ctx, f: Tm, a: Tm, s: Ty, t: Ty):
    return Rule(
        has(g, E.App(f, a), t), premises=[has(g, f, T.Arrow(s, t)), has(g, a, s)]
    )


@has.rule
def T_Tru(g: Ctx):
    return Rule(has(g, E.Tru, T.TBool))


@has.rule
def T_Fls(g: Ctx):
    return Rule(has(g, E.Fls, T.TBool))


@has.rule
def T_Ite(g: Ctx, c: Tm, a: Tm, b: Tm, t: Ty):
    return Rule(
        has(g, E.Ite(c, a, b), t),
        premises=[has(g, c, T.TBool), has(g, a, t), has(g, b, t)],
    )


@has.rule
def T_Sub(g: Ctx, e: Tm, s: Ty, t: Ty):
    return Rule(has(g, e, t), premises=[has(g, e, s), sub(s, t)])


# e --> e1

step = InductiveRelation("step", Tm, Tm)


@step.rule
def ST_Beta(x: str, a: Ty, b: Tm, v: Tm):
    return Rule(step(E.App(E.Abs(x, a, b), v), subst(b, x, v)), premises=[value(v)])


@step.rule
def ST_App1(f: Tm, f1: Tm, a: Tm):
    return Rule(step(E.App(f, a), E.App(f1, a)), premises=[step(f, f1)])


@step.rule
def ST_App2(v: Tm, a: Tm, a1: Tm):
    return Rule(step(E.App(v, a), E.App(v, a1)), premises=[value(v), step(a, a1)])


@step.rule
def ST_IfTru(a: Tm, b: Tm):
    return Rule(step(E.Ite(E.Tru, a, b), a))


@step.rule
def ST_IfFls(a: Tm, b: Tm):
    return Rule(step(E.Ite(E.Fls, a, b), b))


@step.rule
def ST_If(c: Tm, c1: Tm, a: Tm, b: Tm):
    return Rule(step(E.Ite(c, a, b), E.Ite(c1, a, b)), premises=[step(c, c1)])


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
    with l.case(has.rules.T_Var):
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
    with l.case(has.rules.T_Abs):  # y is the variable of the lambda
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
    typed = has.intro.T_Sub(empty, v, s, a)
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
    with l.case(has.rules.T_App):
        l.fixes()
        *_, steps = l.intros()
        step.cases(l, on=steps)  # which rule can make this term step?
        with l.case(step.rules.ST_Beta):
            l.auto(by=[beta])
        with l.case(step.rules.ST_App1):
            l.auto(by=[has.intro.T_App])
        with l.case(step.rules.ST_App2):
            l.auto(by=[has.intro.T_App])
    with l.case(has.rules.T_Ite):
        l.fixes()
        *_, steps = l.intros()
        step.cases(l, on=steps)  # which rule can make this term step?
        with l.case(step.rules.ST_IfTru):
            l.auto()
        with l.case(step.rules.ST_IfFls):
            l.auto()
        with l.case(step.rules.ST_If):
            l.auto(by=[has.intro.T_Ite])
    with l.case(has.rules.T_Sub):
        l.auto(by=[has.intro.T_Sub])
    has.auto(l, by=[value_not_step, value.defn])


# A closed term is a value or has a step


@kd.Theorem(ForAll([e, t], has(empty, e, t), Or(value(e), Exists([e1], step(e, e1)))))
def progress(l):
    l.fixes()
    has.induct(l, on=l.intro())
    with l.case(has.rules.T_App):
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
            l.auto(by=[step.intro.ST_App1(f, f1, a)])
    with l.case(has.rules.T_Ite):
        c, a, b, _ = l.fixes()
        l.intros()
        l.cases(value(c), Not(value(c)))
        with l.case(value(c)):  # c is true or false
            ifs = [step.intro.ST_IfTru(a, b), step.intro.ST_IfFls(a, b)]
            l.auto(by=[canonical_bool, *ifs])
        with l.case(Not(value(c))):
            c1, _ = l.obtain(Exists([e1], step(c, e1)), by=[])
            l.auto(by=[step.intro.ST_If(c, c1, a, b)])
    has.auto(l, by=[value.defn])
