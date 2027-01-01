"""
Typing by recursion on the term, without evidence.

A rule may need a type that is not in the term, like that of an argument. It is under an `Exists`.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem
from kdrag.smt import And, Exists, ForAll, Or

from .stlc import (
    Ctx,
    Term,
    Ty,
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

T, E = smt.sort_of(Ty), smt.sort_of(Term)
Opt, OptTerm = smt.sort_of(Ty | None), smt.sort_of(Term | None)
s, t, u = smt.Consts("s t u", Ty)
a, b, c, e, f, v = smt.Consts("a b c e f v", Term)
g, h = smt.Consts("g h", Ctx)
x = smt.String("x")


def in_abs(g, e):
    """The context of the body of a lambda"""
    return put(g, E.Abs_x(e), E.Abs_t(e))


# g |- e : t

has = smt.Function("has", Ctx, Term, Ty, bool)
has = kd.define(
    "has",
    [g, e, t],
    kd.cond(
        (E.is_Var(e), g[E.Var_x(e)] == Opt.Some(t)),
        (
            E.is_Abs(e),
            And(
                T.is_Arrow(t),
                T.Arrow_dom(t) == E.Abs_t(e),
                has(in_abs(g, e), E.Abs_b(e), T.Arrow_cod(t)),
            ),
        ),
        (
            E.is_App(e),
            Exists([s], And(has(g, E.App_f(e), T.Arrow(s, t)), has(g, E.App_a(e), s))),
        ),
        (
            E.is_Ite(e),
            And(
                has(g, E.Ite_c(e), T.TBool),
                has(g, E.Ite_a(e), t),
                has(g, E.Ite_b(e), t),
            ),
        ),
        default=t == T.TBool,  # Tru and Fls
    ),
    decreases=e,
)


# The rules of the book

T_Var = kd.prove(
    ForAll([g, x, t], g[x] == Opt.Some(t), has(g, E.Var(x), t)), by=[has.defn]
)
T_Abs = kd.prove(
    ForAll(
        [g, x, s, b, t],
        has(put(g, x, s), b, t),
        has(g, E.Abs(x, s, b), T.Arrow(s, t)),
    ),
    by=[has.defn],
)
T_App = kd.prove(
    ForAll(
        [g, f, a, s, t],
        has(g, f, T.Arrow(s, t)),
        has(g, a, s),
        has(g, E.App(f, a), t),
    ),
    by=[has.defn],
)
T_Tru = kd.prove(ForAll([g], has(g, E.Tru, T.TBool)), by=[has.defn])
T_Fls = kd.prove(ForAll([g], has(g, E.Fls, T.TBool)), by=[has.defn])
T_Ite = kd.prove(
    ForAll(
        [g, c, a, b, t],
        has(g, c, T.TBool),
        has(g, a, t),
        has(g, b, t),
        has(g, E.Ite(c, a, b), t),
    ),
    by=[has.defn],
)


# A term keeps its type in a larger context


@Theorem(ForAll([e], ForAll([g, h, t], has(g, e, t), incl(g, h), has(h, e, t))))
def weakening(l):
    contexts = [incl.defn, incl_put]
    induct(l, lambda e, g, h, t: [has.defn(g, e, t), has.defn(h, e, t), *contexts])


weakening_empty = kd.prove(
    ForAll([e, h, t], has(empty, e, t), has(h, e, t)), by=[weakening, incl_empty]
)


# Substitution


@Theorem(
    ForAll(
        [e],
        ForAll(
            [g, x, u, v, t],
            has(empty, v, u),
            has(put(g, x, u), e, t),
            has(g, subst(e, x, v), t),
        ),
    )
)
def substitution(l):
    def by(e, g, x, u, v, t):
        return [
            has.defn(put(g, x, u), e, t),
            has.defn(g, subst(e, x, v), t),
            subst.defn(e, x, v),
            weakening_empty(v, g, u),
            put_shadow,
            put_permute,
        ]

    induct(l, by)


# A step keeps the type


@Theorem(
    ForAll(
        [e],
        ForAll(
            [t],
            has(empty, e, t),
            step(e) != OptTerm.None_,
            has(empty, OptTerm.val(step(e)), t),
        ),
    )
)
def preservation(l):
    def by(e, t):
        e1 = OptTerm.val(step(e))
        by = [step.defn(e), has.defn(empty, e, t), has.defn(empty, e1, t)]
        if e.decl() == E.App:  # the function may be a lambda
            by += [has.defn, substitution]
        return by

    induct(l, by)


# A closed term with a type is a value or has a step


@Theorem(
    ForAll([e], ForAll([t], has(empty, e, t), Or(value(e), step(e) != OptTerm.None_)))
)
def progress(l):
    def by(e, t):
        by = [step.defn(e), value.defn(e), has.defn(empty, e, t)]
        if e.decl() == E.App:  # a value that is a function is a lambda
            by += [value.defn(E.App_f(e)), has.defn]
        if e.decl() == E.Ite:  # a value that is a boolean is true or false
            c = E.Ite_c(e)
            by += [value.defn(c), has.defn(empty, c, T.TBool)]
        return by

    induct(l, by)
