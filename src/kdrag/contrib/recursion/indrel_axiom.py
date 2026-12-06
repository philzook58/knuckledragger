"""
Inductive relations by axiom, with the same API as `indrel.define_indrel`.

A syntactic positivity check stands in for the monotonicity proof. The fixed point
equation is a recursive `define`, and rule induction is asserted rather than proved.
"""

from typing import Any, Callable

import kdrag as kd
import kdrag.smt as smt


def positive(f: smt.FuncDeclRef, e: smt.ExprRef) -> bool:
    """
    Check that `f` occurs in `e` only through `And`, `Or`, `∀`, `∃`, the right side of `→`
    and the branches of `If`, and never inside its own arguments or any other function.
    Then `e` is monotone in `f`, provided the other symbols in `e` do not depend on `f`.
    That is not checked: a definition `g(x) := Not(f(x))` made before `f` hides a negation (#154).

    >>> x = smt.Int("x")
    >>> f = smt.Function("f", smt.IntSort(), smt.BoolSort())
    >>> positive(f, smt.Or(x == 0, smt.Exists([x], f(x))))
    True
    >>> positive(f, smt.Not(f(x)))
    False
    """
    occurs = kd.kernel.decl_occurs
    if not occurs(f, e):
        return True
    elif smt.is_app(e) and e.decl() == f:
        return not any(occurs(f, a) for a in e.children())
    elif smt.is_and(e) or smt.is_or(e):
        return all(positive(f, c) for c in e.children())
    elif smt.is_implies(e):
        return not occurs(f, e.arg(0)) and positive(f, e.arg(1))
    elif smt.is_if(e):
        c, a, b = e.children()
        return not occurs(f, c) and positive(f, a) and positive(f, b)
    elif isinstance(e, smt.QuantifierRef) and not e.is_lambda():
        return positive(f, e.body())
    else:
        return False


def define_indrel(
    name: str, xs: list[smt.ExprRef], body: Callable[[Any], smt.BoolRef]
) -> tuple[smt.FuncDeclRef, kd.kernel.Proof]:
    """
    Define `name(xs)` as the least relation `f` with `f(xs) == body(f)`, by axiom.
    `f` may occur in `body(f)` only positively (see `positive`), so the least fixed point exists.
    Registers the fixed point equation as `f.defn` and asserts rule induction,
    the same theorems that `indrel.define_indrel` proves.

    >>> x, n = smt.Ints("x n")
    >>> ev, induct = define_indrel("indrel_ev_ax", [x], lambda ev: smt.Or(x == 0, smt.Exists([n], smt.And(x == n + 2, ev(n)))))
    >>> ev.defn
    |= ForAll(x, indrel_ev_ax(x) == Or(x == 0, Exists(n, And(x == n + 2, indrel_ev_ax(n)))))
    """
    if not all(smt.is_const(x) for x in xs) or len(set(xs)) != len(xs) or not xs:
        raise ValueError("Arguments must be distinct constants", xs)
    f = smt.Function(name, *[x.sort() for x in xs], smt.BoolSort())
    # A second definition would assert a second induction axiom for the same f
    if f in kd.kernel.defns:
        raise ValueError("Redefining inductive relation", f)
    if not positive(f, body(f)):
        raise ValueError(f"{name} must occur only positively", body(f))
    f = kd.define(name, xs, body(f))  # a fixed point exists because body is monotone
    P = smt.FreshConst(
        smt.ArraySort(*[x.sort() for x in xs], smt.BoolSort()), prefix="P"
    )

    # RawForAll, as in define: ForAll would add x.assumes and relativize the axiom
    def le(a, b):
        return smt.RawForAll(xs, smt.Implies(a, b))

    induct = kd.axiom(
        smt.RawForAll(
            [P],
            smt.Implies(
                le(body(lambda *ys: smt.And(f(*ys), P(*ys))), P(*xs)),
                le(f(*xs), P(*xs)),
            ),
        ),
        by=["indrel rule induction", f],
    )
    return f, induct
