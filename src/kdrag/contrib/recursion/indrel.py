"""
Inductive relations as least fixed points.

`define_indrel` defines the relation with plain `define` as the intersection of all
predicates closed under its rules, then proves the fixed point equation and rule
induction from that definition (Knaster–Tarski). With `axiom=True` it asserts them instead.
"""

from typing import Any, Callable, Sequence

import kdrag as kd
import kdrag.smt as smt


def define_indrel(
    name: str,
    xs: list[smt.ExprRef],
    body: Callable[[Any], smt.BoolRef],
    by: Sequence[kd.kernel.Proof] = (),
    axiom: bool = False,
) -> tuple[smt.FuncDeclRef, kd.kernel.Proof]:
    """
    Define `name(xs)` as the least relation `f` with `f(xs) == body(f)`, without new axioms.
    `body` takes the relation and may only call it, so that it applies to `f` and to predicates.
    `f` is defined with `define` as the intersection of all `P` closed under `body`.
    z3 proves `body` monotone (`by` gives hints), and then the fixed point equation,
    which is registered as `f.defn`.
    Returns `f` and its rule induction principle, which, like Rocq's, gives both `f` and `P`
    at recursive premises: if `body(f ∧ P)` implies `P`, then `f` implies `P`.
    `axiom=True` asserts the equation and rule induction after the monotonicity proof,
    which is about ten times faster. The proof shows they hold of the least fixed point.

    >>> x, n = smt.Ints("x n")
    >>> ev, induct = define_indrel("ev", [x], lambda ev: smt.Or(x == 0, smt.Exists([n], smt.And(x == n + 2, ev(n)))))
    >>> ev.defn
    |= ForAll(x, ev(x) == Or(x == 0, Exists(n, And(x == n + 2, ev(n)))))
    >>> induct
    |= ForAll(P!...,
           Implies(ForAll(x,
                          Implies(Or(x == 0,
                                     Exists(n,
                                        And(x == n + 2,
                                        And(ev(n), P!...[n])))),
                                  P!...[x])),
                   ForAll(x, Implies(ev(x), P!...[x]))))
    """
    if not all(smt.is_const(x) for x in xs) or len(set(xs)) != len(xs) or not xs:
        raise ValueError("Arguments must be distinct constants", xs)
    rel = smt.ArraySort(*[x.sort() for x in xs], smt.BoolSort())
    P, Q = smt.FreshConst(rel, prefix="P"), smt.FreshConst(rel, prefix="Q")

    # RawForAll, as in define: ForAll would add x.assumes and relativize the statements
    def le(a, b):
        return smt.RawForAll(xs, smt.Implies(a, b))

    try:
        mono = kd.prove(
            smt.RawForAll(
                [P],
                smt.RawForAll(
                    [Q], smt.Implies(le(P(*xs), Q(*xs)), le(body(P), body(Q)))
                ),
            ),
            by=by,
        )
    except (kd.kernel.LemmaError, TimeoutError) as e:
        raise ValueError(f"Could not prove that {name} occurs monotonically") from e
    if axiom:
        f = smt.Function(name, *[x.sort() for x in xs], smt.BoolSort())
        if f in kd.kernel.defns:  # a second induction axiom for f could be unsound
            raise ValueError("Redefining inductive relation", f)

        def on_array(Q):  # body of an array, as in the monotonicity proof
            return kd.rewrite.beta(body(smt.Lambda(xs, Q(*xs))))

        f = kd.define(name, xs, on_array(f))
        fP = on_array(lambda *ys: smt.And(f(*ys), P(*ys)))
        induct = kd.axiom(
            smt.RawForAll([P], smt.Implies(le(fP, P(*xs)), le(f(*xs), P(*xs)))),
            by=["indrel rule induction", mono],
        )
        return f, induct
    f = kd.define(
        name, xs, smt.RawForAll([P], smt.Implies(le(body(P), P(*xs)), P(*xs)))
    )
    # f is below every closed P: instantiate the definition of f at P
    l = kd.Lemma(
        smt.RawForAll([P], smt.Implies(le(body(P), P(*xs)), le(f(*xs), P(*xs))))
    )
    P0 = l.fix()
    l.intro()
    l.fixes()
    l.unfold(f, at=l.intro())
    l.specialize(l.top_goal().ctx[-1], P0)
    l.auto()
    least = l.qed()
    # Knaster–Tarski. body(f) <= f, because body(f) <= body(P) <= P for every closed P
    fa = smt.Lambda(xs, f(*xs))
    l = kd.Lemma(le(body(f), f(*xs)))
    l.fixes()
    l.intro()
    l.unfold(f)
    P0 = l.fix()
    l.intro()
    l.auto(by=[least(P0), mono(fa)(P0)])
    intro = l.qed()
    # f <= body(f), because body(f) is closed: body(body(f)) <= body(f) by mono and intro
    fb = smt.Lambda(xs, body(f))
    elim = kd.prove(le(f(*xs), body(f)), by=[least(fb), mono(fb)(fa), intro])
    l = kd.Lemma(smt.RawForAll(xs, smt.Eq(f(*xs), body(f))))
    ys = l.fixes()
    l.auto(by=[intro(*ys), elim(*ys)])
    kd.kernel.register_definition(kd.kernel.make_unfolding(l.qed()))
    # Rule induction. f ∧ P is closed when body(f ∧ P) <= P, since body(f ∧ P) <= body(f) <= f
    l = kd.Lemma(
        smt.RawForAll(
            [P],
            smt.Implies(
                le(body(lambda *ys: smt.And(f(*ys), P(*ys))), P(*xs)),
                le(f(*xs), P(*xs)),
            ),
        )
    )
    P0 = l.fix()
    l.intro()

    def fP0(*ys):
        return smt.And(f(*ys), P0(*ys))

    sub = kd.prove(le(body(fP0), body(f)), by=by)  # monotone at f ∧ P0 <= f
    # f ∧ P0 is closed, instantiated at fixed points: body may offer z3 no triggers
    c = kd.Lemma(smt.Implies(le(body(fP0), P0(*xs)), le(body(fP0), fP0(*xs))))
    hyp = c.intro()
    ys = c.fixes()
    c.intro()
    c.specialize(hyp, *ys)
    c.auto(by=[sub(*ys), intro(*ys)])
    l.auto(by=[least(smt.Lambda(xs, fP0(*xs))), c.qed()])
    return f, l.qed()
