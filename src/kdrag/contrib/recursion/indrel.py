"""
Inductive relations as least fixed points, without new axioms.

Knaster–Tarski is proved once per signature, about an opaque monotone rule operator
`R(P, xs)` on relations `P`: `lfp(R)`, the intersection of all relations closed under `R`,
is a fixed point and satisfies rule induction. `define_indrel` instantiates those theorems
at the rules, so the only proof about the rules themselves is that they are monotone.
"""

from typing import Any, Callable, Sequence

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.recursion import _beta, _exact, _modus

_cache: dict[tuple[str, ...], tuple] = {}


def knaster_tarski(sorts: Sequence[smt.SortRef]):
    """
    `lfp` for relations on `sorts`, with fixed point and rule induction theorems about
    any relation `F` that is pointwise `lfp(R)`.
    """
    key = tuple(s.sexpr() for s in sorts)
    if key in _cache:
        return _cache[key]
    rel = smt.ArraySort(*sorts, smt.BoolSort())
    xs = [smt.FreshConst(s, prefix="x") for s in sorts]
    R = smt.FreshConst(smt.ArraySort(rel, *sorts, smt.BoolSort()), prefix="R")
    F, P, Q = [smt.FreshConst(rel, prefix=p) for p in "FPQ"]

    def le(a, b):  # a ⊆ b, for relations or functions from xs
        return smt.RawForAll(xs, smt.Implies(a(*xs), b(*xs)))

    def rules(R, P):  # R(P, -)
        return lambda *ys: R(P, *ys)

    def mono(R):
        return smt.RawForAll(
            [P, Q], smt.Implies(le(P, Q), le(rules(R, P), rules(R, Q)))
        )

    def is_lfp(R, F):  # F is pointwise lfp(R)
        return smt.RawForAll(xs, F(*xs) == lfp(R)(*xs))

    lfp = kd.define(
        f"lfp[{', '.join(key)}]",
        [R],
        smt.Lambda(xs, smt.RawForAll([P], smt.Implies(le(rules(R, P), P), P(*xs)))),
    )
    # lfp(R) is below every closed P
    l = kd.Lemma(smt.RawForAll([R, P], smt.Implies(le(rules(R, P), P), le(lfp(R), P))))
    _, P0 = l.fixes()
    l.intro()
    l.fixes()
    l.unfold(lfp, at=l.intro())
    l.specialize(l.top_goal().ctx[-1], P0)
    l.auto()
    least = l.qed()
    # lfp(R) is closed: R(lfp) ⊆ R(P) ⊆ P for every closed P
    l = kd.Lemma(smt.RawForAll([R], smt.Implies(mono(R), le(rules(R, lfp(R)), lfp(R)))))
    R0 = l.fix()
    mono_R = l.intro()
    l.fixes()
    l.intro()
    l.unfold(lfp)
    P0 = l.fix()
    l.intro()
    l.specialize(mono_R, lfp(R0), P0)
    l.auto(by=[least(R0, P0)])
    closed = l.qed()
    # The fixed point: R(lfp) is closed too, so lfp ⊆ R(lfp)
    l = kd.Lemma(
        smt.RawForAll(
            [R, F],
            smt.Implies(
                mono(R),
                smt.Implies(is_lfp(R, F), smt.RawForAll(xs, F(*xs) == R(F, *xs))),
            ),
        )
    )
    R0, F0 = l.fixes()
    mono_R = l.intro()
    l.intro()
    l.have(smt.Eq(F0, lfp(R0)), by=[])
    _modus(l, closed(R0))
    R_lfp = smt.Lambda(xs, R0(lfp(R0), *xs))
    l.specialize(mono_R, R_lfp, lfp(R0))
    l.auto(by=[least(R0, R_lfp)])
    fixpoint = l.qed()
    # Rule induction: F ∧ P is closed when R(F ∧ P) ⊆ P, as R(F ∧ P) ⊆ R(F) ⊆ F
    FP = smt.Lambda(xs, smt.And(F(*xs), P(*xs)))
    l = kd.Lemma(
        smt.RawForAll(
            [R, F],
            smt.Implies(
                mono(R),
                smt.Implies(
                    is_lfp(R, F),
                    smt.RawForAll([P], smt.Implies(le(rules(R, FP), P), le(F, P))),
                ),
            ),
        )
    )
    R0, F0 = l.fixes()
    mono_R = l.intro()
    l.intro()
    l.have(smt.Eq(F0, lfp(R0)), by=[])
    P0 = l.fix()
    l.intro()
    FP0 = smt.substitute(FP, (F, F0), (P, P0))
    _modus(l, closed(R0))
    l.specialize(mono_R, FP0, lfp(R0))
    l.auto(by=[least(R0, FP0)])
    induct = l.qed()
    _cache[key] = (lfp, fixpoint, induct)
    return _cache[key]


def define_indrel(
    name: str,
    xs: list[smt.ExprRef],
    body: Callable[[Any], smt.BoolRef],
    by: Sequence[kd.kernel.Proof] = (),
) -> tuple[smt.FuncDeclRef, kd.kernel.Proof]:
    """
    Define `name(xs)` as the least relation `f` with `f(xs) == body(f)`, without new axioms.
    `body` takes the relation and may only call it. z3 proves `body` monotone (`by` gives
    hints), and the rest instantiates `knaster_tarski`. The fixed point equation is
    registered as `f.defn`. Returns `f` and its rule induction principle, which, like
    Rocq's, gives both `f` and `P` at recursive premises: if `body(f ∧ P)` implies `P`,
    then `f` implies `P`.

    >>> x, n = smt.Ints("x n")
    >>> ev, induct = define_indrel("ev", [x], lambda ev: smt.Or(x == 0, smt.Exists([n], smt.And(x == n + 2, ev(n)))))
    >>> ev.defn
    |= ForAll(x, ev(x) == Or(x == 0, Exists(n, And(x == n + 2, ev(n)))))
    """
    if not all(smt.is_const(x) for x in xs) or len(set(xs)) != len(xs) or not xs:
        raise ValueError("Arguments must be distinct constants", xs)
    lfp, fixpoint, induct = knaster_tarski([x.sort() for x in xs])
    P = smt.FreshConst(smt.ArraySort(*[x.sort() for x in xs], smt.BoolSort()), "P")
    R = smt.Lambda([P, *xs], body(P))
    # The one proof about body: it is monotone. z3 does the beta reduction.
    try:
        mono = kd.prove(fixpoint(R, P).thm.arg(0), by=by)
    except (kd.kernel.LemmaError, TimeoutError) as e:
        raise ValueError(f"Could not prove that {name} occurs monotonically") from e
    f = kd.define(name, xs, lfp(R)(*xs))
    fa = smt.Lambda(xs, f(*xs))
    fixpoint, induct = fixpoint(R, fa), induct(R, fa)
    is_lfp = kd.prove(fixpoint.thm.arg(1).arg(0), by=[f.defn])
    fixpoint = _beta(kd.kernel.modus(kd.kernel.modus(fixpoint, mono), is_lfp))
    induct = _beta(kd.kernel.modus(kd.kernel.modus(induct, mono), is_lfp))
    # Restate with the binder names xs
    eq = kd.rewrite.beta(smt.RawForAll(xs, smt.Eq(f(*xs), body(f))))
    assert isinstance(eq, smt.BoolRef)
    defn = _exact(eq, fixpoint)
    kd.kernel.register_definition(kd.kernel.make_unfolding(defn))
    return f, induct
