"""Optimize before compiling, by proved rewrites of z3 terms.

Each pass takes an equation ``|= ForAll(xs, f(xs) == e)``, starting from a
definition ``f.defn``, and returns a proved equation ``|= ForAll(xs, f(xs) == e2)``
whose body should compile better. ``WasmFunction(..., equations=[...])`` then
compiles ``f`` from ``e2``. Nothing here is trusted: a wrong pass fails to prove
its equation. Every z3 call is quantifier-free, at fresh constants.

>>> import kdrag as kd
>>> from kdrag import smt
>>> from kdrag.contrib.wasm import WasmFunction
>>> n, acc = smt.Ints("n acc")
>>> step = kd.define("opt_step", [n, acc], n + 0 * acc)
>>> simp(step.defn)
|= ForAll([N!..., ACC!...], opt_step(N!..., ACC!...) == N!...)

``specialize`` splits a function carrying a record into a worker on the
record's fields: it defines ``g(vs) = f(pattern)`` (a plain, non-recursive
definition), unfolds ``f`` once in it, and folds the calls matching the pattern
back into ``g``. ``fold`` rewrites callers.

>>> Addr = kd.Struct("OptAddr", ("val", smt.BitVecSort(16)))
>>> s, a = smt.Const("s", Addr), smt.BitVec("a", 16)
>>> count = smt.Function("opt_count", Addr, Addr)
>>> count = kd.define("opt_count", [s], smt.If(s.val == 1000, s, count(Addr(s.val + 1))))
>>> worker, eq = specialize(count, [Addr(a)], [a], "opt_count_w")
>>> eq
|= ForAll(a, opt_count_w(a) == If(a == 1000, OptAddr(a), opt_count_w(1 + a)))
>>> body, _ = fold(count(Addr(smt.BitVecVal(0, 16))), worker)
>>> body
opt_count_w(0)
>>> WasmFunction([], body.val == 1000, equations=[eq])()
True
"""

from collections.abc import Callable

import kdrag as kd
import kdrag.smt as smt

__all__ = ["rewrite", "simp", "inline", "specialize", "fold"]


def _open(eq: kd.Proof) -> tuple[list[smt.ExprRef], smt.ExprRef, smt.ExprRef]:
    """Fresh ``xs``, ``f(xs)`` and ``e`` of ``|= ForAll(xs, f(xs) == e)``."""
    thm = eq.thm
    xs, body = (
        kd.utils.open_binder(thm) if isinstance(thm, smt.QuantifierRef) else ([], thm)
    )
    assert smt.is_eq(body), f"not an equation: {eq}"
    return xs, body.arg(0), body.arg(1)


def _forall(
    xs: list[smt.ExprRef],
    thm: smt.BoolRef,
    prove: Callable[[list[smt.ExprRef], smt.BoolRef], kd.Proof],
) -> kd.Proof:
    """``|= ForAll(xs, thm)`` from ``prove(ys, thm[xs := ys])`` at fresh ``ys``."""
    if not xs:
        return prove([], thm)
    ys, gen = kd.kernel.herb(smt.ForAll(xs, thm))
    return kd.kernel.modus(gen, prove(ys, smt.substitute(thm, *zip(xs, ys))))


def rewrite(
    eq: kd.Proof,
    xs: list[smt.ExprRef],
    lhs: smt.ExprRef,
    new: smt.ExprRef,
    by: Callable[[list[smt.ExprRef]], list[kd.Proof]] = lambda ys: [],
) -> kd.Proof:
    """``|= ForAll(xs, lhs == new)``, where ``xs, lhs`` come from ``_open(eq)``:
    one z3 call proves ``e == new`` at fresh ``ys`` from ``eq`` and ``by(ys)``."""

    def prove(ys, goal):
        inst = kd.kernel.instan(ys, eq) if ys else eq
        return kd.prove(goal, by=[inst, *by(ys)])

    return _forall(xs, smt.Eq(lhs, new), prove)


def simp(eq: kd.Proof, **params) -> kd.Proof:
    """Replace the body by ``smt.simplify(body, **params)``."""
    xs, lhs, body = _open(eq)
    return rewrite(eq, xs, lhs, smt.simplify(body, **params))


def inline(eq: kd.Proof, *decls: smt.FuncDeclRef) -> kd.Proof:
    """Unfold the definitions of ``decls`` in the body, once."""
    xs, lhs, body = _open(eq)
    new, _ = kd.kernel.unfold(body, decls)

    def by(ys):
        return [kd.kernel.unfold(smt.substitute(body, *zip(xs, ys)), decls)[1]]

    return rewrite(eq, xs, lhs, new, by)


def _fold(
    t: smt.ExprRef, worker: kd.kernel.Unfolding
) -> tuple[smt.ExprRef, list[smt.ExprRef]]:
    """``t`` with each ``f(p(s))`` replaced by ``g(s)``, and those ``g(s)``."""
    vs, pat = worker.args, worker.body
    calls: list[smt.ExprRef] = []
    done: dict[int, smt.ExprRef] = {}  # terms are DAGs: visit each node once

    def go(e: smt.ExprRef) -> smt.ExprRef:
        # Not under binders: the proof would need the instances under them too.
        if not smt.is_app(e):
            return e
        if e.get_id() not in done:
            new = e.decl()(*[go(c) for c in e.children()])
            subst = kd.utils.pmatch(vs, pat, new)
            if subst is not None:
                new = worker.decl(*[subst[v] for v in vs])
                calls.append(new)
            done[e.get_id()] = new
        return done[e.get_id()]

    return go(t), calls


def _instances(worker: kd.kernel.Unfolding, calls: list[smt.ExprRef]) -> list[kd.Proof]:
    """``g(s) == f(p(s))`` for each call ``g(s)``."""
    if not worker.args:
        return [worker.ax] if calls else []
    return [kd.kernel.instan(call.children(), worker.ax) for call in calls]


def fold(t: smt.ExprRef, worker: kd.kernel.Unfolding) -> tuple[smt.ExprRef, kd.Proof]:
    """Replace each call ``f(p(s))`` in ``t`` by ``g(s)``, where ``worker`` is the
    definition ``g(vs) = f(p(vs))`` made by ``specialize``, except under binders.
    Returns the new term and ``|= t == new``."""
    new, calls = _fold(t, worker)
    return new, kd.prove(smt.Eq(t, new), by=_instances(worker, calls))


def specialize(
    f: smt.FuncDeclRef,
    pattern: list[smt.ExprRef],
    vs: list[smt.ExprRef],
    name: str,
    eq: kd.Proof | None = None,
) -> tuple[kd.kernel.Unfolding, kd.Proof]:
    """Call-pattern specialization (GHC's SpecConstr) by fold/unfold.

    Defines ``g(vs) = f(*pattern)``, then proves an equation for ``g``: the
    body of ``eq`` (default ``f.defn``) at ``pattern``, simplified, with each
    call ``f(pattern[vs := s])`` folded into ``g(s)``. Returns ``g``'s
    definition, to ``fold`` callers with, and the equation, to compile ``g`` from.
    """
    eq = f.defn if eq is None else eq
    g = kd.define(name, vs, f(*pattern))
    worker = kd.kernel.defns[g]
    xs, _, body = _open(eq)
    new, calls = _fold(smt.simplify(smt.substitute(body, *zip(xs, pattern))), worker)

    def prove(ys, goal):
        # g(ys) = f(pattern) = body[pattern] = new, and each folded g(s) = f(p(s))
        sub = list(zip(vs, ys))
        at = [smt.substitute(p, *sub) for p in pattern]
        folded = [smt.substitute(call, *sub) for call in calls]
        by = [kd.kernel.instan(at, eq) if xs else eq]
        return kd.prove(goal, by=by + _instances(worker, [g(*ys), *folded]))

    return worker, _forall(vs, smt.Eq(g(*vs), new), prove)
