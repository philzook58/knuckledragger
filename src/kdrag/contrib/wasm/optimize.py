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
|= ForAll([n, acc], opt_step(n, acc) == n)

``specialize`` defines ``g(vs) = f(pattern)`` (a plain, non-recursive
definition), unfolds ``f`` once in it, and folds calls matching the pattern
back into ``g``. With a constructor pattern this is a worker/wrapper split;
with a ``Lambda`` it removes the closure.

>>> Addr = kd.Struct("OptAddr", ("val", smt.BitVecSort(16)))
>>> s, a = smt.Const("s", Addr), smt.BitVec("a", 16)
>>> count = smt.Function("opt_count", Addr, Addr)
>>> count = kd.define("opt_count", [s], smt.If(s.val == 1000, s, count(Addr(s.val + 1))))
>>> worker, eq = specialize(count, [Addr(a)], [a], "opt_count_w")
>>> eq.thm.body()
opt_count_w(Var(0)) == If(Var(0) == 1000, OptAddr(Var(0)), opt_count_w(1 + Var(0)))
>>> zero = smt.BitVecVal(0, 16)
>>> fold(count(Addr(zero)), worker)
(opt_count_w(0), |= opt_count(OptAddr(0)) == opt_count_w(0))
>>> WasmFunction([], fold(count(Addr(zero)), worker)[0].val == 1000, equations=[eq])()
True
"""

from collections.abc import Callable

import kdrag as kd
import kdrag.smt as smt

__all__ = ["rewrite", "simp", "inline", "specialize", "fold"]


def _open(eq: kd.Proof) -> tuple[list[smt.ExprRef], smt.ExprRef, smt.ExprRef]:
    """The variables, left side and body of ``|= ForAll(xs, f(xs) == e)``.

    The variables are named as the binders, unless that would capture a
    constant of the body; then they are fresh.
    """
    thm = eq.thm
    if not isinstance(thm, smt.QuantifierRef):
        xs, body = [], thm
    else:
        xs = [
            smt.Const(thm.var_name(i), thm.var_sort(i)) for i in range(thm.num_vars())
        ]
        body = smt.substitute_vars(thm.body(), *reversed(xs))
        names = {c.decl().name() for c in kd.utils.consts(thm.body())}
        if names & {x.decl().name() for x in xs}:
            xs, body = kd.utils.open_binder(thm)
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
    inst = smt.substitute(thm, *zip(xs, ys))
    return kd.kernel.modus(gen, prove(ys, inst))


def rewrite(
    eq: kd.Proof,
    xs: list[smt.ExprRef],
    new: smt.ExprRef,
    by: Callable[[list[smt.ExprRef]], list[kd.Proof]] = lambda ys: [],
) -> kd.Proof:
    """``|= ForAll(xs, f(xs) == new)``, from ``eq`` and one z3 call proving
    ``e == new`` at fresh ``ys`` with the lemmas ``by(ys)``. ``xs`` are the
    variables ``_open(eq)`` returned."""
    lhs = _open(eq)[1].decl()(*xs)

    def prove(ys, goal):
        inst = kd.kernel.instan(ys, eq) if ys else eq
        return kd.prove(goal, by=[inst, *by(ys)])

    return _forall(xs, smt.Eq(lhs, new), prove)


def simp(eq: kd.Proof, **params) -> kd.Proof:
    """Replace the body by ``smt.simplify(body, **params)``."""
    xs, _, body = _open(eq)
    return rewrite(eq, xs, smt.simplify(body, **params))


def inline(eq: kd.Proof, *decls: smt.FuncDeclRef) -> kd.Proof:
    """Unfold the definitions of ``decls`` in the body, once."""
    xs, _, body = _open(eq)
    new, _ = kd.kernel.unfold(body, decls)
    return rewrite(
        eq,
        xs,
        new,
        lambda ys: [kd.kernel.unfold(smt.substitute(body, *zip(xs, ys)), decls)[1]],
    )


def fold(t: smt.ExprRef, worker: kd.kernel.Unfolding) -> tuple[smt.ExprRef, kd.Proof]:
    """Replace each call ``f(p(s))`` in ``t`` by ``g(s)``, where ``worker`` is the
    definition ``g(vs) = f(p(vs))`` made by ``specialize``, except under binders.
    Returns the new term and ``|= t == new``."""
    vs, pat = worker.args, worker.body
    calls: list[smt.ExprRef] = []
    done: dict[int, smt.ExprRef] = {}  # terms are DAGs: visit each node once

    def go(e: smt.ExprRef) -> smt.ExprRef:
        # Not under binders: the proof would need the instances under them too.
        if not smt.is_app(e) or e.num_args() == 0:
            return e
        if e.get_id() in done:
            return done[e.get_id()]
        new = e.decl()(*[go(c) for c in e.children()])
        # specialize simplified the pattern, so compare simplified arguments.
        if new.decl().eq(pat.decl()):
            args = [smt.simplify(c) for c in new.children()]
            subst = kd.utils.pmatch(vs, pat, new.decl()(*args))
            if subst is not None:
                new = worker.decl(*[subst[v] for v in vs])
                calls.append(new)
        done[e.get_id()] = new
        return new

    new = go(t)
    by = [kd.kernel.instan(call.children(), worker.ax) for call in calls]
    return new, kd.prove(smt.Eq(t, new), by=by)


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
    # The body gets simplified, so the calls to fold will be in simplified form.
    pattern = [smt.simplify(p) for p in pattern]
    g = kd.define(name, vs, f(*pattern))
    worker = kd.kernel.defns[g]
    xs, _, body = _open(eq)

    def specialized(ys: list[smt.ExprRef]) -> tuple[smt.ExprRef, list[kd.Proof]]:
        """g's new body at ``ys``, and the facts that prove it."""
        args = [smt.substitute(p, *zip(vs, ys)) for p in pattern]
        unfolded = smt.simplify(smt.substitute(body, *zip(xs, args)))
        new, folded = fold(unfolded, worker)
        g_def = kd.kernel.instan(ys, worker.ax) if ys else worker.ax
        f_eq = kd.kernel.instan(args, eq) if xs else eq
        return new, [g_def, f_eq, folded]  # g(ys) = f(args) = body[args] = new

    new, _ = specialized(vs)

    def prove(ys, goal):
        return kd.prove(goal, by=specialized(ys)[1])

    return worker, _forall(vs, smt.Eq(g(*vs), new), prove)
