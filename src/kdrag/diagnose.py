"""
Explain a failed proof and suggest a verified change to `by=`.
"""

import itertools
import os
import time
from collections.abc import Iterator

import kdrag.config as config
import kdrag.kernel as kernel
import kdrag.definitions as definitions
from kdrag.printers.pretty import pretty_goal
import kdrag.smt as smt
import kdrag.utils as utils


def _name(pf: kernel.Proof) -> str:
    """How a `by=` list would refer to `pf`: its library name, else its statement."""
    for name, q in utils.lemma_db().items():
        if q.thm.eq(pf.thm):
            return name.removeprefix(
                "kdrag.contrib.junk_drawer.theories."
            ).removeprefix("__main__.")
    s = " ".join(str(pf.thm).split())
    return s if len(s) <= 40 else s[:37] + "..."


def repair(
    thm: smt.BoolRef,
    by: list[kernel.Proof],
    countermodel=False,
    timeout=50,
    budget=0.2,
    *,
    solver=None,
) -> list[kernel.Proof] | None:
    """
    The first small change to `by` that proves `thm`, or None: add a definition, add
    a suggested lemma, or drop a lemma (extra lemmas cause timeouts, not countermodels).
    """
    have = {pf.thm.get_id() for pf in by}
    defns = [definitions.defns[d].ax for d in utils.defined_decls(thm)]
    defns = [d for d in defns if d.thm.get_id() not in have]
    tries = [by + [d] for d in defns]
    tries += [
        by + [pf]
        for _, _, pf in utils.rank_lemmas(thm)[:3]
        if pf.thm.get_id() not in have
    ]
    if not countermodel and len(by) > 1:
        tries += [[q for q in by if q is not pf] for pf in by]
    start = time.perf_counter()
    for lemmas in tries:
        if time.perf_counter() - start > budget:
            break
        try:
            kernel.prove(thm, by=lemmas, timeout=timeout, solver=solver)
            return lemmas
        except Exception:
            # A proposed lemma may be unsupported by the selected solver.
            continue
    return None


def _parts(x: smt.ExprRef) -> Iterator[smt.ExprRef]:
    """`x`, and the fields of `x` if it is a struct"""
    yield x
    if isinstance(x, smt.DatatypeRef) and x.sort().num_constructors() == 1:
        S = x.sort()
        for j in range(S.constructor(0).arity()):
            if S.accessor(0, j).range() != S:
                yield from _parts(S.accessor(0, j)(x))


def _measures(xs: list[smt.ExprRef]) -> list[smt.ExprRef]:
    """Terms over `xs` that may decrease in a recursive call, simplest first."""
    alone: list[smt.ExprRef] = []
    ints: list[smt.ArithRef] = []
    for x in itertools.chain.from_iterable(map(_parts, xs)):
        try:
            kernel._below(x, x)
        except kernel.DecreaseError:
            continue
        alone.append(x)
        if isinstance(x, smt.SeqRef):
            ints.append(smt.Length(x))
        elif isinstance(x, smt.ArithRef):
            ints.append(x)
    sums = []
    for k in (2, 3):
        for ts in itertools.combinations(ints, k):
            for minus in itertools.product([False, True], repeat=k):
                pos = [t for t, neg in zip(ts, minus) if not neg]
                if pos:
                    t = pos[0]
                    for p in pos[1:]:
                        t = t + p
                    for q in (t for t, neg in zip(ts, minus) if neg):
                        t = t - q
                    sums.append(t)
    return alone + sums + [smt.Abs(x) for x in alone if isinstance(x, smt.ArithRef)]


def suggest_decreases(
    f: smt.FuncDeclRef,
    args: list[smt.ExprRef],
    body: smt.ExprRef,
    by: list[kernel.Proof] = [],
    timeout=50,
    budget=0.5,
) -> smt.ExprRef | list[smt.ExprRef] | None:
    """
    A `decreases` with which `f(*args) == body` passes `kernel.check_recursion`, or None.
    Tries arguments, sums and differences of up to three integers or lengths, `Abs`, and then
    lexicographic lists of those.

    >>> m, n = smt.Ints("m n")
    >>> f = smt.Function("f", smt.IntSort(), smt.IntSort(), smt.IntSort())
    >>> suggest_decreases(f, [m, n], smt.If(m >= n, 0, m + f(m + 1, n)))
    n - m
    >>> suggest_decreases(f, [m, n], smt.If(smt.Or(m <= 0, n <= 0), 0, 1 + f(n, m - 1)))
    m + n
    >>> body = smt.If(m <= 0, n + 1, smt.If(n <= 0, f(m - 1, 1), f(m - 1, f(m, n - 1))))
    >>> suggest_decreases(f, [m, n], body)
    [m, n]
    """
    start = time.perf_counter()
    ks: list[smt.ExprRef] = []
    if isinstance(body, smt.QuantifierRef) and body.is_lambda():
        # The names of the binder, so that the suggestion can be pasted
        ks = [
            smt.Const(body.var_name(i), body.var_sort(i))
            for i in range(body.num_vars())
        ]
        if len({str(v) for v in [*args, *ks]}) < len(args) + len(ks):
            return None

    def late() -> bool:
        return time.perf_counter() - start > budget

    def bind(t: smt.ExprRef) -> smt.ExprRef:
        return smt.Lambda(ks, t) if ks else t

    def passes(ms: list[smt.ExprRef]) -> bool:
        try:
            kernel.check_recursion(f, args, body, [bind(m) for m in ms], by, timeout)
            return True
        except (kernel.LemmaError, TimeoutError, ValueError):
            return False

    candidates = _measures([*args, *ks])
    for m in candidates:
        if late():
            return None
        if passes([m]):
            return bind(m)
    if ks:
        return None

    # Lexicographic: it is safe to append any measure that never grows in the calls that keep the
    # ones before it equal, so there is no need to backtrack.
    ys = [smt.FreshConst(a.sort()) for a in args]
    junk = smt.FreshConst(body.sort())

    def never_grows(ms: list[smt.ExprRef]) -> bool:
        ok = smt.BoolVal(True)
        for m in reversed(ms):
            m1 = smt.substitute(m, *zip(args, ys))
            ok = smt.Or(kernel._below(m1, m), smt.And(smt.Eq(m1, m), ok))
        call = smt.Lambda(ys[::-1], smt.If(ok, f(*ys), junk)).body()
        try:
            thm = smt.Eq(body, smt.substitute_funs(body, (f, call)))
            kernel.prove(thm, by=by, timeout=timeout)
            return True
        except (kernel.LemmaError, TimeoutError):
            return False

    found: list[smt.ExprRef] = []
    while not found or not passes(found):
        for m in candidates:
            if late():
                return None
            if not any(m is m0 for m0 in found) and never_grows([*found, m]):
                found.append(m)
                break
        else:
            return None
    for m in list(found):
        fewer = [m0 for m0 in found if m0 is not m]
        if fewer and passes(fewer):
            found = fewer
    return found


def location(filename: str, line: int, func: str) -> str:
    """` at file:line in func`, which terminals and editors make clickable."""
    if os.path.isfile(filename) and "ipykernel" not in filename:  # not a notebook cell
        rel = os.path.relpath(filename)
        return f" at {filename if rel.startswith('..') else rel}:{line} in {func}"
    return f" at line {line} in {func}"


def explain(goal, error, by=(), timeout=1000, where="", source="", *, solver=None) -> str:
    """Format a proof failure with a verified repair or ranked suggestions."""
    countermodel = not isinstance(error, TimeoutError) and len(error.args) == 3
    backend = solver if isinstance(solver, str) else getattr(solver, "__name__", "z3")
    if isinstance(error, TimeoutError):
        reason = f"timed out after {timeout}ms"
    elif countermodel:
        reason = f"{backend} found a countermodel"
    else:
        reason = f"{backend} returned {error.args[2]} (SMT-LIB: {error.args[3]})"
    call = source.split("#")[0].rstrip() or "auto"  # drop a trailing comment
    lines = [pretty_goal(goal), "", f"❌ {call} failed{where}: {reason}"]
    if config.diagnose:
        by = [by] if isinstance(by, kernel.Proof) else list(by or [])
        thm = goal.to_expr()
        fix = repair(thm, by, countermodel, solver=solver)
        if fix is not None:
            lines.append(f"✅ passes with by=[{', '.join(_name(pf) for pf in fix)}]")
        else:
            suggestions = utils.suggest(thm, check=0)
            if suggestions:
                lines.append(suggestions)
    return "\n".join(lines)
