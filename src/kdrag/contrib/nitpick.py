"""Look for a counterexample to a theorem before trying to prove it.

>>> import kdrag as kd
>>> from kdrag import smt
>>> n = smt.Int("n")
>>> tri = smt.Function("nit_tri", smt.IntSort(), smt.IntSort())
>>> tri = kd.define("nit_tri", [n], smt.If(n <= 0, 0, n + tri(n - 1)))
>>> values, refutation = nitpick(smt.ForAll([n], n >= 0, tri(n) != 21))
>>> values
[('n', 6)]
>>> refutation
|= Not(Implies(6 >= 0, nit_tri(6) != 21))

None means that nothing was found, not that the theorem holds.

>>> nitpick(smt.ForAll([n], tri(n) >= n))

Only variables under an outer ``ForAll`` are tried. A free constant stands for
one unknown value, so no choice of it refutes the claim:

>>> nitpick(n > 3)

A proved theorem can still be vacuous. Refuting ``False`` from its hypotheses
shows that they can be satisfied together:

>>> nitpick(smt.ForAll([n], n > 3, tri(n) < 15, smt.BoolVal(False)))[0]
[('n', 4)]
"""

import kdrag as kd
import kdrag.smt as smt


def _definitions(thm: smt.ExprRef) -> list[kd.kernel.Unfolding]:
    """The definitions that ``thm`` depends on, through other definitions too."""
    found: dict[smt.FuncDeclRef, kd.kernel.Unfolding] = {}
    todo: list[smt.ExprRef] = [thm]
    while todo:
        for decl in kd.utils.defined_decls(todo.pop()):
            if decl not in found:
                found[decl] = kd.definitions.defns[decl]
                todo.append(found[decl].body)
    return list(found.values())


def _rebuild(value: smt.ExprRef, sort: smt.SortRef) -> smt.ExprRef:
    """A model's ``value`` as a term of ``sort``, which is in the main context.

    ``translate`` would copy the recursive functions into the main context too.
    """
    if smt.is_true(value) or smt.is_false(value):
        return smt.BoolVal(smt.is_true(value))
    if isinstance(value, (smt.IntNumRef, smt.RatNumRef, smt.BitVecNumRef)):
        return sort.cast(value.as_string())
    if isinstance(sort, smt.DatatypeSortRef):
        for i in range(sort.num_constructors()):
            cons = sort.constructor(i)
            if cons.name() == value.decl().name():
                args = enumerate(value.children())
                return cons(*[_rebuild(arg, cons.domain(j)) for j, arg in args])
    if isinstance(sort, smt.ArraySortRef):  # of one index only
        dom, rng = sort.domain(), sort.range()
        if smt.is_K(value) and sort == smt.ArraySort(dom, rng):
            return smt.K(dom, _rebuild(value.arg(0), rng))
        if smt.is_store(value) and value.num_args() == 3:
            args = zip(value.children(), [sort, dom, rng])
            return smt.Store(*[_rebuild(arg, s) for arg, s in args])
    raise NotImplementedError(f"cannot rebuild {value}")


def nitpick(
    thm: smt.BoolRef, timeout: int = 1000
) -> tuple[list[tuple[str, smt.ExprRef]], kd.Proof] | None:
    """Values for the outer variables of ``thm`` that make it false, and a proof
    that they do, or None.

    z3 searches with the definitions as recursive functions, which it can unfold
    while building a model, unlike quantified axioms. It knows nothing of other
    axioms, so what it finds is only reported if the kernel can prove it.
    ``timeout`` (ms) limits the search and the proof separately.
    """
    names, consts, body = [], [], thm
    hyps: list[smt.BoolRef] = []
    while True:
        if isinstance(body, smt.QuantifierRef) and body.is_forall():
            names += [body.var_name(i) for i in range(body.num_vars())]
            vs, body = kd.utils.open_binder(body)
            consts += vs
        elif smt.is_implies(body):
            hyp, body = body.children()
            hyps.append(hyp)
        else:
            break
    claim = smt.Implies(smt.And(hyps), body) if hyps else body
    defns = _definitions(claim)

    # A context of its own: recursive functions would slow every later solve.
    ctx = smt.Context()
    # Everything is translated before RecAddDefinition: in z3 5.5 a later translate
    # makes ctx forget that its functions are recursive (knuckledragger#296).
    negation = smt.Not(claim).translate(ctx)
    unknowns = [c.translate(ctx) for c in consts]
    recs, unfold = [], []
    for defn in defns:
        lhs = defn.decl(*defn.args).translate(ctx)
        sorts = [arg.sort() for arg in lhs.children()]
        rec = smt.RecFunction(defn.name, *sorts, lhs.sort())
        recs.append((rec, lhs.children(), defn.body.translate(ctx)))
        unfold.append((lhs.decl(), rec(*[smt.Var(i, s) for i, s in enumerate(sorts)])))
    for rec, args, rhs in recs:
        smt.RecAddDefinition(rec, args, smt.substitute_funs(rhs, *unfold))
    s = smt.Z3Solver(ctx=ctx)
    smt.set_timeout(s, timeout)
    s.add(smt.substitute_funs(negation, *unfold))
    if s.check() != smt.sat:
        return None
    model = s.model()
    try:
        values = [
            _rebuild(model.eval(u, model_completion=True), c.sort())
            for u, c in zip(unknowns, consts)
        ]
        # Not kd.prove, which diagnoses its failures with more solver calls.
        refutation = kd.kernel.prove(
            smt.Not(smt.substitute(claim, *zip(consts, values))),
            by=[defn.ax for defn in defns],
            timeout=timeout,
        )
    except (NotImplementedError, kd.kernel.LemmaError, TimeoutError):
        return None
    return list(zip(names, values)), refutation
