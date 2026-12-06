"""
Recursive functions by axiom, with the same API as `funrec.define_rec`.

A syntactic walk collects the recursive calls with the conditions guarding them, and
z3 proves that each call decreases the measure. The equation is then asserted.
"""

from collections.abc import Iterable
from typing import Any, Callable

from z3.z3consts import Z3_OP_RECURSIVE

import kdrag as kd
import kdrag.smt as smt


def _ast_parameters(decl: smt.FuncDeclRef) -> list[smt.FuncDeclRef | smt.ExprRef]:
    return [
        param
        for param in decl.params()
        if isinstance(param, (smt.FuncDeclRef, smt.ExprRef))
    ]


def _referenced_declarations(
    bodies: Iterable[smt.ExprRef], *, follow_definitions: bool = False
) -> set[smt.FuncDeclRef]:
    pending = {decl for body in bodies for decl in kd.utils.decls(body)}
    seen: set[smt.FuncDeclRef] = set()
    while pending:
        decl = pending.pop()
        if decl in seen:
            continue
        seen.add(decl)
        # Map and as-array can hide a function without an application of it.
        for param in _ast_parameters(decl):
            if isinstance(param, smt.FuncDeclRef):
                pending.add(param)
            else:
                pending.update(kd.utils.decls(param))
        if follow_definitions and (definition := kd.kernel.defns.get(decl)) is not None:
            pending.update(kd.utils.decls(definition.body))
    return seen


def check_rec(
    f: smt.FuncDeclRef, xs: list[smt.ExprRef], body: smt.ExprRef, measure: smt.ArithRef
) -> list[kd.kernel.Proof]:
    """
    Prove that every recursive call in `body` decreases `measure` and keeps it nonnegative.

    Calls are collected syntactically, under the conditions of enclosing `If` branches and
    implication consequents. Lambda variables are opened freshly and quantified in the
    obligations. Apart from arguments, lambda variables and self-calls, uninterpreted
    symbols must already have registered definitions. Recursive conditions, nested recursive
    calls, logical quantifiers and AST-valued operator parameters are rejected, as are
    solver-native recursive functions, whose bodies are outside the definition registry.
    """
    if f in kd.kernel.defns:
        raise ValueError("Function is already defined", f)
    # A previously installed wrapper could otherwise hide a cycle through f.
    if f in _referenced_declarations(d.body for d in kd.kernel.defns.values()):
        raise ValueError("Function already occurs in a registered definition", f)
    calls = []

    def walk(t, guard, recursive_allowed=True, bound=()):
        if smt.is_quantifier(t):
            if not t.is_lambda():
                raise ValueError("Logical quantifiers are unsupported in recursion")
            variables, inner = kd.kernel.open_binder(t)
            walk(inner, guard, recursive_allowed, (*bound, *variables))
            return
        if not smt.is_app(t):
            raise ValueError("Unsupported term in recursion", t)
        decl = t.decl()
        if _ast_parameters(decl):
            raise ValueError(
                "AST-valued operator parameters are unsupported in recursion", t
            )
        if decl == f:
            if not recursive_allowed:
                raise ValueError(
                    "Recursive conditions and nested recursive calls are unsupported", t
                )
            calls.append((guard, t, bound))
            for child in t.children():
                walk(child, guard, recursive_allowed=False, bound=bound)
        elif smt.is_if(t):
            condition, yes, no = t.children()
            walk(condition, guard, recursive_allowed=False, bound=bound)
            walk(yes, smt.And(guard, condition), recursive_allowed, bound)
            walk(no, smt.And(guard, smt.Not(condition)), recursive_allowed, bound)
        elif smt.is_implies(t):
            antecedent, consequent = t.children()
            walk(antecedent, guard, recursive_allowed=False, bound=bound)
            walk(consequent, smt.And(guard, antecedent), recursive_allowed, bound)
        else:
            # TODO: Add left-to-right And/Or guards when an example needs them.
            # Symmetric sibling guards can justify recursive calls circularly.
            if (
                smt.is_uninterp(t)
                and decl not in kd.kernel.defns
                and not any(t.eq(var) for var in (*xs, *bound))
            ):
                raise ValueError(
                    "Uninterpreted symbol must be defined before recursive use", decl
                )
            for child in t.children():
                walk(child, guard, recursive_allowed, bound)

    walk(measure, smt.BoolVal(True), recursive_allowed=False)
    walk(body, smt.BoolVal(True))
    for decl in _referenced_declarations([body, measure], follow_definitions=True):
        if decl.kind() == Z3_OP_RECURSIVE:
            raise ValueError("Unsupported solver-native recursive dependency", decl)

    proofs = []
    for guard, call, bound in calls:
        m = smt.substitute(measure, *zip(xs, call.children()))
        goal = smt.RawForAll(
            [*xs, *bound], smt.Implies(guard, smt.And(m >= 0, m < measure))
        )
        try:
            # No unfolding, user assumptions or definition of f may justify decrease.
            proofs.append(kd.kernel.prove(goal))
        except kd.kernel.SolverFailure as error:
            raise ValueError(
                f"Cannot certify recursive call {call}\n"
                f"under {guard}\n"
                f"decrease obligation: {goal}"
            ) from error
    return proofs


def define_rec(
    name: str,
    xs: list[smt.ExprRef],
    retsort: smt.SortRef,
    body: Callable[[Any], smt.ExprRef],
    measure: smt.ArithRef,
) -> smt.FuncDeclRef:
    """
    Define `name(xs)` with `name(xs) == body(name)` by axiom, after `check_rec`.
    This is a trusted rule, not a derived existence proof.

    >>> n = smt.Int("n")
    >>> fact = define_rec("rec_fact_ax", [n], smt.IntSort(), lambda fact: smt.If(n <= 0, 1, n * fact(n - 1)), n)
    >>> kd.prove(fact(3) == 6, by=[fact.defn(i) for i in range(4)])
    |= rec_fact_ax(3) == 6
    """
    if not all(smt.is_const(x) for x in xs) or len(set(xs)) != len(xs) or not xs:
        raise ValueError("Arguments must be distinct constants", xs)
    if measure.sort() != smt.IntSort():
        raise ValueError("The measure must be an integer", measure)
    f = smt.Function(name, *[x.sort() for x in xs], retsort)
    e = body(f)
    if e.sort() != retsort:
        raise ValueError("Body must match the return sort", retsort)
    proofs = check_rec(f, xs, e, measure)
    # Reserve the declaration only after every obligation has passed. This also
    # rejects names already reserved by another kernel declaration.
    kd.kernel.declare(name, *[x.sort() for x in xs], retsort)
    equation = kd.kernel.axiom(
        smt.RawForAll(xs, smt.Eq(f(*xs), e), patterns=[f(*xs)]),
        by=["measure_recursion", proofs],
    )
    kd.kernel.register_definition(kd.kernel.make_unfolding(equation))
    return f
