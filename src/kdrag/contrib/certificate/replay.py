"""Optional independent SMT diagnostics. A successful replay only confirms a
single sequent under its premises, not their proofs or the Python kernel.
"""

import subprocess

import z3

from kdrag import kernel, utils


def _conjuncts(e):
    if z3.is_and(e):
        for arg in e.children():
            yield from _conjuncts(arg)
    else:
        yield e


def _same_formula(a, b):
    """Compare terms modulo binder metadata, And nesting and negative literals."""
    if a.eq(b):
        return True
    if z3.is_quantifier(a) and z3.is_quantifier(b):
        # Bodies use de Bruijn indices. Binder names and triggers are not logical.
        return (
            a.is_forall() == b.is_forall()
            and a.is_exists() == b.is_exists()
            and a.is_lambda() == b.is_lambda()
            and a.num_vars() == b.num_vars()
            and all(a.var_sort(i).eq(b.var_sort(i)) for i in range(a.num_vars()))
            and _same_formula(a.body(), b.body())
        )
    if not (z3.is_app(a) and z3.is_app(b)):
        return False
    if z3.is_app_of(a, z3.Z3_OP_UMINUS):
        if z3.is_rational_value(a.arg(0)) and z3.is_rational_value(b):
            return -a.arg(0).as_fraction() == b.as_fraction()
        if z3.is_int_value(a.arg(0)) and z3.is_int_value(b):
            return -a.arg(0).as_long() == b.as_long()
    if not a.decl().eq(b.decl()) or not a.num_args():
        return False
    if z3.is_and(a):
        xs, ys = list(_conjuncts(a)), list(_conjuncts(b))
    else:
        xs, ys = a.children(), b.children()
    return len(xs) == len(ys) and all(_same_formula(x, y) for x, y in zip(xs, ys))


def smt2(proof: kernel.Proof) -> str:
    """Refuse changed or unparseable Z3 output (see Z3Prover/z3#12017)."""
    if proof.admit or proof.fvs or proof.reason[:1] != ["prove"]:
        raise ValueError("Expected a closed solver step")
    expected = [p.thm for p in proof.reason[1:]] + [z3.Not(proof.thm)]
    text = utils.proofstep_to_smt2(proof)
    try:
        actual = z3.parse_smt2_string(text)
    except z3.Z3Exception as exc:
        raise ValueError("Unparseable SMT-LIB") from exc
    if len(actual) != len(expected) or not all(
        _same_formula(a, b) for a, b in zip(actual, expected)
    ):
        raise ValueError("SMT-LIB round trip changed the query")
    return "(set-logic ALL)\n" + text + "(check-sat)\n"


def cvc5(proof: kernel.Proof, *, timeout: float = 10) -> None:
    """Raise on a failed round trip, timeout or any answer other than unsat."""
    result = subprocess.run(
        ["cvc5", "--lang=smt2"],
        input=smt2(proof),
        text=True,
        capture_output=True,
        timeout=timeout,
        check=True,
    )
    if result.stdout.strip() != "unsat":
        raise ValueError("cvc5 did not confirm the step", result.stdout, result.stderr)


def cvc5_fragment(proof: kernel.Proof) -> bool:
    """Conservative CI subset. Decide before invoking either solver."""
    excluded = {
        z3.Z3_OP_ARRAY_MAP,
        z3.Z3_OP_SET_SUBSET,
        z3.Z3_OP_SET_UNION,
        z3.Z3_OP_SET_INTERSECT,
        z3.Z3_OP_SET_DIFFERENCE,
        z3.Z3_OP_SET_COMPLEMENT,
    }
    for p in [proof, *proof.reason[1:]]:
        for t in utils.subterms(p.thm, into_binder=True):
            if z3.is_quantifier(t) and t.is_lambda():
                return False
            if z3.is_app(t) and t.decl().kind() in excluded:
                return False
            # Nonlinear rational functions can stall cvc5.
            if z3.is_app_of(t, z3.Z3_OP_DIV) and not z3.is_rational_value(t.arg(1)):
                return False
    return True
