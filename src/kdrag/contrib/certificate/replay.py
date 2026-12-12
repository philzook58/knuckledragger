"""Optional independent SMT diagnostics. A successful replay only confirms a
single sequent under its premises, not their proofs or the Python kernel.
"""

import subprocess

import z3

from kdrag import kernel, utils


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
        a.eq(b) for a, b in zip(actual, expected)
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
