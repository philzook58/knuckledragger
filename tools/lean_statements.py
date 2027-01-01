"""Check that the Lean proofs in `lean/` prove kdrag's theorems, as `kdrag.contrib.lean` prints them.

    python tools/lean_statements.py

`lean/README.md` says how the pieces fit. The package does not need this.
"""

import importlib
import re
import subprocess
import sys
from pathlib import Path

import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.lean import LEFT, RIGHT, Statements

MODULES = ["kdrag.int"]
LEAN = Path(__file__).parent.parent / "lean"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def binary(t: smt.ExprRef) -> smt.ExprRef:
    """`t` with one variable per binder and two arguments per operator, as Lean has it."""
    if isinstance(t, smt.QuantifierRef):
        vs = [smt.FreshConst(t.var_sort(i)) for i in range(t.num_vars())]
        body = binary(smt.substitute_body(t, *vs))
        bind = z3.ForAll if t.is_forall() else z3.Exists if t.is_exists() else z3.Lambda
        for v in reversed(vs):
            body = bind([v], body)
        return body
    if smt.is_int_value(t):
        return t if t.as_long() >= 0 else -smt.IntVal(-t.as_long())
    args, f = [binary(a) for a in t.children()], t.decl()
    while len(args) > 2 and f.kind() in RIGHT:
        args[-2:] = [z3.And(args[-2:]) if smt.is_and(t) else z3.Or(args[-2:])]
    while len(args) > 2 and f.kind() in LEFT:
        args[:2] = [f(*args[:2])]
    return f(*args) if args else t


def source(out: Statements) -> str:
    """The text of `lean/Statements.lean`."""
    return (
        "import Model\n\n/-! Printed by tools/lean_statements.py. Do not edit. -/\n\n"
        "open Classical\nset_option linter.unusedVariables false\n"
        "noncomputable section\nnamespace kdrag\n\n"
        + "\n\n".join(out.text) + "\n\nend kdrag\n"
    )  # fmt: skip


def understood(out: Statements, meaning: smt.ExprRef, back: str) -> bool:
    """Did Lean read what we meant? `back` is SMT-LIB printed by `lean/Check.lean`."""
    decls = {
        f"kdrag.{n}".replace("«", "").replace("»", ""): f
        for n, f in out.symbols.items()
    }
    sorts = {f"kdrag.{n}": s for n, s in out.sorts.items()}
    try:
        (read,) = z3.parse_smt2_string(f"(assert {back})", sorts=sorts, decls=decls)
    except (z3.Z3Exception, ValueError):
        return False
    return kd.utils.alpha_eq(binary(meaning), read)


def theorems() -> dict[str, kd.Proof]:
    """The theorems that `MODULES` name. One that a later module imports is not repeated."""
    found = {}
    for module in MODULES:
        for name, pf in vars(importlib.import_module(module)).items():
            if isinstance(pf, kd.Proof) and not any(
                pf is old for old in found.values()
            ):
                found[f"{module}.{name}"] = pf
    return found


def main() -> int:
    model = (LEAN / "Model.lean").read_text()
    out = Statements(set(re.findall(r"\bdef (\S+)", model)))
    axioms, skipped = set(), {}
    for name, pf in theorems().items():
        if pf.reason[:1] == ["axiom"] or pf.admit:
            axioms.add(name)
        try:
            doc = "/-- kdrag assumes this. -/\n" if name in axioms else ""
            out.statement(name.removeprefix("kdrag."), pf.thm, doc)
        except NotImplementedError as e:
            skipped[name] = str(e)
    (LEAN / "Statements.lean").write_text(source(out))
    return report(out, axioms, skipped)


def report(out: Statements, axioms: set[str], skipped: dict[str, str]) -> int:
    for command in (["lake", "build", "-q"], ["lake", "env", "lean", "Check.lean"]):
        done = subprocess.run(command, cwd=LEAN, capture_output=True, text=True)
        if done.returncode:
            print(done.stdout + done.stderr)
            return 1
    lines = [line.split(" ", 2) for line in done.stdout.splitlines()]
    read = {name: text for kind, name, text in lines if kind == "READ"}
    used = {name: set(text.split()) for kind, name, text in lines if kind == "PROVED"}
    problems = [f"{name}: {text}" for kind, name, text in lines if kind == "ERROR"]
    # Everything is in `namespace kdrag`
    meanings = {f"kdrag.{name}": t for name, t in out.meanings.items()}
    for name, meaning in meanings.items():
        if name not in read:
            problems.append(f"{name}: Lean did not print it back")
        elif not understood(out, meaning, read[name]):
            problems.append(
                f"{name}: Lean read something else\n"
                f"    kdrag: {meaning.sexpr()}\n    Lean:  {read[name]}"
            )
    for name, axioms_used in used.items():
        if extra := axioms_used - ALLOWED:
            problems.append(f"{name}: uses {', '.join(sorted(extra))}")
    used = {name for name, axioms_used in used.items() if axioms_used <= ALLOWED}
    names = [n.removesuffix(".Statement") for n in meanings if n.endswith(".Statement")]
    print(f"{sum(n in used for n in names)} of {len(names)} statements proved in Lean")
    for name in names:
        if name not in used:
            print(f"  open: {name}{' (kdrag assumes it)' if name in axioms else ''}")
    for name, why in skipped.items():
        print(f"  not printed: {name}: {why}")
    for problem in problems:
        print(f"error: {problem}")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
