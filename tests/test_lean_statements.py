"""Does Lean read the printed statements the way kdrag means them?"""

import importlib.util
import shutil
import subprocess
from pathlib import Path

import pytest
import z3

import kdrag as kd
import kdrag.contrib.lean as lean_printer
import kdrag.smt as smt

ROOT = Path(__file__).parent.parent
spec = importlib.util.spec_from_file_location(
    "lean_statements", ROOT / "tools/lean_statements.py"
)
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

x, y, z = smt.Ints("x y z")
like_x = smt.Int("x!1")  # printed as `x` too
P = smt.Array("P", smt.IntSort(), smt.BoolSort())
f = kd.define("lean_test_f", [P, x], smt.Or(P[x], smt.Exists([y], y > x, P[y])))
STATEMENTS = {
    "names": smt.ForAll([x, like_x], x - like_x <= 0),
    "nested_names": smt.ForAll([x], smt.Exists([like_x], x < like_x)),
    "literals": smt.IntVal(2) - smt.IntVal(3) < smt.IntVal(0),
    "minus": smt.ForAll([x, y, z], x - (y - z) == -(x + y) * -2),
    "trailing": smt.ForAll([x], smt.Implies(x > 0, smt.ForAll([y], y > x)) == (x > 1)),
    "booleans": smt.ForAll([P, x], smt.Implies(smt.Not(P[x]), f(P, x) == P[x + 1])),
    "lambda": smt.ForAll([x], f(smt.Lambda([y], smt.And(y > x, y < 3, y != x)), x)),
    "nary": smt.ForAll(
        [x, y], smt.Or(x < y, x == y, smt.If(x > 9, x, y) > smt.Sum(x, y, x))
    ),
}


@pytest.fixture
def understood(tmp_path):
    """The names of the statements that Lean reads right."""
    if shutil.which("lake") is None:
        pytest.skip("needs lake")
    lean = shutil.copytree(
        tool.LEAN, tmp_path / "lean", ignore=shutil.ignore_patterns(".lake")
    )
    (lean / "Proofs/Int.lean").write_text("import Statements\n")

    def run():
        out = lean_printer.Statements()
        for name, thm in STATEMENTS.items():
            out.statement(f"test.{name}", thm)
        (lean / "Statements.lean").write_text(tool.source(out))
        subprocess.run(["lake", "build", "-q"], cwd=lean, check=True)
        done = subprocess.run(
            ["lake", "env", "lean", "Check.lean"],
            cwd=lean,
            check=True,
            capture_output=True,
            text=True,
        )
        read = {
            n: s
            for k, n, s in (r.split(" ", 2) for r in done.stdout.splitlines())
            if k == "READ"
        }
        return {
            n.split(".")[-2]
            for n, meaning in out.meanings.items()
            if tool.understood(out, meaning, read.get(f"kdrag.{n}", ""))
        }

    return run


def test_statements_read_back(understood):
    assert understood() == {"lean_test_f", *STATEMENTS}


def test_printer_bugs_are_noticed(understood, monkeypatch):
    # Two variables with one name, `x - (y - z)` without parentheses, and `>=` for `>`
    monkeypatch.setattr(
        lean_printer.Statements,
        "fresh",
        lambda self, names, env: env + [n.split("!")[0] for n in names],
    )
    monkeypatch.setitem(lean_printer.INFIX, z3.Z3_OP_SUB, ("-", 65, 65, 65))
    monkeypatch.setitem(lean_printer.INFIX, z3.Z3_OP_GT, ("≥", 50, 51, 51))
    assert understood() == {"booleans"}  # it has no `-` or `>`
