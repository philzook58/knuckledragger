import shutil

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.solvers import VampireSolver, EProverSolver
from importlib.util import find_spec

needs_vampire = pytest.mark.skipif(not find_spec("vampire"), reason="vampire required")
needs_eprover = pytest.mark.skipif(not find_spec("eprover"), reason="eprover required")


@pytest.mark.parametrize(
    "solver",
    [
        "z3",
        pytest.param("vampire", marks=needs_vampire),
        pytest.param("eprover", marks=needs_eprover),
        pytest.param(VampireSolver, marks=needs_vampire),
        pytest.param(EProverSolver, marks=needs_eprover),
        pytest.param(
            "cvc5",
            marks=pytest.mark.skipif(not shutil.which("cvc5"), reason="cvc5 required"),
        ),
    ],
)
def test_prove_with_solver(solver):
    p, q = smt.Bools("p q")
    thm = smt.Implies(smt.And(p, q), p)
    assert kd.prove(thm, solver=solver).thm.eq(thm)
    with pytest.raises(kd.kernel.SolverFailure, match="found a countermodel"):
        kd.prove(smt.BoolVal(False), solver=solver)


def test_prove_rejects_unknown_solver_name():
    with pytest.raises(ValueError, match="Unknown solver 'vamprie'"):
        kd.prove(smt.BoolVal(True), solver="vamprie")
