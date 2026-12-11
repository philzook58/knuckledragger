import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.solvers import VampireSolver, EProverSolver


@pytest.mark.parametrize(
    "solver",
    [
        "z3",
        "vampire",
        "eprover",
        VampireSolver,
        EProverSolver,
        "cvc5",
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
