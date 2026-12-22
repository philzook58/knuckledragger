import pytest
import z3

from kdrag import kernel


def test_z3_kernel_reuses_private_context(monkeypatch):
    solvers = []
    check = z3.Solver.check

    def record_check(solver, *assumptions):
        solvers.append(solver)
        return check(solver, *assumptions)

    monkeypatch.setattr(z3.Solver, "check", record_check)
    x = z3.Int("kernel_context_x")
    lemma = kernel.axiom(x > 2)
    thm = x > 0
    pf = kernel.prove(thm, by=iter([lemma]))
    assert pf.thm is thm
    assert pf.reason == ["prove", lemma]

    with pytest.raises(kernel.SolverFailure) as error:
        kernel.prove(thm, solver="z3")
    _, _, model = error.value.args
    assert model.ctx is x.ctx
    assert z3.is_false(model.eval(thm))

    first, second = solvers
    assert first is not second
    assert first.ctx is second.ctx
    assert first.ctx is not x.ctx


def test_z3_kernel_rejects_mixed_contexts():
    p = z3.Bool("kernel_context_p", ctx=z3.Context())
    q = z3.Bool("kernel_context_p", ctx=z3.Context())
    with pytest.raises(z3.Z3Exception, match="Context mismatch"):
        kernel.prove(p, by=kernel.axiom(q))


def test_z3_kernel_keeps_recursive_definitions_separate():
    for value in (1, 2):
        sort = z3.IntSort(z3.Context())
        f = z3.RecFunction("kernel_context_rec", sort, sort)
        x = z3.Const("x", sort)
        z3.RecAddDefinition(f, [x], x + value)
        kernel.prove(f(0) == value)
        with pytest.raises(kernel.SolverFailure):
            kernel.prove(f(0) == 3 - value)


def test_z3_kernel_sees_a_late_recursive_definition():
    sort = z3.IntSort(z3.Context())
    f = z3.RecFunction("kernel_context_late_rec", sort, sort)
    x = z3.Const("x", sort)
    # Translating even an unrelated theorem can import the bare declaration.
    kernel.prove(x == x)
    z3.RecAddDefinition(f, [x], x + 1)
    kernel.prove(f(0) == 1)
