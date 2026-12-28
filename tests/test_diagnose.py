import tempfile

import pytest

import kdrag as kd
import kdrag.config as config
import kdrag.diagnose as diagnose
import kdrag.smt as smt
from kdrag.tactics import _AutoFailure

x = smt.Int("x")
succ = kd.define("diag_succ", [x], x + 1)


def failure() -> _AutoFailure:
    l = kd.Lemma(smt.ForAll([x], succ(x) > x))
    l.fix()
    with pytest.raises(_AutoFailure) as e:
        l.auto()
    return e.value


def test_failure_suggests_missing_definition():
    text = str(failure())
    # goal first, then the failure, then the repair
    assert text.index("⊢ diag_succ(x₀) > x₀") < text.index(
        "❌ auto failed: z3 found a countermodel"
    )
    # named as the Python variable (succ), not the z3 name (diag_succ)
    assert "countermodel\n✅ passes with by=[" in text
    assert text.endswith(".succ.defn]")


def test_diagnosis_can_be_switched_off(monkeypatch):
    monkeypatch.setattr(config, "diagnose", False)
    assert "✅" not in str(failure())


def test_prove_suggests_missing_definition_when_rendered(monkeypatch):
    repair = diagnose.repair
    attempts = []

    def record(*args, **kwargs):
        attempts.append(True)
        return repair(*args, **kwargs)

    monkeypatch.setattr(diagnose, "repair", record)
    with pytest.raises(kd.kernel.SolverFailure) as error:
        kd.prove(smt.ForAll([x], succ(x) > x))
    assert not attempts
    message = str(error.value)
    assert attempts
    assert "prove failed: z3 found a countermodel" in message
    assert "Countermodel:" not in message
    assert message.endswith(".succ.defn]")


def test_prove_shows_candidates_when_no_repair_works():
    with pytest.raises(kd.kernel.SolverFailure) as error:
        kd.prove(succ(x) == x)
    message = str(error.value)
    assert "✅" not in message
    assert "Suggestions:\n" in message
    assert ".succ.defn:" in message


def test_only_the_failed_proof_leaves_a_file(monkeypatch, tmp_path):
    """The attempts to find a suggestion write no files when z3 gives up"""
    lemma = kd.kernel.prove(smt.ForAll([x], x + 1 > x))
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    monkeypatch.setattr(config, "rlimit_per_ms", 1)
    y, z = smt.Ints("y z")
    with pytest.raises(kd.kernel.SolverFailure) as e:
        kd.prove(x * x * x + y * y * y != z * z * z + 33, by=[lemma, kd.axiom(y == y)])
    text = str(e.value)
    (path,) = tmp_path.iterdir()
    assert f"z3 returned unknown (SMT-LIB: {path})" in text
