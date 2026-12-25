import kdrag as kd
import kdrag.smt as smt
import kdrag.contrib.junk_drawer.theories.logic as logic
import kdrag.contrib.junk_drawer.theories.logic.robinson as robinson
import kdrag.contrib.junk_drawer.theories.logic.peano as peano
import pytest
import kdrag.contrib.junk_drawer.theories.logic.intuitionistic as intuit

def test_logic():
    assert True


def test_intuit():
    a = smt.Const("a", intuit.Prop)
    with pytest.raises(kd.kernel.LemmaError):
        excluded_middle = kd.prove(smt.ForAll([a], intuit.monotone(a), intuit.Valid(a | ~a)), by=[intuit.acc_refl, intuit.acc_trans])
    with pytest.raises(kd.kernel.LemmaError):    
        dne = kd.prove(smt.ForAll([a], intuit.monotone(a), intuit.Valid(intuit.Implies(~~a, a))), by=[intuit.acc_refl, intuit.acc_trans])
