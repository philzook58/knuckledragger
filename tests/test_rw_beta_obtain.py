import pytest

import kdrag as kd
import kdrag.smt as smt

x, y = smt.Ints("x y")
h = smt.Function("rwb_h", smt.IntSort(), smt.IntSort())
# The right side is a lambda applied to the bound variable, like elem_sep's P[x].
h_def = kd.axiom(smt.ForAll([x], h(x) == smt.Lambda([y], y + 1)[x]))


def test_rw_beta_reduces():
    l = kd.Lemma(h(3) == 4)
    l.rw(h_def)
    assert l.top_goal().goal.eq(smt.IntVal(3) + 1 == 4)
    l.auto()
    l.qed()


def test_rw_beta_off():
    l = kd.Lemma(h(3) == 4)
    l.rw(h_def, beta=False)
    assert kd.rewrite.has_beta_redex(l.top_goal().goal)


def test_rw_beta_at_hypothesis():
    l = kd.Lemma(smt.Implies(h(3) == y, y == 4))
    hyp = l.intro()
    l.rw(h_def, at=hyp)
    assert l.top_goal().ctx[0].eq(smt.IntVal(3) + 1 == y)


def test_obtain_by_proves_then_opens():
    l = kd.Lemma(smt.Implies(y > 0, smt.Exists([x], x > y)))
    l.intro()
    w, fact = l.obtain(smt.Exists([x], x == y + 1), by=[])
    assert fact.eq(w == y + 1)
    l.exists(w)
    l.auto()
    l.qed()


def test_obtain_without_by_needs_context():
    l = kd.Lemma(smt.Implies(y > 0, smt.Exists([x], x > y)))
    l.intro()
    with pytest.raises(KeyError):
        l.obtain(smt.Exists([x], x == y + 1))
