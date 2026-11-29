import pytest

import kdrag as kd
from kdrag import smt


@pytest.mark.parametrize("at_hypothesis", [False, True])
@pytest.mark.parametrize("reverse", [False, True])
def test_rw_records_congruence_from_context_equality(at_hypothesis, reverse):
    x, y = smt.Ints("x y")
    equality = smt.Eq(x, y)
    before, after = (y > 0, x > 0) if reverse else (x > 0, y > 0)
    l = kd.Lemma(smt.Implies(equality, smt.Implies(before, before)))
    l.intro()
    hypothesis = l.intro()
    l.rw(equality, at=hypothesis if at_hypothesis else None, rev=reverse)

    fact = smt.Implies(equality, smt.Eq(before, after))
    assert l.lemmas[-1][fact.get_id()].thm.eq(fact)
    assert (l.ctx[-1] if at_hypothesis else l.goal).eq(after)
    l.auto()
    l.qed()
