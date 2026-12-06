import pytest

import kdrag as kd
import kdrag.theories.int as int_
from kdrag.smt import ForAll, Implies, Int


def test_induct_closes_side_goal_in_context():
    # n >= 0 is a hypothesis, so induct_nat's side condition needs no proof.
    n = Int("n")
    l = kd.Lemma(ForAll(n, Implies(n >= 0, 2 * n >= n)))
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto()  # base case
    l.fix()
    l.auto()  # step case
    l.qed()


def test_auto_without_goals_says_so():
    x = Int("x")
    l = kd.Lemma(x == x)
    l.auto()
    with pytest.raises(ValueError, match="No goals left"):
        l.auto()
