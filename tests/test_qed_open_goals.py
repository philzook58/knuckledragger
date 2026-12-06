import pytest

import kdrag as kd
from kdrag.smt import Int


def test_qed_reports_open_goal():
    # have without by= opens a subgoal; closing only that leaves the main goal.
    x = Int("x")
    l = kd.Lemma(x >= 2, assumes=[x > 0])
    l.have(x >= 1)
    l.auto()
    with pytest.raises(ValueError, match=r"1 goal\(s\) still open[\s\S]*x >= 2"):
        l.qed()


def test_qed_still_discharges_implied_open_goal():
    # An open goal that the context implies is closed by qed, as before.
    x = Int("x")
    l = kd.Lemma(x >= 0, assumes=[x > 0])
    l.have(x >= 1)
    l.auto()
    l.qed()
