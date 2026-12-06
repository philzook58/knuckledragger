import pytest

import kdrag as kd
from kdrag.smt import Int


def test_qed_reports_open_goal():
    # have without by= opens a subgoal; closing only that leaves the main goal,
    # even though the context implies it.
    x = Int("x")
    l = kd.Lemma(x >= 0, assumes=[x > 0])
    l.have(x >= 1)
    l.auto()
    with pytest.raises(ValueError, match=r"1 goal\(s\) still open[\s\S]*x >= 0"):
        l.qed()
