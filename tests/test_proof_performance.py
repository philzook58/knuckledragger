from tools.proof_performance import render


def sample(wall, checks):
    return {
        "plain": {"seconds": wall, "modules": 10},
        "traced": {
            "checks": [
                {
                    "seconds": seconds,
                    "proof": {"name": "example", "location": "example.py#L1"},
                }
                for seconds in checks
            ]
        },
    }


def test_small_deltas_only_appear_in_the_summary():
    before = [sample(2, [0.03, 0.02])] * 3
    after = [sample(2.06, [0.03, 0.02])] * 3
    summary, comment = render({"base": before, "head": after})
    assert "example`: 50 ms" in summary
    assert not comment


def test_theorem_regression_sums_its_checks():
    before = [sample(2, [0.03, 0.02])] * 3
    after = [sample(2, [0.09, 0.08])] * 3
    _, comment = render({"base": before, "head": after})
    assert "Largest theorem regressions" in comment
    assert "50 → 170 ms" in comment
