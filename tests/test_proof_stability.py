from tools.proof_stability import fingerprint, report


def test_goal_fingerprint_preserves_variable_identity():
    assert fingerprint("(> x!12 x!85)") == fingerprint("(> x!2 x!7)")
    assert fingerprint("(> x!12 x!85)") != fingerprint("(> x!12 x!12)")


def test_report_aligns_reordered_checks_and_skips_ambiguous_ones(tmp_path):
    def check(goal, seconds):
        return {
            "site": ["kdrag.theories.example:12:proof"],
            "goal_hash": fingerprint(goal),
            "goal": goal,
            "seconds": seconds,
            "resources": 100,
        }

    first = {
        "checks": [check("slow", 0.01), check("ambiguous", 0.01), check("fast", 0.001)]
    }
    second = {
        "checks": [
            check("fast", 0.002),
            check("ambiguous", 0.4),
            check("slow", 0.3),
            check("ambiguous", 0.01),
        ]
    }
    third = {"checks": [check("fast", 0.001), check("slow", 0.02)]}
    report({"first": first, "second": second, "third": third}, tmp_path)
    summary = (tmp_path / "summary.md").read_text()
    assert "Compared 2 checks" in summary
    assert "Skipped 1 unmatched or ambiguous" in summary
    assert "Timing outliers: 1" in summary
    assert "Goal excerpt: slow" in summary
    assert "Goal excerpt: ambiguous" not in summary
