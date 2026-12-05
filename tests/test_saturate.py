import pytest

import kdrag as kd
import kdrag.rewrite as rw
import kdrag.smt as smt

S = smt.DeclareSort("SatS")
f, g, h, A, B, C, x = smt.Consts("f g h A B C x", S)
fun = smt.Function("sat_fun", S, S, S, smt.BoolSort())  # f : A → B
mem = smt.Function("sat_mem", S, S, smt.BoolSort())
comp = smt.Function("sat_comp", S, S, S)
app = smt.Function("sat_app", S, S, S)

# Uninterpreted, so the rules are axioms; they only exercise the matching.
comp_fun = kd.axiom(
    smt.ForAll(
        [f, g, A, B, C],
        fun(f, A, B),
        fun(g, B, C),
        fun(comp(g, f), A, C),
        patterns=[smt.MultiPattern(comp(g, f), fun(f, A, B), fun(g, B, C))],
    )
)
app_comp = kd.axiom(
    smt.ForAll(
        [f, g, A, B, C, x],
        fun(f, A, B),
        fun(g, B, C),
        mem(x, A),
        app(comp(g, f), x) == app(g, app(f, x)),
    )
)


def test_saturate_matches_pattern_facts():
    # comp(g, f) comes from the goal's terms, fun(f, A, B) and fun(g, B, C) from the facts.
    facts = [fun(f, A, B), fun(g, B, C)]
    insts = rw.saturate(facts, [comp(g, f)], [comp_fun])
    assert [rw.horn_head(i).eq(fun(comp(g, f), A, C)) for i in insts] == [True]


def test_saturate_chains_rounds():
    facts = [fun(f, A, B), fun(g, B, C), fun(h, C, A)]
    insts = rw.saturate(facts, [comp(h, comp(g, f))], [comp_fun])
    heads = [rw.horn_head(i) for i in insts]
    assert heads[-1].eq(fun(comp(h, comp(g, f)), A, A))


def test_saturate_needs_hypotheses():
    assert rw.saturate([fun(f, A, B)], [comp(g, f)], [comp_fun]) == []


def test_tactics_saturate_then_rewrite():
    l = kd.Lemma(
        smt.Implies(
            smt.And(fun(f, A, B), fun(g, B, C), fun(h, C, A), mem(x, A)),
            app(comp(h, comp(g, f)), x) == app(h, app(g, app(f, x))),
        )
    )
    l.intro()
    assert len(l.saturate(comp_fun)) == 2
    l.rewrite(app_comp)
    assert l.top_goal().goal.eq(app(h, app(g, app(f, x))) == app(h, app(g, app(f, x))))
    l.auto()
    l.qed()


def test_rewrite_reports_no_progress():
    l = kd.Lemma(smt.Implies(fun(f, A, B), app(comp(g, f), x) == app(g, app(f, x))))
    l.intro()
    # fun(g, B, C) and mem(x, A) are not in the context, so app_comp cannot fire.
    with pytest.raises(ValueError, match="no progress"):
        l.rewrite(app_comp)
