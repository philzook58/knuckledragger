from kdrag import axiom, define, prove, smt
from tools.consistency import check, components, leaves, sine


def test_finds_planted_contradiction_in_its_component():
    x = smt.Int("x")
    f = smt.Function("cons_test_f", smt.IntSort(), smt.IntSort())
    c = smt.Int("cons_test_c")
    g = smt.Function("cons_test_g", smt.IntSort(), smt.IntSort())
    db = {
        "pos": axiom(smt.ForAll([x], f(x) > 0)),
        "neg": axiom(f(c) < 0),
        "other": axiom(smt.ForAll([x], g(x) == x)),
    }
    risky, _ = leaves(db)
    groups = {frozenset(fact.name for fact in group) for group in components(risky)}
    assert groups == {frozenset({"pos", "neg"}), frozenset({"other"})}
    bad = next(g for g in components(risky) if len(g) == 2)
    res, core, _ = check(bad, rlimit=1_000_000, timeout=5000)
    assert res == "unsat" and sorted(core) == ["neg", "pos"]
    other = next(g for g in components(risky) if len(g) == 1)
    assert check(other, rlimit=1_000_000, timeout=5000)[0] == "sat"


def test_proved_lemmas_are_not_leaves_and_sine_reaches_definitions():
    x = smt.Int("x")
    double = define("cons_test_double", [x], x + x)
    lemma = prove(smt.ForAll([x], double(x) == 2 * x), by=[double.defn])
    seed = axiom(smt.ForAll([x], double(x) > x))
    risky, lemmas = leaves({"lemma": lemma, "seed": seed})
    assert {f.kind for f in risky} == {"axiom", "definition"}
    assert [f.name for f in lemmas] == ["lemma"]
    seed_fact = next(f for f in risky if f.name == "seed")
    chosen = {f.name for f in sine(seed_fact, risky + lemmas, depth=2, cap=10)}
    assert "seed" in chosen and "lemma" in chosen
    # x + x > x fails at x = 0
    assert check(sine(seed_fact, risky, 2, 10), 1_000_000, 5000)[0] == "unsat"
