from kdrag import axiom, define, prove, smt
from tools.consistency import check, export, groups


def test_groups_seed_axioms_but_not_proved_lemmas():
    x = smt.Int("x")
    double = define("cons_test_double", [x], x + x)
    lemma = prove(smt.ForAll([x], double(x) == 2 * x), by=[double.defn])
    bad = axiom(smt.ForAll([x], double(x) > x))
    facts, seeds = groups({"m.lemma": lemma, "m.bad": bad})["m"]
    assert {"m.lemma", "m.bad"} <= facts.keys()
    assert seeds == ["m.bad"]


def test_finds_planted_contradiction_with_its_core():
    x = smt.Int("x")
    f = smt.Function("cons_test_f", smt.IntSort(), smt.IntSort())
    c, d = smt.Ints("cons_test_c cons_test_d")
    facts = {
        "pos": smt.ForAll([x], f(x) > 0),
        "neg": f(c) < 0,
        "other": d > 3,
    }
    r = check(facts, timeout=5, cores=1, seeds=frozenset(["neg"]))
    assert r["status"] == "Unsatisfiable"
    assert r["used"] == ["neg", "pos"]
    assert r["z3"] == "unsat"


def test_consistent_facts_are_not_unsat():
    # Vampire 5.1.0 refutes this under uwa (knuckledragger#225)
    x, y = smt.Reals("x y")
    exp, ln = (smt.Function(n, smt.RealSort(), smt.RealSort()) for n in ["exp", "ln"])
    max2 = smt.Function("max2", smt.RealSort(), smt.RealSort(), smt.RealSort())
    e = smt.Array("e", smt.RealSort(), smt.RealSort())
    facts = {
        "exp_ge": smt.ForAll([x], exp(x) >= 1 + x),
        "ln_exp": smt.ForAll([x], ln(exp(x)) == x),
        "ln_one": ln(1) == 0,
        "exp_ln": smt.ForAll([x], smt.Implies(x > 0, exp(ln(x)) == x)),
        "e": smt.ForAll([x], e[x] == exp(x)),
        "max": smt.ForAll([x, y], max2(x, y) == smt.If(x >= y, x, y)),
    }
    assert check(facts, timeout=3, cores=1)["status"] != "Unsatisfiable"


def test_export_renames_reserved_symbols_and_lifts_lambdas():
    x = smt.Int("x")
    to_int = smt.Function("to_int", smt.IntSort(), smt.IntSort())
    k = smt.K(smt.IntSort(), smt.IntVal(1))
    thm = smt.ForAll([x], to_int(x) == k[x], patterns=[to_int(x)])
    text, dropped = export({"t": thm, "s": smt.Length(smt.Unit(x)) == 1})
    assert "declare-fun to_int" not in text and "user_to_int" in text
    assert "lambda" not in text and "as const" not in text
    assert dropped == ["s"]
