import sys
import types

import kdrag as kd
import kdrag.smt as smt
import kdrag.utils as utils
import kdrag.real as real


def test_rank_lemmas_finds_matching_library_lemma():
    x, y = smt.Reals("x y")
    goal = real.abs(x + y) <= real.abs(x) + real.abs(y)
    names = [name for _, name, _ in utils.rank_lemmas(goal)[:10]]
    # Named by its shortest path, which may be a module that star-imports it.
    assert any(name.endswith(".abs_add") for name in names)


def test_suggest_prints_lemma_that_closes_goal(capsys):
    x, y = smt.Reals("x y")
    kd.suggest(real.abs(x + y) <= real.abs(x) + real.abs(y))
    report = capsys.readouterr().out
    assert report.startswith("Suggestions:\n")
    assert "  ✅ " in report


def test_suggest_prints_goal_first(capsys):
    x, y = smt.Reals("x y")
    l = kd.Lemma(smt.ForAll([x, y], real.abs(x + y) <= real.abs(x) + real.abs(y)))
    l.fixes()
    l.suggest()
    out = capsys.readouterr().out
    assert out.index("⊢") < out.index("Suggestions")


n = smt.Int("n")
# Module level, as definitions are; the z3 name differs on purpose.
my_succ = kd.define("sugg_test_succ", [n], n + 1)


def test_definitions_named_by_python_variable():
    names = [name for _, name, _ in utils.rank_lemmas(my_succ(n) > n)[:10]]
    assert any(name.endswith(".my_succ.defn") for name in names)


def test_lemma_db_skips_non_module_entries(monkeypatch):
    # Pyodide puts a JavaScript proxy without a __dict__ in sys.modules["js"].
    class Proxy:
        __slots__ = ()

    monkeypatch.setitem(sys.modules, "fake_js_proxy", Proxy())
    assert utils.lemma_db()


def test_lemma_db_prefers_defining_module_over_all(monkeypatch):
    pf = kd.prove(smt.BoolVal(True))
    for name in ["pkg.all", "pkg.a_longer_module"]:
        mod = types.ModuleType(name)
        mod.lemma = pf
        monkeypatch.setitem(sys.modules, name, mod)
    names = [n for n, p in utils.lemma_db().items() if p is pf]
    assert names == ["pkg.a_longer_module.lemma"]
