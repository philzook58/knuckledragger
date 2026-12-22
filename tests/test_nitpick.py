import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.nitpick import nitpick

x, y = smt.Ints("x y")
List = kd.Inductive("NitList")
List.declare("Nil")
List.declare("Cons", ("hd", smt.IntSort()), ("tl", List))
List = List.create()
a, b = smt.Consts("a b", List)
app = smt.Function("nit_app", List, List, List)
app = kd.define("nit_app", [a, b], smt.If(a.is_Nil, b, List.Cons(a.hd, app(a.tl, b))))
rev = smt.Function("nit_rev", List, List)
rev = kd.define(
    "nit_rev",
    [a],
    smt.If(a.is_Nil, List.Nil, app(rev(a.tl), List.Cons(a.hd, List.Nil))),
)


def test_recursive_definitions_over_a_datatype():
    found = nitpick(smt.ForAll([a, b], rev(app(a, b)) == app(rev(a), rev(b))))
    assert found is not None
    values, refutation = found
    assert [name for name, _ in values] == ["a", "b"]
    assert isinstance(refutation, kd.Proof)
    assert nitpick(smt.ForAll([a], rev(rev(a)) == a), timeout=50) is None


def test_values_of_other_sorts():
    r = smt.Real("r")
    w = smt.BitVec("w", 8)
    f = smt.Array("f", smt.IntSort(), smt.RealSort())
    assert nitpick(smt.ForAll([r], r > 0, r * 3 != 1)) is not None
    assert nitpick(smt.ForAll([w], w + 1 != 0))[0] == [("w", smt.BitVecVal(255, 8))]
    assert nitpick(smt.ForAll([f], f[1] == f[2])) is not None


def test_axiomatized_functions_are_not_refuted():
    f = smt.Function("nit_axiomatized", smt.IntSort(), smt.IntSort())
    kd.axiom(smt.ForAll([x], f(x) > 0))
    assert nitpick(smt.ForAll([x], f(x) > 0)) is None


def test_main_context_gets_no_recursive_functions():
    assert nitpick(smt.ForAll([a], rev(a) == a)) is not None
    # Raises "already defined" if the search left its nit_rev behind.
    z3.RecFunction("nit_rev", List, List)


def test_verification_timeout_is_not_retried(monkeypatch):
    calls = []

    def time_out(*args, timeout, **kwargs):
        calls.append(timeout)
        raise TimeoutError

    monkeypatch.setattr(kd.kernel, "prove", time_out)
    assert nitpick(smt.ForAll([x], x > 3), timeout=50) is None
    assert calls == [50]
