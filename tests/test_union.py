import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.smt import ForAll, If, Implies

I, B, R = smt.IntSort(), smt.BoolSort(), smt.RealSort()


def test_union_flattens_dedupes_and_orders():
    assert (I | B) | R == I | (B | R) == R | B | I | B
    assert I | I == I
    assert I | None == None | I == kd.UnionSort(I, kd.Unit)
    assert kd.union_parts(I | None) == (I, kd.Unit)


def test_if_joins_unrelated_sorts():
    x, y = smt.Ints("x y")
    assert If(y == 0, None, x / y).sort() == I | None
    assert If(y == 0, x, smt.StringVal("div by zero")).sort() == I | smt.StringSort()
    # comparable sorts keep z3's coercions
    assert If(y == 0, x, smt.Real("r")).sort() == R
    assert If(y == 0, x, 3).sort() == I


def test_eq_and_application_inject():
    x, y = smt.Ints("x y")
    safe_div = kd.define("safe_div_union", [x, y], If(y == 0, None, x / y))
    kd.prove(ForAll([x], safe_div(x, 0).is_None_), by=[safe_div.defn])
    kd.prove(
        ForAll([x, y], Implies(y != 0, safe_div(x, y) == x / y)), by=[safe_div.defn]
    )
    u = smt.Const("u", I | None)
    get_or = kd.define("get_or_union", [u, x], If(u.is_Int, u.val_Int, x))
    kd.prove(get_or(3, 0) == 3, by=[get_or.defn])
    kd.prove(ForAll([y], get_or(y, 0) == y), by=[get_or.defn])


def test_union_widens_into_larger_union():
    u = smt.Const("u", I | None)
    v = smt.Const("v", I | B | None)
    kd.prove(ForAll([u], Implies(u.is_Int, (v == u) == (v == u.val_Int))))
    with pytest.raises(smt.Z3Exception):
        u == v.val_Bool  # Bool is not a summand of Int | None


def test_summands_are_exact():
    # z3py has Bool <: Int; lifting it would make Int | Bool | None a subsort of Int | None too
    u = smt.Const("u", I | None)
    with pytest.raises(TypeError, match="not a summand"):
        (I | None).cast(smt.Bool("b"))
    with pytest.raises(smt.Z3Exception):
        u == smt.Real("r")
