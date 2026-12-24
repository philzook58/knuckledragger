import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag import UnionSort, union_cast
from kdrag.smt import ForAll, If, Implies

I, B, R = smt.IntSort(), smt.BoolSort(), smt.RealSort()
BV8 = smt.BitVecSort(8)


def test_union_flattens_dedupes_and_orders():
    assert UnionSort(UnionSort(I, B), R) == UnionSort(R, UnionSort(B, I), B)
    assert UnionSort(I, I) == I
    assert UnionSort(None, I) == UnionSort(I, kd.Unit)
    assert kd.union_parts(UnionSort(I, None)) == (I, kd.Unit)
    assert kd.union_parts(I) == (I,)
    with pytest.raises(ValueError):
        UnionSort()


def test_a_name_does_not_make_a_union():
    T = kd.Inductive("Union2_Mine_Yours")
    T.declare("Mine", ("mine", I))
    T.declare("Yours", ("yours", I))
    T = T.create()
    assert not kd.is_union_sort(T)
    # so it is one summand, not two
    assert set(kd.union_parts(UnionSort(T, None))) == {T, kd.Unit}


def test_option_style_function():
    x, y = smt.Ints("x y")
    U = UnionSort(I, None)
    safe_div = kd.define(
        "safe_div_union", [x, y], If(y == 0, U.None_, union_cast(U, x / y))
    )
    kd.prove(ForAll([x], safe_div(x, 0) == U.None_), by=[safe_div.defn])
    kd.prove(
        ForAll([x, y], Implies(y != 0, safe_div(x, y) == U.Int(x / y))),
        by=[safe_div.defn],
    )


def test_literals_check_against_summands():
    U = UnionSort(R, None)
    assert union_cast(U, 3).eq(U.Real(smt.RealVal(3)))
    assert union_cast(UnionSort(BV8, None), 3).arg(0).eq(smt.BitVecVal(3, 8))
    for v in [True, 3.0, "3"]:
        with pytest.raises(TypeError, match="not a value of exactly one summand"):
            union_cast(UnionSort(I, None), v)
    with pytest.raises(TypeError):
        union_cast(UnionSort(BV8, None), True)
    with pytest.raises(TypeError):
        union_cast(UnionSort(R, BV8), 3)  # Real or BitVec?


def test_widening_is_linear():
    c, d = smt.Bools("c d")
    x = smt.Int("x")
    V = UnionSort(I, None)
    U = UnionSort(I, smt.StringSort(), None)
    e = union_cast(U, If(c, V.None_, If(d, V.Int(x), smt.Const("v", V))))
    assert e.sort() == U
    # the If is widened through its branches; only the opaque `v` is split by cases
    assert str(e).count(str(x)) == 1


def test_union_widens_into_larger_union():
    u = smt.Const("u", UnionSort(I, None))
    U = UnionSort(I, B, None)
    kd.prove(ForAll([u], Implies(u.is_Int, union_cast(U, u) == U.Int(u.val_Int))))
    kd.prove(ForAll([u], Implies(u.is_None_, union_cast(U, u) == U.None_)))


def test_summands_are_exact():
    # z3py has Bool <: Int; lifting it would make Int | Bool | None a subsort of Int | None too
    U = UnionSort(I, None)
    for e in [smt.Bool("b"), smt.Real("r"), smt.Const("v", UnionSort(B, None))]:
        with pytest.raises(TypeError, match="not a summand"):
            union_cast(U, e)
