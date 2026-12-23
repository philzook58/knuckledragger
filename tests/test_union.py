import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.smt import ForAll, If, Implies

I, B, R = smt.IntSort(), smt.BoolSort(), smt.RealSort()
BV8 = smt.BitVecSort(8)


def test_union_flattens_dedupes_and_orders():
    assert (I | B) | R == I | (B | R) == R | B | I | B
    assert I | I == I
    assert I | None == None | I == kd.UnionSort(I, kd.Unit)
    assert kd.union_parts(I | None) == (I, kd.Unit)
    with pytest.raises(ValueError):
        kd.UnionSort()
    with pytest.raises(TypeError):
        I | int


def test_cast_and_application_inject():
    x, y = smt.Ints("x y")
    U = I | None
    safe_div = kd.define(
        "safe_div_union", [x, y], If(y == 0, U.cast(None), U.cast(x / y))
    )
    kd.prove(ForAll([x], safe_div(x, 0) == None), by=[safe_div.defn])  # noqa: E711
    kd.prove(
        ForAll([x, y], Implies(y != 0, safe_div(x, y) == U.cast(x / y))),
        by=[safe_div.defn],
    )
    u = smt.Const("u", U)
    get_or = kd.define("get_or_union", [u, x], If(u.is_Int, u.val_Int, x))
    kd.prove(get_or(3, 0) == 3, by=[get_or.defn])
    kd.prove(get_or(None, 0) == 0, by=[get_or.defn])
    kd.prove(ForAll([y], get_or(y, 0) == y), by=[get_or.defn])


def test_eq_none_is_not_vacuous():
    u = smt.Const("u", I | None)
    assert (u == None).eq(u == (I | None).None_)  # noqa: E711
    assert (u != None).eq(u != (I | None).None_)  # noqa: E711
    # z3py's `== None` is Python False, which made this provable as Implies(False, ...)
    with pytest.raises(kd.kernel.LemmaError):
        kd.prove(Implies(u == None, smt.BoolVal(False)))  # noqa: E711
    # a union without a None summand keeps z3py's behaviour
    w = smt.Const("w", I | B)
    assert (w == None) is False  # noqa: E711
    assert None not in [w]


def test_literals_check_against_summands():
    r = smt.Const("r", R | None)
    assert (r == 3).arg(1).eq((R | None).Real(smt.RealVal(3)))
    b = smt.Const("b", BV8 | None)
    kd.prove(ForAll([b], Implies(b == 3, b != None)))  # noqa: E711
    u = smt.Const("u", I | None)
    for v in [True, 3.0, "3"]:
        with pytest.raises(TypeError, match="not a value of exactly one summand"):
            u == v
    with pytest.raises(TypeError):
        b == True  # noqa: E712
    with pytest.raises(TypeError):
        smt.Const("w", R | BV8) == 3  # Real or BitVec?


def test_widening_is_linear():
    c, d = smt.Bools("c d")
    x = smt.Int("x")
    V = I | None
    U = I | smt.StringSort() | None
    e = kd.union_cast(U, If(c, V.cast(None), If(d, V.cast(x), smt.Const("v", V))))
    assert e.sort() == U
    # the If is widened through its branches; only the opaque `v` is split by cases
    assert str(e).count(str(x)) == 1


def test_union_widens_into_larger_union():
    u = smt.Const("u", I | None)
    U = I | B | None
    v = smt.Const("v", U)
    kd.prove(
        ForAll([u], Implies(u.is_Int, (v == U.cast(u)) == (v == U.cast(u.val_Int))))
    )


def test_summands_are_exact():
    # z3py has Bool <: Int; lifting it would make Int | Bool | None a subsort of Int | None too
    U = I | None
    with pytest.raises(TypeError, match="not a summand"):
        U.cast(smt.Bool("b"))
    with pytest.raises(TypeError, match="not a summand"):
        U.cast(smt.Real("r"))
    with pytest.raises(TypeError, match="not a summand"):
        U.cast(smt.Const("v", B | None))
