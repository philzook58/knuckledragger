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


def test_if_joins_only_none_and_unions():
    x, y = smt.Ints("x y")
    c = smt.Bool("c")
    assert If(y == 0, None, x / y).sort() == I | None
    assert If(c, smt.Const("u", I | None), smt.Bool("b")).sort() == I | B | None
    # comparable sorts keep z3's coercions
    assert If(c, x, smt.Real("r")).sort() == R
    # two unrelated sorts are still a sort error, not a union
    with pytest.raises(smt.Z3Exception):
        If(c, x, smt.StringVal("err"))


def test_eq_and_application_inject():
    x, y = smt.Ints("x y")
    safe_div = kd.define("safe_div_union", [x, y], If(y == 0, None, x / y))
    kd.prove(ForAll([x], safe_div(x, 0) == None), by=[safe_div.defn])  # noqa: E711
    kd.prove(
        ForAll([x, y], Implies(y != 0, safe_div(x, y) == x / y)), by=[safe_div.defn]
    )
    kd.prove(
        ForAll([x, y], Implies(y != 0, safe_div(x, y) != None)),  # noqa: E711
        by=[safe_div.defn],
    )
    u = smt.Const("u", I | None)
    get_or = kd.define("get_or_union", [u, x], If(u.is_Int, u.val_Int, x))
    kd.prove(get_or(3, 0) == 3, by=[get_or.defn])
    kd.prove(get_or(None, 0) == 0, by=[get_or.defn])
    kd.prove(ForAll([y], get_or(y, 0) == y), by=[get_or.defn])


def test_eq_none_is_not_vacuous():
    x, y = smt.Ints("x y")
    safe_div = kd.define("safe_div_vacuous", [x, y], If(y == 0, None, x / y))
    # z3py's `== None` is Python False, which made this provable as Implies(False, ...)
    thm = Implies(safe_div(1, 0) == None, smt.BoolVal(False))  # noqa: E711
    with pytest.raises(kd.kernel.LemmaError):
        kd.prove(thm, by=[safe_div.defn(1, 0)])


def test_literals_check_against_summands():
    r = smt.Const("r", R | None)
    assert (r == 3).arg(1).eq((R | None).Real(smt.RealVal(3)))
    b = smt.Const("b", BV8 | None)
    kd.prove(ForAll([b], Implies(b == 3, b != None)))  # noqa: E711


def test_literals_keep_their_sort():
    u = smt.Const("u", I | None)
    for v in [True, 3.0, "3"]:
        with pytest.raises(TypeError, match="not a value of exactly one summand"):
            u == v
    b = smt.Const("b", BV8 | None)
    with pytest.raises(TypeError):
        b == True  # noqa: E712
    with pytest.raises(TypeError):
        smt.Const("w", R | BV8) == 3  # Real or BitVec?


def test_none_on_union_without_none():
    u = smt.Const("u", I | B)
    assert (u == None) is False  # noqa: E711
    assert None not in [u]


def test_if_literal_next_to_union():
    c = smt.Bool("c")
    u = smt.Const("u", I | None)
    assert If(c, u, 3).sort() == I | None
    assert If(c, u, "err").sort() == I | smt.StringSort() | None
    assert If(c, "err", u).sort() == I | smt.StringSort() | None


def test_widening_is_linear():
    c, d = smt.Bools("c d")
    x = smt.Int("x")
    s = smt.Const("s", smt.StringSort() | None)
    e = If(c, None, If(d, x, s))
    assert e.sort() == I | smt.StringSort() | None
    # the inner If is widened through its branches; only the opaque `s` is split by cases
    assert str(e).count(str(x)) == 1


def test_union_widens_into_larger_union():
    u = smt.Const("u", I | None)
    v = smt.Const("v", I | B | None)
    kd.prove(ForAll([u], Implies(u.is_Int, (v == u) == (v == u.val_Int))))
    kd.prove(ForAll([u], (u == v) == (v == u)))


def test_summands_are_exact():
    # z3py has Bool <: Int; lifting it would make Int | Bool | None a subsort of Int | None too
    u = smt.Const("u", I | None)
    with pytest.raises(TypeError, match="not a summand"):
        u == smt.Bool("b")
    with pytest.raises(TypeError, match="not a summand"):
        u == smt.Real("r")
    with pytest.raises(TypeError, match="not a summand"):
        u == smt.Const("v", B | None)
