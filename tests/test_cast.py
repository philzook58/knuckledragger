import pytest

from kdrag import Complex, Struct, TupleSort, prove, seq, tuple_
from kdrag.smt import (
    Array,
    ArraySort,
    BitVec,
    BitVecSort,
    BitVecVal,
    BoolSort,
    BoolVal,
    Concat,
    Const,
    DeclareSort,
    Empty,
    EmptySet,
    ForAll,
    Implies,
    Int,
    Ints,
    IntSort,
    K,
    Lambda,
    Length,
    Real,
    RealSort,
    RealVal,
    SeqSort,
    SetAdd,
    SetSort,
    StringSort,
    StringVal,
    ToReal,
    Unit,
)
from kdrag.cast import cast, cast_table, coercion, join, synth, zero
from kdrag.solvers.symunion import py2expr


def test_contextual_sequence_cast_handles_empty_and_numeric_literals():
    sort = SeqSort(RealSort())
    assert cast(sort, []).eq(Empty(sort))
    prove(cast(sort, [1, 2]) == seq(RealVal(1), RealVal(2)))
    assert cast(sort, [1]).sort() == sort
    prove(cast(sort, [1, 2.5]) == seq(RealVal(1), RealVal("5/2")))


def test_nested_sequence_cast_uses_the_expected_inner_sort():
    inner = SeqSort(IntSort())
    outer = SeqSort(inner)
    prove(cast(outer, [[], [1]]) == Concat(Unit(Empty(inner)), Unit(seq(1))))


def test_custom_conversion_is_shared_by_direct_cast_and_concatenation(monkeypatch):
    sort = SeqSort(IntSort())
    xs = Const("xs", sort)
    replacement = seq(42)
    monkeypatch.setitem(cast_table, (sort, list), lambda _: replacement)
    assert cast(sort, [1]).eq(replacement)
    assert ([1] + xs).eq(Concat(replacement, xs))
    assert (xs + []).eq(Concat(xs, replacement))
    assert py2expr([1]).eq(replacement)


def test_custom_element_cast_is_used_inside_sequence_cast(monkeypatch):
    element = DeclareSort("CastTestElement")
    value = Const("value", element)
    monkeypatch.setitem(cast_table, (element, int), lambda _: value)
    assert cast(SeqSort(element), [1]).eq(Unit(value))


def test_inference_preserves_list_and_tuple_distinction():
    prove(py2expr([1, 2]) == seq(1, 2))
    assert py2expr((1, 2, 3)).eq(tuple_(1, 2, 3))
    prove(py2expr([(1, 2), (3, 4)]) == seq(tuple_(1, 2), tuple_(3, 4)))
    with pytest.raises(ValueError, match="empty list"):
        py2expr([])
    with pytest.raises(TypeError, match="explicit sequence cast"):
        py2expr([1, "a"])


def test_bad_element_reports_the_position():
    with pytest.raises(TypeError, match="list element 1 must have sort Int"):
        cast(SeqSort(IntSort()), [1, Real("bad")])


def test_exprs_coerce_but_do_not_narrow():
    n = Int("n")
    assert cast(RealSort(), n).eq(ToReal(n))
    with pytest.raises(TypeError, match="No coercion from Real to Int"):
        cast(IntSort(), Real("r"))
    with pytest.raises(TypeError, match="No coercion"):
        cast(BitVecSort(16), BitVec("b", 8))


def test_array_coercion_is_contravariant_in_the_domain():
    a = Array("a", RealSort(), IntSort())
    i = Int("i")
    b = cast(ArraySort(IntSort(), RealSort()), a)
    prove(ForAll([i], b[i] == ToReal(a[ToReal(i)])))
    assert coercion(ArraySort(RealSort(), IntSort()), ArraySort(RealSort(), RealSort()))
    assert (
        coercion(ArraySort(IntSort(), IntSort()), ArraySort(RealSort(), IntSort()))
        is None
    )


def test_sequence_and_tuple_coercions_are_covariant():
    xs = Const("xs", SeqSort(IntSort()))
    ys = cast(SeqSort(RealSort()), xs)
    prove(Implies(Length(xs) > 0, ys[0] == ToReal(xs[0])))
    t = Const("t", TupleSort(IntSort(), BoolSort()))
    u = cast(TupleSort(RealSort(), BoolSort()), t)
    prove(u._0 == ToReal(t._0))


def test_literals_broadcast_and_functions_check_against_arrays():
    i, j = Ints("i j")
    assert cast(ArraySort(IntSort(), RealSort()), 0).eq(K(IntSort(), RealVal(0)))
    f = cast(ArraySort(IntSort(), IntSort(), IntSort()), 3)
    prove(ForAll([i, j], f[i, j] == 3))
    assert cast(SetSort(RealSort()), {1}).eq(SetAdd(EmptySet(RealSort()), RealVal(1)))
    g = cast(ArraySort(IntSort(), RealSort()), lambda x: x + 1)
    prove(ForAll([i], g[i] == ToReal(i) + 1))


def test_records_from_tuples_and_dicts():
    point = Struct("CastTestPoint", ("x", IntSort()), ("y", RealSort()))
    assert cast(point, (1, 2)).eq(point.constructor(0)(1, RealVal(2)))
    assert cast(point, {"y": 2, "x": 1}).eq(point.constructor(0)(1, RealVal(2)))
    with pytest.raises(TypeError, match="has fields"):
        cast(point, {"x": 1})


def test_zero():
    mem = ArraySort(BitVecSort(32), BitVecSort(8))
    assert zero(mem).eq(K(BitVecSort(32), BitVecVal(0, 8)))
    assert zero(ArraySort(IntSort(), BoolSort())).eq(K(IntSort(), BoolVal(False)))
    assert zero(SeqSort(IntSort())).eq(Empty(SeqSort(IntSort())))
    point = Struct("CastTestZero", ("x", IntSort()), ("flag", BoolSort()))
    assert zero(point).eq(point.constructor(0)(0, False))
    with pytest.raises(TypeError, match="No zero"):
        zero(DeclareSort("CastTestOpaque"))


def test_synth_joins_list_elements():
    assert synth([1, 2.5]).sort() == SeqSort(RealSort())
    assert synth([[], [1]]).sort() == SeqSort(SeqSort(IntSort()))
    assert synth([1, 1j]).sort() == SeqSort(Complex)
    assert join(IntSort(), RealSort()) == RealSort()
    assert join(RealSort(), BoolSort()) is None


def test_application_casts_literal_arguments():
    r = Real("r")
    assert Lambda([r], r + 1)(2).eq(RealVal(2) + 1)
    with pytest.raises(TypeError, match="sort Real"):
        Lambda([r], r + 1)(Int("n"))
    s = Const("s", StringSort())
    pf = prove(ForAll([s], Length(s) >= 0))
    assert pf("abc").thm.eq(Length(StringVal("abc")) >= 0)
    pf = prove(ForAll([r], r * r >= 0))
    assert pf(2).thm.eq(RealVal(2) * RealVal(2) >= 0)
