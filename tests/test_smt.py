import struct
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

import pytest

import kdrag.smt as smt


def test_is_set():
    x, y = smt.Ints("x y")
    assert smt.is_set(smt.Const("s", smt.SetSort(smt.IntSort())))
    assert smt.is_set(smt.EmptySet(smt.IntSort()))
    assert smt.is_set(smt.FullSet(smt.SetSort(smt.IntSort())))
    assert smt.is_set(smt.Lambda(x, x > 0))
    assert not smt.is_set(smt.Lambda([x, y], x > y))
    assert not smt.is_set(smt.Array("p", smt.IntSort(), smt.IntSort(), smt.BoolSort()))
    assert not smt.is_set(smt.Array("f", smt.IntSort(), smt.IntSort()))
    assert not smt.is_set(smt.ForAll(x, x == x))
    assert not smt.is_set(x)
    assert not smt.is_set(smt.SetSort(smt.IntSort()))
    assert not smt.is_set(None)
    assert not smt.is_set(False)
    ctx = smt.Context()
    assert smt.is_set(smt.EmptySet(smt.IntSort(ctx)))


def test_is_uninterp():
    x = smt.Int("x")
    f = smt.Function("field", smt.IntSort(), smt.IntSort())
    assert smt.is_uninterp(x)
    assert smt.is_uninterp(x.decl())
    assert smt.is_uninterp(f)
    assert smt.is_uninterp(f(x))
    assert not smt.is_uninterp(smt.IntVal(1))
    assert not smt.is_uninterp(x + 1)
    assert not smt.is_uninterp((x + 1).decl())
    assert not smt.is_uninterp(smt.ForAll([x], x == x))


def test_datatype_predicates():
    D = smt.Datatype("SMTPredicateRecord")
    D.declare("unit")
    D.declare("record", ("field", smt.IntSort()))
    D = D.create()
    assert smt.is_constructor(D.unit)
    assert smt.is_constructor(D.unit.decl())
    assert smt.is_constructor(D.record)
    assert smt.is_constructor(D.record(1))
    assert smt.is_accessor(D.field)
    assert smt.is_accessor(D.field(D.unit))
    assert smt.is_recognizer(D.is_record)
    assert smt.is_recognizer(D.is_record(D.unit))
    assert smt.is_recognizer(D.is_record(D.unit).decl())
    assert not smt.is_constructor(D.field)
    assert not smt.is_accessor(D.record)
    assert not smt.is_recognizer(D.record)
    assert not smt.is_uninterp(D.field)
    # The same printed name does not make a user function a datatype accessor.
    f = smt.Function("field", smt.IntSort(), smt.IntSort())
    assert not smt.is_accessor(f)


def test_builtin_sort_predicates():
    assert smt.is_int_sort(smt.IntSort())
    assert smt.is_real_sort(smt.RealSort())
    assert smt.is_bool_sort(smt.BoolSort())
    assert not smt.is_int_sort(smt.RealSort())
    assert not smt.is_real_sort(smt.BoolSort())
    assert not smt.is_bool_sort(smt.IntSort())
    assert not smt.is_int_sort(smt.DeclareSort("Int"))
    assert not smt.is_real_sort(smt.DeclareSort("Real"))
    assert not smt.is_bool_sort(smt.DeclareSort("Bool"))
    assert not smt.is_int_sort(smt.ArraySort(smt.IntSort(), smt.RealSort()))


def test_sort_predicates_in_another_context():
    ctx = smt.Context()
    assert smt.is_int_sort(smt.IntSort(ctx))
    assert smt.is_real_sort(smt.RealSort(ctx))
    assert smt.is_bool_sort(smt.BoolSort(ctx))


def test_function_in_another_context():
    ctx = smt.Context()
    x = smt.Int("x", ctx)
    for i in range(100):
        f = smt.Function(f"f{i}", smt.IntSort(ctx), smt.IntSort(ctx))
        assert f.ctx is ctx
        assert f(x).decl().ctx is ctx


def test_sorts_and_declarations_from_different_contexts_compare_unequal():
    a, b = smt.Context(), smt.Context()
    left_sort, right_sort = smt.IntSort(a), smt.IntSort(b)
    left = smt.Function("same_name", left_sort, left_sort)
    right = smt.Function("same_name", right_sort, right_sort)
    assert len({left_sort, right_sort}) == 2
    assert len({left, right}) == 2


@dataclass(frozen=True)
class ExprOfNil: ...


@dataclass(frozen=True)
class ExprOfCons:
    head: int
    tail: "ExprOfList"


type ExprOfList = ExprOfCons | ExprOfNil


@dataclass(frozen=True)
class ExprOfPoint:
    x: int
    y: Fraction


@dataclass(frozen=True)
class ExprOfUnseen: ...


def test_expr_of_has_the_sort_of_the_type():
    values = [
        (True, bool),
        (-3, int),
        (0.1, float),
        (Fraction(1, 3), Fraction),
        ("a\\u0041", str),
        ((), tuple),
        ((1, "a"), tuple[int, str]),
        ([[1], [2, 3]], list[list[int]]),
        ({1: [True]}, dict[int, list[bool]]),
        (ExprOfPoint(1, Fraction(1, 2)), ExprOfPoint),
        ([ExprOfNil(), ExprOfCons(1, ExprOfNil())], list[ExprOfList]),
    ]
    for v, T in values:
        e = smt.expr_of(v, T)
        assert e.sort() == smt.sort_of(T)
        assert e.eq(smt.expr_of(v))  # the sort is known by now
        assert smt.expr_of(e) is e


def test_expr_of_values():
    T = smt.sort_of(ExprOfList)
    v = ExprOfCons(1, ExprOfCons(2, ExprOfNil()))
    assert smt.expr_of(v).eq(T.ExprOfCons(1, T.ExprOfCons(2, T.ExprOfNil)))
    # Where the expected type has more values than the value's own
    assert smt.expr_of(1, Fraction).eq(smt.RealVal(1))
    assert smt.expr_of([1, 2.5], list[float]).eq(smt.expr_of([1.0, 2.5]))
    assert smt.expr_of(True, int).eq(smt.IntVal(1))
    assert smt.expr_of((), tuple[()]).sort() == smt.sort_of(tuple[()])
    n = smt.Int("n")
    assert smt.expr_of([1, n], list[Fraction])[1].sort() == smt.RealSort()
    f = smt.Function("f", int, bool)
    assert smt.expr_of(f, Callable[[int], bool]).sort() == smt.sort_of(
        Callable[[int], bool]
    )
    # A constant, not a function
    assert smt.expr_of(n.decl()).eq(n) and smt.expr_of(n.decl(), int).eq(n)


@pytest.mark.parametrize(
    "x", [0.0, -0.0, 0.1, -1e300, 5e-324, 2.0**53, float("inf"), float("-inf")]
)
def test_expr_of_float_is_exact(x):
    bits = smt.simplify(smt.fpToIEEEBV(smt.expr_of(x)))
    assert bits.as_long() == int.from_bytes(struct.pack(">d", x))


def test_expr_of_exact_numbers():
    F32, R = smt.Float32(), smt.RealSort()
    for v in (0.5, 7, -0.0, 2.0**-149, 2**24, float("inf")):
        assert smt.expr_of(v, F32).eq(smt.FPVal(v, F32))
    assert smt.is_true(smt.simplify(smt.fpIsNaN(smt.expr_of(float("nan"), F32))))
    assert smt.expr_of(0.5, R).eq(smt.Q(1, 2))
    # These would be rounded, or overflow. `RealVal(0.1)` is 1/10, which is not the float
    for v in (0.1, 2.0**-150, 2**24 + 1, 1e300, 2**2000):
        with pytest.raises(TypeError):
            smt.expr_of(v, F32)
    for v in (0.1, float("inf"), float("nan")):
        with pytest.raises(TypeError):
            smt.expr_of(v, R)


def test_expr_of_in_another_context():
    ctx = smt.Context()
    for v, sort in [
        (True, smt.BoolSort(ctx)),
        (3, smt.IntSort(ctx)),
        (Fraction(1, 2), smt.RealSort(ctx)),
        (0.5, smt.RealSort(ctx)),
        (0.5, smt.Float64(ctx)),
        (7, smt.Float32(ctx)),
        (3, smt.BitVecSort(8, ctx)),
        ("a", smt.StringSort(ctx)),
        ([1, 2], smt.SeqSort(smt.IntSort(ctx))),
    ]:
        e = smt.expr_of(v, sort)
        assert e.ctx == ctx and e.sort() == sort


def test_expr_of_errors():
    n, r = smt.Int("n"), smt.Real("r")
    for v, T in [
        (1.5, int),
        (0.1, Fraction),  # not 1/10
        (1, bool),
        (2**53 + 1, float),
        (0.1, smt.Float32()),
        ("a", int),
        ([1], list[str]),
        ((1, 2), tuple[int, int, int]),
        ((1, 2), ExprOfPoint),
        (ExprOfNil(), int),
        (ExprOfPoint(1, Fraction(1)), ExprOfList),
        (r, int),
        (n, str),
        (n, smt.BitVecSort(8)),
        (smt.Function("f", int, bool), Callable[[int], int]),
        (lambda x: x, Callable[[int], int]),
        ({0.0: 1}, dict[float, int]),
        (None, int),
    ]:
        with pytest.raises(TypeError):
            smt.expr_of(v, T)
    for v in (256, -1):
        with pytest.raises(OverflowError, match="does not fit"):
            smt.expr_of(v, smt.BitVecSort(8))
    for v in ([], {}, [[]], None):
        with pytest.raises(TypeError, match="give its type"):
            smt.expr_of(v)
    with pytest.raises(TypeError, match="give its type"):
        smt.expr_of([1, "a"])
    # It may still be put in a union
    with pytest.raises(TypeError, match="has no sort yet"):
        smt.expr_of(ExprOfUnseen())
    assert ExprOfUnseen not in smt._constructors


def test_python_values_as_arguments():
    T = smt.sort_of(ExprOfList)
    v = ExprOfCons(1, ExprOfNil())
    e = smt.expr_of(v)
    l, c = smt.Const("l", T), smt.Bool("c")
    f = smt.Function("f", T, int)
    assert f(v).eq(f(e))
    assert (l == v).eq(l == e) and (v == l).eq(l == e) and (l != v).eq(l != e)
    assert T.ExprOfCons(0, v).eq(T.ExprOfCons(0, e))
    assert f(ExprOfCons(1, l)).eq(f(T.ExprOfCons(1, l)))
    assert smt.If(c, l, v).eq(smt.If(c, l, e))
    assert smt.Lambda([l], f(l))[v].eq(smt.Lambda([l], f(l))[e])
    d = smt.Const("d", dict[int, str])
    assert (d == {1: "a"}).eq(d == smt.expr_of({1: "a"}))
    g = smt.Function("g", str, int)
    assert g("\\u0041").eq(g(smt.expr_of("\\u0041")))
    for wrong in (lambda: f([1]), lambda: l == 3, lambda: g(0)):
        with pytest.raises(smt.Z3Exception, match="is not a value of sort"):
            wrong()


def test_a_list_as_the_only_argument():
    f = smt.Function("f", list[int], int)
    xs = smt.Const("xs", list[int])
    for v in ([], [1], [1, 2]):
        assert f(v).eq(f(smt.expr_of(v, list[int])))
        assert (xs == v).eq(xs == smt.expr_of(v, list[int]))
    nested = smt.Function("nested", list[list[int]], int)
    assert nested([xs]).eq(nested(smt.Unit(xs)))
    pair = smt.Function("pair", tuple[int, int], int)
    assert pair((1, 2)).eq(pair(smt.expr_of((1, 2))))
    # As before, z3 also takes the arguments as a list
    x = smt.Int("x")
    g = smt.Function("g", int, int)
    assert f([xs]).eq(f(xs)) and g([x]).eq(g(x)) and g([1]).eq(g(1))
    h = smt.Function("h", int, int, int)
    assert h([x, 1]).eq(h(x, 1))
