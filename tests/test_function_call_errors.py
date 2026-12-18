import pytest

from kdrag import smt
from kdrag.smt import (
    BitVecSort,
    BitVecVal,
    BoolSort,
    Function,
    Int,
    IntSort,
    Real,
    RealSort,
)


def test_call_error_shows_declaration_and_typed_arguments():
    f = Function("diagnostic_f", IntSort(), RealSort(), BoolSort())
    with pytest.raises(smt.Z3Exception) as exc:
        f(Real("bad_real"), 42)
    message = str(exc.value)
    assert "(declare-fun diagnostic_f (Int Real) Bool)" in message
    assert "arguments [bad_real (Real), 42 (int)]" in message
    assert isinstance(exc.value.__cause__, smt.Z3Exception)
    assert str(exc.value.__cause__) in message


def test_python_type_and_later_argument():
    f = Function("diagnostic_python", BoolSort(), IntSort(), BoolSort())
    with pytest.raises(smt.Z3Exception) as exc:
        f(True, "bad-number")
    message = str(exc.value)
    assert "diagnostic_python (Bool Int) Bool" in message
    assert "arguments [True (bool), 'bad-number' (str)]" in message


@pytest.mark.parametrize("wrong_arity", [False, True])
def test_detailed_native_errors_are_unchanged(wrong_arity):
    f = Function("diagnostic_bv", BitVecSort(8), BoolSort())
    args = () if wrong_arity else (BitVecVal(1, 16),)
    with pytest.raises(smt.Z3Exception) as original:
        smt.old_call(f, *args)
    with pytest.raises(smt.Z3Exception) as exc:
        f(*args)
    assert str(exc.value) == str(original.value)
    assert exc.value.__cause__ is None


def test_valid_coercions_and_implicit_arguments_are_preserved():
    f = Function("diagnostic_valid", RealSort(), RealSort())
    n = Int("coerced_int")
    assert f(42).arg(0).sort() == RealSort()
    assert f(n).arg(0).eq(smt.ToReal(n))
    g = Function("diagnostic_implicit", IntSort(), RealSort(), BoolSort())
    g.implicits = ["index", None]
    assert g(42).arg(1).sort() == RealSort()


def test_function_keyword_metadata_belongs_to_the_returned_wrapper():
    integer, real, boolean = IntSort(), RealSort(), BoolSort()
    f = Function("constructor_keywords", real, boolean, index=integer)
    term = f(42, index=2)
    assert f.range() == boolean
    assert f.domain(1) == integer
    assert term.eq(f(42, 2))

    plain_decls = (
        term.decl(),
        Function("constructor_keywords", real, integer, boolean),
    )
    for decl in plain_decls:
        assert decl.eq(f)
        assert decl(*term.children()).eq(term)
        with pytest.raises(AssertionError, match="Keyword arguments not supported"):
            decl(42, index=2)

    with pytest.raises(TypeError, match="Missing required keyword arguments.*index"):
        f(42)
    with pytest.raises(TypeError, match="Unexpected keyword arguments.*indx"):
        f(42, indx=2)
    with pytest.raises(TypeError, match="positional arguments.*expected 1, got 2"):
        f(42, 2, index=2)


def test_function_accepts_multiple_keyword_sorts_in_declaration_order():
    integer, real, boolean = IntSort(), RealSort(), BoolSort()
    f = Function("multiple_keywords", [boolean], name=integer, self=real)

    assert f.domain(0) == integer
    assert f.domain(1) == real
    assert f(self=2, name=1).eq(f(1, 2))

    with pytest.raises(TypeError, match="Missing required keyword arguments.*self"):
        f(name=1)
    with pytest.raises(TypeError, match="positional return sort"):
        Function("missing_return_sort", index=integer)
