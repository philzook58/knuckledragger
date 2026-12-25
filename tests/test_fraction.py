"""Compare `kdrag.contrib.fraction` with Python's `Fraction`."""

import itertools
from dataclasses import replace
from fractions import Fraction

import pytest

from kdrag import smt
from kdrag.contrib.fraction import literal, of_int
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.wasm import WasmFunction, WasmTrap

VALUES = [Fraction(s) for s in ("-3/2", "-1/3", "0", "5/6", "1", "7/2")]


@reflect
def fr_arith(
    x: Fraction, y: Fraction
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    return x + y, x - y, x * y, -x, 2 * x - y + 1


@reflect
def fr_compare(x: Fraction, y: Fraction) -> tuple[bool, bool, bool, bool, bool, bool]:
    return x < y, x <= y, x > y, x >= y, x == y, 1 != x


@reflect
def fr_builtins(x: Fraction, y: Fraction) -> tuple[Fraction, Fraction, Fraction, int]:
    return min(x, y), max(x, y), abs(x), x.numerator + y.denominator


@reflect
def fr_div(x: Fraction, y: Fraction) -> Fraction:
    return x / y


@reflect
def fr_make(n: int, d: int) -> Fraction:
    return Fraction(n, d) + Fraction(n)


@reflect
def fr_mean(xs: list[Fraction]) -> Fraction:
    total = Fraction(0)
    for x in xs:
        total += x
    return total / len(xs)


@reflect
def fr_middle(x: Fraction, y: Fraction) -> Fraction:
    return (x + y) / 2


def test_agrees_with_python():
    for x, y in itertools.product(VALUES, VALUES):
        for f in (fr_arith, fr_compare, fr_builtins):
            assert f.agrees(x, y), (f, x, y)
        assert y == 0 or fr_div.agrees(x, y), (x, y)
    for n, d in itertools.product(range(-4, 5), range(-4, 5)):
        assert d == 0 or fr_make.agrees(n, d), (n, d)
    assert fr_mean.agrees([Fraction(1, 2), Fraction(1, 3), Fraction(-1, 7)])


@pytest.mark.parametrize("n", [0, 1])
def test_division_by_zero_traps(n):
    quotient = fr_div.term(Fraction(n), Fraction(0))
    with pytest.raises(WasmTrap):
        WasmFunction([], quotient.numerator)()


def test_conversions():
    x, n, half = smt.Const("x", Fraction), smt.Int("n"), Fraction(1, 2)
    assert (1 + x).eq(literal(1) + x)
    assert (half * x).eq(literal(half) * x)
    assert (x < 1).eq(x < literal(1))
    assert (x * n).eq(x * of_int(n))
    assert (x == half).eq(smt.Eq(x, literal(half)))
    assert (x != n).eq(smt.NEq(x, of_int(n)))


def test_wasm_takes_no_fractions():
    with pytest.raises(NotImplementedError):
        fr_middle.wasm(Fraction(1, 3), Fraction(1, 2))


def fr_int_result(x: Fraction) -> Fraction:
    return 1


def fr_int_branch(x: Fraction) -> Fraction:
    return (x if x > 0 else 0) / 2


def fr_floordiv(x: Fraction) -> int:
    return x // 2


def fr_float(x: Fraction) -> Fraction:
    return x + 1.5


def fr_parse(x: Fraction) -> Fraction:
    return Fraction("1/2")


def fr_replace(x: Fraction) -> bool:
    return replace(x, numerator=2, denominator=4) == Fraction(1, 2)


def fr_int_div(n: int) -> Fraction:
    return Fraction(1) + n / 2


@pytest.mark.parametrize(
    "f, msg",
    [
        (fr_int_result, "`1` has sort Int, expected Fraction"),
        (fr_int_branch, "`0` has sort Int, expected Fraction"),  # `0 / 2` is a float
        (fr_floordiv, "unsupported operator on Fraction"),
        (fr_float, "`1.5` has sort .*, expected Fraction"),
        (fr_parse, "is not a term"),
        (fr_int_div, "is a float in Python"),
        (fr_replace, "`replace` needs a struct, not Fraction"),
    ],
)
def test_errors(f, msg):
    with pytest.raises(SyntaxError, match=msg):
        reflect(f)


def fr_assign(x: Fraction) -> Fraction:
    x.numerator = 2  # type: ignore[ty:invalid-assignment]
    return x


def test_assignment_does_not_suggest_replace():
    with pytest.raises(SyntaxError) as err:
        reflect(fr_assign)
    assert "replace" not in str(err.value)
