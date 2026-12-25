"""Compare `kdrag.contrib.fraction` with Python's `Fraction`, and prove things about reflected functions."""

import itertools
from fractions import Fraction

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.fraction import Q, literal, reduced
from kdrag.contrib.fraction.lemmas import facts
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


def test_ints_are_fractions_next_to_one():
    x = smt.Const("x", Fraction)
    assert (1 + x).eq(literal(1) + x)
    assert (x < 1).eq(x < literal(1))
    assert (x * smt.Int("n")).arg(1).eq(Q(smt.Int("n"), 1))


def test_proofs():
    x, y = smt.Consts("x y", Fraction)

    @kd.Theorem(
        smt.ForAll(
            [x, y],
            reduced(x),
            reduced(y),
            x < y,
            smt.And(x < fr_middle(x, y), fr_middle(x, y) < y),
        )
    )
    def middle_between(l):
        x, y = l.fixes()
        defn = fr_middle.defn(x, y)
        l.auto(by=[defn, *facts(l.goal, defn)])

    @kd.Theorem(
        smt.ForAll([x, y], reduced(x), reduced(y), y != literal(0), x / y * y == x)
    )
    def div_mul_cancel(l):
        l.fixes()
        l.auto(by=facts(l.goal))

    # Python raises an error for `x / 0`
    with pytest.raises(Exception, match="countermodel"):

        @kd.Theorem(smt.ForAll([x, y], reduced(x), reduced(y), x / y * y == x))
        def wrong(l):
            l.fixes()
            l.auto(by=facts(l.goal))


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
    ],
)
def test_errors(f, msg):
    with pytest.raises(SyntaxError, match=msg):
        reflect(f)
