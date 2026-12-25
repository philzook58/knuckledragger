"""Proofs about fractions with `facts`."""

from fractions import Fraction

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.fraction import Q, frac, literal, reduced, to_real
from kdrag.contrib.fraction_lemmas import facts, to_real_literal
from kdrag.contrib.reflect2 import reflect

x, y, z = smt.Consts("x y z", Fraction)
n, d = smt.Ints("n d")
HALF = Fraction(1, 2)


@reflect
def fl_middle(x: Fraction, y: Fraction) -> Fraction:
    return (x + y) / 2


@reflect
def fl_third(n: int) -> Fraction:
    return Fraction(n, 3) + Fraction(2 * n, 3)


def prove(vs, *hyps_and_goal, defns=lambda *vs: []):
    """Prove a statement about reduced fractions with nothing but `facts` and definitions."""
    fractions = [v for v in vs if v.sort() == Q]

    *hyps, goal = hyps_and_goal
    thm = smt.ForAll(vs, *map(reduced, fractions), *hyps, goal) if vs else goal

    @kd.Theorem(thm)
    def pf(l):
        by = defns(*(l.fixes() if vs else []))
        l.auto(by=[*by, *facts(l.goal, *by)])

    return pf


def test_ring_laws():
    prove([x, y, z], x + (y + z) == x + y + z)
    prove([x, y, z], x * (y * z) == x * y * z)
    prove([x, y, z], x * (y - z) == x * y - x * z)
    prove([x, y], y != 0, x / y * y == x)
    prove([x], -(-x) == x)


def test_literals():
    prove([x], x < x + HALF)
    prove([x], x * HALF + x * HALF == x)
    prove([x], x - Fraction(-7, 3) == x + 2 + Fraction(1, 3))
    prove([], literal(Fraction(1, 3)) + Fraction(1, 6) == literal(HALF))


@pytest.mark.parametrize("v", ["0", "1", "-1", "1/2", "-7/3", "355/113", "-233/144"])
def test_to_real_literal(v):
    v = Fraction(v)
    value = smt.RealVal(v.numerator) / smt.RealVal(v.denominator)
    thm = smt.And(reduced(literal(v)), to_real(literal(v)) == value)
    kd.prove(thm, by=[to_real_literal(v)])


def test_constructors():
    prove([n, d], d != 0, reduced(frac(n, d)))
    prove([n, d], d != 0, frac(-n, d) == frac(n, -d))
    prove([n, d], d != 0, frac(n, d) * d == Q(n, 1))
    prove([n, d], d != 0, frac(2 * n, 2 * d) == frac(n, d))
    prove([], frac(2, 4) == literal(HALF))


def test_reflected_functions():
    prove(
        [x, y],
        x < y,
        smt.And(x < fl_middle(x, y), fl_middle(x, y) < y),
        defns=lambda x, y: [fl_middle.defn(x, y)],
    )
    prove([n], fl_third(n) == Q(n, 1), defns=lambda n: [fl_third.defn(n)])


@pytest.mark.parametrize(
    "vs, wrong",
    [
        ([x, y], [x / y * y == x]),  # Python raises an error for `x / 0`
        ([n, d], [reduced(frac(n, d))]),
        ([x], [x < x * HALF]),
        ([], [reduced(Q(2, 4))]),
    ],
)
def test_false_statements(vs, wrong):
    with pytest.raises(ValueError, match="auto failed"):
        prove(vs, *wrong)
