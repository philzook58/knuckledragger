"""Compare `kdrag.contrib.pycomplex` with Python's `complex`."""

import itertools
from dataclasses import replace

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import pycomplex
from kdrag.contrib.reflect2 import reflect

# Some processors round `a * b - c * d` once, so CPython may give other results if these are not exact.
# The quotients take both branches of the algorithm.
VALUES = [0j, complex(-0.0, 1.0), 1.5 - 2j, -3.0 + 0.25j, 0.5 + 0.5j, 2.0 + 0j]


@reflect
def cx_arith(z: complex, w: complex) -> tuple[complex, complex, complex, complex]:
    return z + w, z - w, z * w, -z


@reflect
def cx_div(z: complex, w: complex) -> complex:
    return z / w


@reflect
def cx_compare(z: complex, w: complex) -> tuple[bool, bool, bool]:
    return z == w, z != w, z == 2.0


@reflect
def cx_parts(z: complex, x: float) -> complex:
    return complex(z.real + x, -z.imag)


@reflect
def cx_mixed(z: complex, x: float) -> tuple[bool, bool, bool, complex]:
    return z * x == x * z, x + z == z + x, z / 2 == 0.5 * z, 1 + 2j


@reflect
def cx_escape_time(c: complex, limit: int) -> int:
    z, n = 0j, 0
    while n < limit and z.real * z.real + z.imag * z.imag <= 4.0:
        z, n = z * z + c, n + 1
    return n


def test_agrees_with_python():
    for z, w in itertools.product(VALUES, VALUES):
        for f in (cx_arith, cx_compare):
            assert f.agrees(z, w), (f, z, w)
        assert w == 0 or cx_div.agrees(z, w), (z, w)
    for z, x in itertools.product(VALUES, (0.0, -1.5, 4.0)):
        assert cx_parts.agrees(z, x) and cx_mixed.agrees(z, x), (z, x)
    for c in (0j, -1 + 0j, 0.5 + 0.5j, 1 + 1j):
        assert cx_escape_time.agrees(c, 5), c


def test_proof():
    z = smt.Const("z", complex)
    kd.prove(smt.ForAll([z], -(-z) == z), by=[pycomplex.neg.defn])
    # NaN is not equal to itself
    nan = smt.Or(smt.fpIsNaN(z.real), smt.fpIsNaN(z.imag))
    kd.prove(
        smt.ForAll([z], pycomplex.eq(z, z) == smt.Not(nan)), by=[pycomplex.eq.defn]
    )


def cx_order(z: complex) -> bool:
    return z < 1j


def cx_branch(z: complex, p: bool) -> complex:
    return z if p else 1.0


def cx_int(z: complex, n: int) -> complex:
    return z + n


def cx_abs(z: complex) -> complex:
    return abs(z)


def cx_in(z: complex) -> bool:
    return z in (0j, 1j)


def cx_replace(z: complex) -> complex:
    return replace(z, real=1.0)


@pytest.mark.parametrize(
    "f, msg",
    [
        (cx_order, "complex numbers have no order"),
        (cx_branch, "`1.0` has sort .*, expected complex"),
        (cx_int, "`n` has sort Int, expected complex"),
        (cx_abs, "`abs` of a complex is not supported"),
        (cx_replace, "`replace` needs a struct, not complex"),
        (cx_in, "floats can only be compared directly"),
    ],
)
def test_errors(f, msg):
    with pytest.raises(SyntaxError, match=msg):
        reflect(f)
