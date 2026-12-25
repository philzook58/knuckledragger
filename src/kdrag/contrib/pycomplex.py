"""
Python's `complex` as a pair of floats.

`C` is `smt.sort_of(complex)`: a struct of the Float64s `real` and `imag`. `kd.ComplexSort` is that of the reals
instead, which is the one for mathematics.

>>> z = smt.Const("z", complex)
>>> z * 1j
complex.mul(z, complex(+0.0, 1))

The operators round like CPython's, bit for bit if the operands are finite. Python 3.14 changed the results for
infinities and NaN, and the sign of some zeros in `x * z` for a float `x`, which is `complex(x, 0.0) * z` here.
Division by zero is an error in Python, and gives NaNs here.

`z == w` is z3's equality of structs, for which `0.0` is not `-0.0`. Python's is `eq(z, w)`.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.cast import cast, cast_table

F64 = smt.Float64()

C = kd.Struct("complex", ("real", F64), ("imag", F64))
_mk = C.constructor(0)

_z, _w = smt.Consts("z w", C)
_a, _b, _c, _d = _z.real, _z.imag, _w.real, _w.imag


def _define(name: str, body: smt.ExprRef) -> smt.FuncDeclRef:
    return kd.define(f"complex.{name}", [_z, _w], body)


add = _define("add", _mk(_a + _c, _b + _d))
sub = _define("sub", _mk(_a - _c, _b - _d))
mul = _define("mul", _mk(_a * _c - _b * _d, _a * _d + _b * _c))
neg = kd.define("complex.neg", [_z], _mk(-_a, -_b))
eq = _define("eq", smt.And(smt.fpEQ(_a, _c), smt.fpEQ(_b, _d)))


def _div():
    """Smith's algorithm, which divides by the larger part of the divisor first to avoid overflow."""
    by_real, by_imag = _d / _c, _c / _d
    n1, n2 = _c + _d * by_real, _c * by_imag + _d
    nan = smt.fpNaN(F64)
    return smt.If(
        smt.fpAbs(_c) >= smt.fpAbs(_d),
        _mk((_a + _b * by_real) / n1, (_b - _a * by_real) / n1),
        smt.If(
            smt.fpAbs(_d) >= smt.fpAbs(_c),
            _mk((_a * by_imag + _b) / n2, (_b * by_imag - _a) / n2),
            _mk(nan, nan),
        ),
    )


div = _define("div", _div())


def literal(v: complex | float) -> smt.DatatypeRef:
    """
    >>> literal(1.5 - 1j), literal(1.0)
    (complex(1.5, -1), complex(1, +0.0))
    """
    return _mk(smt.FPVal(v.real, F64), smt.FPVal(v.imag, F64))


def of_float(x: smt.ExprRef) -> smt.DatatypeRef:
    """
    >>> of_float(smt.Const("x", float))
    complex(x, +0.0)
    """
    return _mk(x, smt.FPVal(0.0, F64))


# A float next to a complex is one too, as in Python
cast_table[C, complex] = literal
cast_table[C, float] = literal
cast_table[C, F64] = of_float

kd.notation.add.register(C, lambda z, w: add(z, cast(C, w)))
kd.notation.sub.register(C, lambda z, w: sub(z, cast(C, w)))
kd.notation.mul.register(C, lambda z, w: mul(z, cast(C, w)))
kd.notation.div.register(C, lambda z, w: div(z, cast(C, w)))
kd.notation.radd.register(C, lambda z, w: add(cast(C, w), z))
kd.notation.rmul.register(C, lambda z, w: mul(cast(C, w), z))
kd.notation.neg.register(C, neg)
