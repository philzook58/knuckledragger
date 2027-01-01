from fractions import Fraction

import kdrag.smt as smt
from kdrag.contrib import ball
from kdrag.contrib.ball import Ball, add, at, le, lt, mul, of_int, rat, sub
from kdrag.contrib.wasm import native_decide

Z = smt.IntSort()
n, k = smt.Ints("n k")
b, c = smt.Consts("b c", Ball)
z = smt.Real("z")


def test_errors_stay_small():
    """The theorems say that the balls are right, not that they are any good."""
    values = [Fraction(p, q) for p in (-7, 1, 10**9, 3**38) for q in (1, 3, 2**20)]
    goals = []
    for x in values:
        for y in values:
            bx, by = (rat(v.numerator, v.denominator, 6) for v in (x, y))
            for op, v in ((add, x + y), (sub, x - y), (mul, x * y)):
                goals.append(_error(op(bx, by)) <= -3)
    native_decide(smt.And(goals))


def _error(b):
    """The exponent of an error of at most one limb."""
    return b.exp + smt.If(b.rad < ball.RAD, 0, 100)


def test_order():
    third, half = rat(1, 3, 2), rat(1, 2, 2)
    exact = at(of_int(5), -3)
    native_decide(
        smt.And(
            lt(third, half),
            smt.Not(le(half, third)),
            # equal, but not known to be
            smt.Not(smt.Or(lt(half, half), le(half, half))),
            # exact balls are always decided, also with different exponents
            le(exact, of_int(5)),
            le(of_int(5), exact),
            lt(exact, of_int(6)),
        )
    )
