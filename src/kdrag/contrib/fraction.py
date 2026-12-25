"""
Python's `fractions.Fraction` as a pair of integers.

`Q` is `smt.sort_of(Fraction)`: a struct of a `numerator` and a `denominator`. `frac(n, d)` is `Fraction(n, d)`,
the fraction in lowest terms with a positive denominator. The operators give those too, so `==` on their
results is Python's `==`. Everything is computable, unlike with a Real, so it runs in WebAssembly.

>>> from fractions import Fraction
>>> x = smt.Const("x", Fraction)
>>> x.numerator, x + Fraction(1, 2)
(numerator(x), Fraction.add(x, Fraction(1, 2)))
>>> kd.prove(smt.Eq(frac(2, -4), literal(Fraction(-1, 2))), by=[frac.defn, lowest.defn, gcd.defn])
|= Fraction.frac(2, -4) == Fraction(-1, 2)

A term of sort `Q` on the left of an operator converts an int, an Int or a `Fraction` on the right. On the left of
one, convert an Int always, and a Python number for `-` and `/`:

>>> n = smt.Int("n")
>>> x == Fraction(1, 2), x * n, 1 + x
(x == Fraction(1, 2), Fraction.mul(x, Fraction(n, 1)), Fraction.add(Fraction(1, 1), x))
>>> of_int(n) + x, literal(1) / x
(Fraction.add(Fraction(n, 1), x), Fraction.div(Fraction(1, 1), x))

There is no `**`. For a variable that is a real number, with z3's arithmetic, use `smt.Real("x")`.

A variable of sort `Q` may also be something that is not a `Fraction`, like `2/4` or `1/0`. `reduced(x)` says that
it is one, and most statements need it as a hypothesis. See `kdrag.contrib.fraction_lemmas` for proofs.
"""

import fractions

import kdrag as kd
import kdrag.smt as smt
from kdrag.cast import cast, cast_table

INT = smt.IntSort()

Q = kd.Struct("Fraction", ("numerator", INT), ("denominator", INT))
_mk = Q.constructor(0)

_a, _b, _n, _d = smt.Ints("a b n d")
_x, _y = smt.Consts("x y", Q)

gcd = smt.Function("Fraction.gcd", INT, INT, INT)
"""`math.gcd`, by Euclid's algorithm."""
gcd = kd.define(
    "Fraction.gcd",
    [_a, _b],
    smt.If(_b == 0, smt.If(_a >= 0, _a, -_a), gcd(_b, _a % _b)),
)

lowest = kd.define("Fraction.lowest", [_n, _d], _mk(_n / gcd(_n, _d), _d / gcd(_n, _d)))
"""`n / d` in lowest terms, for `d > 0`."""

frac = kd.define(
    "Fraction.frac",
    [_n, _d],
    smt.If(
        _d > 0,
        lowest(_n, _d),
        # Python raises an error for `d == 0`. Here `n / 0` is unspecified, and WebAssembly traps
        smt.If(_d < 0, lowest(-_n, -_d), _mk(_n / 0, 0)),
    ),
)
"""`Fraction(n, d)`"""

reduced = kd.define(
    "Fraction.reduced",
    [_x],
    smt.And(_x.denominator > 0, gcd(_x.numerator, _x.denominator) == 1),
)
"""Is `x` what Python's `Fraction` can be?"""

to_real = kd.define(
    "Fraction.to_real", [_x], smt.ToReal(_x.numerator) / smt.ToReal(_x.denominator)
)


def _define(name: str, body: smt.ExprRef) -> smt.FuncDeclRef:
    return kd.define(f"Fraction.{name}", [_x, _y], body)


_left, _right = _x.numerator * _y.denominator, _y.numerator * _x.denominator
_denominator = _x.denominator * _y.denominator
add = _define("add", frac(_left + _right, _denominator))
sub = _define("sub", frac(_left - _right, _denominator))
mul = _define("mul", frac(_x.numerator * _y.numerator, _denominator))
div = _define("div", frac(_left, _x.denominator * _y.numerator))
lt = _define("lt", _left < _right)
le = _define("le", _left <= _right)
neg = kd.define("Fraction.neg", [_x], frac(-_x.numerator, _x.denominator))


def literal(v: fractions.Fraction | int) -> smt.DatatypeRef:
    """
    >>> literal(fractions.Fraction(6, -4)), literal(3)
    (Fraction(-3, 2), Fraction(3, 1))
    """
    return _mk(smt.IntVal(v.numerator), smt.IntVal(v.denominator))


def of_int(n: smt.ExprRef) -> smt.DatatypeRef:
    """
    >>> of_int(smt.Int("n"))
    Fraction(n, 1)
    """
    return _mk(n, smt.IntVal(1))


# An int next to a fraction is one too, as in Python
cast_table[Q, fractions.Fraction] = literal
cast_table[Q, int] = literal
cast_table[Q, INT] = of_int

for _table, _f in [
    (kd.notation.add, add),
    (kd.notation.sub, sub),
    (kd.notation.mul, mul),
    (kd.notation.div, div),
    (kd.notation.lt, lt),
    (kd.notation.le, le),
]:
    _table.register(Q, lambda x, y, f=_f: f(x, cast(Q, y)))
kd.notation.eq.register(Q, lambda x, y: smt.Eq(x, cast(Q, y)))
kd.notation.ne.register(Q, lambda x, y: smt.NEq(x, cast(Q, y)))
kd.notation.gt.register(Q, lambda x, y: lt(cast(Q, y), x))
kd.notation.ge.register(Q, lambda x, y: le(cast(Q, y), x))
kd.notation.radd.register(Q, lambda x, y: add(cast(Q, y), x))
kd.notation.rmul.register(Q, lambda x, y: mul(cast(Q, y), x))
kd.notation.neg.register(Q, neg)
