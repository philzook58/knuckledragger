"""
Bitvectors in Python, whose operators wrap as z3's do.

>>> BV8(100) + BV8(100)
BV8(-56)
>>> int(BV8(-1)), BV8(-1).unsigned()
(-1, 255)

The value of a `BV8` is an int from -128 to 127, so `<`, `>>`, `abs`, `min` and `max` are signed, as in z3.
The operators also take ints, but not a `BV` of another width.

>>> BV8(1) < 2, 1 << BV8(7)
(True, BV8(-128))

A `BV8` is not an int. A function of ints would wrap where it should not, so convert it with `int(x)`.

Only the operators wrap by themselves. An int that does not fit is an error, unless you ask for it to wrap.

>>> BV8(0xFF)
Traceback (most recent call last):
OverflowError: 255 does not fit in BV8, from -128 to 127; `BV8.wrap(255)` wraps
>>> BV8.wrap(0xFF)
BV8(-1)

That is also how to change the width.

>>> x = BV8(-2)
>>> BV16(x), BV16(x.unsigned()), BV8.wrap(BV16(0x1234))  # sign extend, zero extend, truncate
(BV16(-2), BV16(254), BV8(52))

`ult` and `lshr` are `<` and `>>` on the unsigned values.

>>> BV8(-1).ult(BV8(1)), BV8(-1) >> 4, BV8(-1).lshr(4)
(False, BV8(-1), BV8(15))

For another width, make another subclass.

>>> class BV12(BV):
...     width = 12
>>> BV12(2047) + 1
BV12(-2048)

This module is plain Python and does not use z3. `smt.sort_of` and `kdrag.contrib.reflect2` import it, and
translate the types and operators directly to those of z3. `tests/test_bv.py` compares the two.
"""

import operator
from collections.abc import Callable
from typing import ClassVar, Self

__all__ = [
    "BV",
    "BV1",
    "BV2",
    "BV3",
    "BV4",
    "BV5",
    "BV6",
    "BV7",
    "BV8",
    "BV16",
    "BV32",
    "BV64",
    "BV128",
]


def _int(v: "int | BV") -> int:
    return int(v) if isinstance(v, BV) else operator.index(v)  # not a float


def _wrapping[B: "BV"](
    op: Callable[[int, int], int],
) -> Callable[[B, "int | B"], B]:
    """The operator that does `op` on ints and wraps the result."""

    def method(self, other):
        if not isinstance(other, (int, BV)):
            return NotImplemented
        return self.wrap(op(int(self), int(self._operand(other))))

    return method


def _comparing[B: "BV"](
    op: Callable[[int, int], bool],
) -> Callable[[B, "int | B"], bool]:
    """The operator that does `op` on ints. They do not have to fit."""

    def method(self, other):
        if not isinstance(other, (int, BV)):
            return NotImplemented
        self._same_width(other)
        return op(int(self), int(other))

    return method


class BV:
    """A bitvector of `width` bits. Use a subclass, which sets the width."""

    width: ClassVar[int]
    __slots__ = ("_value",)

    def __init__(self, v: "int | BV"):
        v, name = _int(v), type(self).__name__
        top = 2 ** (self.width - 1)
        if not -top <= v < top:
            raise OverflowError(
                f"{v} does not fit in {name}, from {-top} to {top - 1}; "
                f"`{name}.wrap({v})` wraps"
            )
        self._value = v

    @classmethod
    def wrap(cls, v: "int | BV") -> Self:
        """The bitvector that is `v` modulo `2**width`."""
        size = 2**cls.width
        return cls((_int(v) + size // 2) % size - size // 2)

    def __int__(self) -> int:
        return self._value

    def __bool__(self) -> bool:
        return self._value != 0

    def __repr__(self) -> str:
        return f"{type(self).__name__}({self._value})"

    def __str__(self) -> str:  # z3 reads the digits
        return str(self._value)

    def _same_width(self, other: "int | BV"):
        if isinstance(other, BV) and other.width != self.width:
            raise TypeError(f"{self!r} and {other!r} have different widths")

    def _operand(self, other: "int | Self") -> Self:
        self._same_width(other)
        return type(self)(other)

    # Comparisons are those of the values, also with an int

    def __eq__(self, other: object) -> bool:
        if isinstance(other, BV):
            return self.width == other.width and self._value == other._value
        return self._value == other

    def __hash__(self) -> int:
        return hash(self._value)

    __lt__ = _comparing(operator.lt)
    __le__ = _comparing(operator.le)
    __gt__ = _comparing(operator.gt)
    __ge__ = _comparing(operator.ge)

    # Operators

    __add__ = __radd__ = _wrapping(operator.add)
    __mul__ = __rmul__ = _wrapping(operator.mul)
    __and__ = __rand__ = _wrapping(operator.and_)
    __or__ = __ror__ = _wrapping(operator.or_)
    __xor__ = __rxor__ = _wrapping(operator.xor)
    __sub__ = _wrapping(operator.sub)
    __rsub__ = _wrapping(lambda x, y: y - x)

    def __neg__(self) -> Self:
        return self.wrap(-int(self))

    def __invert__(self) -> Self:
        return type(self)(~int(self))

    def __abs__(self) -> Self:
        return self.wrap(abs(int(self)))

    # Shifts

    def _count(self, n: "int | Self") -> int:
        """z3 reads `n` as unsigned. By `width` everything is shifted out, so no more is needed."""
        return min(self._operand(n).unsigned(), self.width)

    def __lshift__(self, n: "int | Self") -> Self:
        return self.wrap(int(self) << self._count(n))

    def __rshift__(self, n: "int | Self") -> Self:
        return type(self)(int(self) >> self._count(n))

    def __rlshift__(self, x: int) -> Self:
        return type(self)(x) << self

    def __rrshift__(self, x: int) -> Self:
        return type(self)(x) >> self

    # The unsigned reading

    def unsigned(self) -> int:
        """The int from 0 up to `2**width` with these bits."""
        return int(self) % 2**self.width

    def ult(self, other: Self) -> bool:
        """Unsigned `<`"""
        self._same_width(other)
        return self.unsigned() < other.unsigned()

    def lshr(self, n: "int | Self") -> Self:
        """`>>` that shifts in zeros"""
        return self.wrap(self.unsigned() >> self._count(n))


class BV1(BV):
    """The values are 0 and -1, since the only bit is the sign."""

    width = 1


class BV2(BV):
    width = 2


class BV3(BV):
    width = 3


class BV4(BV):
    width = 4


class BV5(BV):
    width = 5


class BV6(BV):
    width = 6


class BV7(BV):
    width = 7


class BV8(BV):
    width = 8


class BV16(BV):
    width = 16


class BV32(BV):
    width = 32


class BV64(BV):
    width = 64


class BV128(BV):
    width = 128
