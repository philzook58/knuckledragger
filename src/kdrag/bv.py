"""
Bitvectors as Python ints that wrap, with the meaning that z3's operators have.

>>> BV8(100) + BV8(100)
BV8(-56)
>>> BV8(-1).unsigned()
255

A `BV8` is an int from -128 to 127, so `<`, `>>`, `abs`, `min` and `max` are signed, as in z3. It is equal to
that int, and can be used as one. The operators also take ints in that range, but not a `BV` of another width.

>>> BV8(1) < 2, 1 << BV8(7)
(True, BV8(-128))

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

`+`, `-`, `*`, `&`, `|`, `^`, `~`, `<<`, `>>` and `abs` give a `BV`. Other operators, like `//`, are those of int,
and give an int.

`ult` and `lshr` are `<` and `>>` on the unsigned values.

>>> BV8(-1).ult(BV8(1)), BV8(-1) >> 4, BV8(-1).lshr(4)
(False, BV8(-1), BV8(15))

For another width, make another subclass.

>>> class BV12(BV):
...     width = 12
>>> BV12(2047) + 1
BV12(-2048)

This module is plain Python and does not use z3. `smt.sort_of` and `kdrag.contrib.reflect2` import it, and
translate the types and operators directly to those of z3. The proofs that the two agree need `reflect2`, so
they come last, in `tests/test_bv.py`. Nothing imports them.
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


def wrap(v: int, size: int) -> int:
    """The int from `-size // 2` up to `size // 2` that is `v` modulo `size`."""
    return (v + size // 2) % size - size // 2


def _wrapping[B: "BV"](op: Callable[[int, int], int]) -> Callable[[B, int], B]:
    """The operator that does `op` on ints and wraps the result."""

    def method(self, other):
        if not isinstance(other, int):
            return NotImplemented
        self._same_width(other)
        return self.wrap(op(int(self), int(type(self)(other))))

    return method


class BV(int):
    """A bitvector of `width` bits. Use a subclass, which sets the width."""

    width: ClassVar[int]

    def __new__(cls, v: int = 0) -> Self:
        v = operator.index(v)  # not a float
        top = 2 ** (cls.width - 1)
        if not -top <= v < top:
            raise OverflowError(
                f"{v} does not fit in {cls.__name__}, from {-top} to {top - 1}; "
                f"`{cls.__name__}.wrap({v})` wraps"
            )
        return super().__new__(cls, v)

    @classmethod
    def wrap(cls, v: int) -> Self:
        """The bitvector that is `v` modulo `2**width`."""
        return cls(wrap(operator.index(v), 2**cls.width))

    def __repr__(self) -> str:
        return f"{type(self).__name__}({int(self)})"

    __str__ = int.__repr__  # z3 reads the digits

    def _same_width(self, other: int):
        if isinstance(other, BV) and other.width != self.width:
            raise TypeError(f"{self!r} and {other!r} have different widths")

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

    def _count(self, n: int) -> int:
        """z3 reads `n` as unsigned. By `width` everything is shifted out, so no more is needed."""
        self._same_width(n)
        return min(type(self)(n).unsigned(), self.width)

    def __lshift__(self, n: int) -> Self:
        return self.wrap(int(self) << self._count(n))

    def __rshift__(self, n: int) -> Self:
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

    def lshr(self, n: int) -> Self:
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
