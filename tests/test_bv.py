"""The operators of `kdrag.bv` are those of z3: on all 4-bit values, and at the edges of other widths."""

import itertools
import operator
import pickle

import pytest

import kdrag.bv as bv
import kdrag.smt as smt
from kdrag.bv import BV, BV4, BV8, BV16

CLASSES = [getattr(bv, name) for name in bv.__all__ if name != "BV"]
OPS = {
    "+": operator.add,
    "-": operator.sub,
    "*": operator.mul,
    "&": operator.and_,
    "|": operator.or_,
    "^": operator.xor,
    "<<": operator.lshift,
    ">>": operator.rshift,
}


class BV12(BV):
    width = 12


def values(cls) -> list[int]:
    top = 2 ** (cls.width - 1)
    if cls.width <= 4:
        return list(range(-top, top))
    edges = {-top, 1 - top, -2, -1, 0, 1, 2, 3, cls.width - 1, cls.width, top - 1}
    return sorted(edges)


def value(t):
    """What z3 computes, with bitvectors as signed ints."""
    t = smt.simplify(t)
    return t.as_signed_long() if smt.is_bv(t) else smt.is_true(t)


@pytest.mark.parametrize("cls", CLASSES)
def test_operators(cls):
    def z3(v):
        return smt.BitVecVal(v, cls.width)

    for a, b in itertools.product(values(cls), repeat=2):
        x, y = cls(a), cls(b)
        for op in OPS.values():
            want = value(op(z3(a), z3(b)))
            for got in (op(x, y), op(x, b), op(a, y)):  # an int on either side
                assert type(got) is cls and int(got) == want, (op, x, y)
        for op in (operator.eq, operator.ne, operator.lt, operator.le):
            assert op(x, y) == op(x, b) == op(a, y) == value(op(z3(a), z3(b)))
        assert x.ult(y) == value(smt.ULT(z3(a), z3(b)))
        assert x.lshr(y) == value(smt.LShR(z3(a), z3(b)))
    for a in values(cls):
        x = cls(a)
        for op in (operator.neg, operator.invert):
            assert op(x) == value(op(z3(a)))
        assert abs(x) == value(smt.If(z3(a) >= 0, z3(a), -z3(a)))
        assert bool(x) == (a != 0) and hash(x) == hash(a)
        assert x.unsigned() == z3(a).as_long()


@pytest.mark.parametrize("cls", CLASSES)
def test_out_of_range(cls):
    """Only the results of operators wrap."""
    top = 2 ** (cls.width - 1)
    for v in (-top - 1, top, 2 * top, 2**200 + 1):
        makes = [cls, lambda v: cls(0) + v, lambda v: v * cls(0), lambda v: cls(0) << v]
        for make in makes:
            with pytest.raises(OverflowError, match=f"does not fit in {cls.__name__}"):
                make(v)
        assert cls.wrap(v) == value(smt.BitVecVal(v, cls.width))


def test_not_an_int():
    x = BV8(3)
    assert not isinstance(x, int) and int(x) == 3
    with pytest.raises(TypeError):
        [0, 1, 2, 3][x]  # type: ignore[ty:invalid-argument-type]
    with pytest.raises(TypeError):
        BV8(1.5)  # type: ignore[ty:invalid-argument-type]
    # Ints that do not fit can still be compared
    assert x < 128 and x != 259 and BV8(-128) != 128
    assert pickle.loads(pickle.dumps(x)) == x


def test_widths():
    for op in (*OPS.values(), operator.lt):
        with pytest.raises(TypeError, match="different widths"):
            op(BV8(1), BV16(1))
    assert BV8(1) != BV16(1)
    assert BV16(BV8(-2)) == -2 and BV4.wrap(BV16(0x1234)) == 4
    assert smt.sort_of(BV12).eq(smt.BitVecSort(12))
    with pytest.raises(NotImplementedError):
        smt.sort_of(BV)


def test_next_to_terms():
    x = smt.BitVec("x", 8)
    assert (BV8(1) + x).eq(1 + x) and (x + BV8(-1)).eq(x + -1)
