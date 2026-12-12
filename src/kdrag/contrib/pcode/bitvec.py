"""Bit-vector memory accesses and population counts for p-code."""

import functools

from kdrag import define
import kdrag.smt as smt
from kdrag.smt import Array, BitVec, BitVecVal, Concat, Extract, Store


def SelectConcat(
    a: smt.ArrayRef, addr: smt.BitVecRef | int, n: int, le=True
) -> smt.BitVecRef:
    """
    Concat out of an array.
    n is number of bytes.
    Flag is for little endian concatenation vs big endian.

    >>> x = smt.BitVec("x", 8)
    >>> a = smt.Lambda([x], x)
    >>> smt.simplify(SelectConcat(a, 1, 1))
    1
    >>> smt.simplify(SelectConcat(a, 0, 2))
    256
    >>> smt.simplify(SelectConcat(a, 0, 2, le=False))
    1
    """
    assert n > 0
    if n == 1:
        return a[addr]
    elif le:
        return Concat([a[addr + n - i - 1] for i in range(n)])
    else:
        return Concat([a[addr + i] for i in range(n)])


@functools.cache
def select_concats(bits, size, le=True):
    _a = Array("a", smt.BitVecSort(bits), smt.BitVecSort(8))
    _addr = BitVec("addr", bits)
    return define(
        f"select{size}{'le' if le else 'be'}",
        [_a, _addr],
        SelectConcat(_a, _addr, size // 8, le=le),
    )


def select_concat(
    a: smt.ArrayRef, addr: smt.BitVecRef | int, n: int, le=True
) -> smt.BitVecRef:
    """
    >>> mem = Array("mem", smt.BitVecSort(64), smt.BitVecSort(8))
    >>> select_concat(mem, 0, 2)
    select16le(mem, 0)
    """
    if n == 1:
        return a[addr]
    else:
        return select_concats(a.domain().size(), n * 8, le=le)(a, addr)


def StoreConcat(
    a: smt.ArrayRef, addr: smt.BitVecRef | int, data: smt.BitVecRef, le=True
) -> smt.ArrayRef:
    """
    Store multiple bytes into an array.

    >>> a = Array("a", smt.BitVecSort(8), smt.BitVecSort(8))
    >>> smt.simplify(StoreConcat(a, 0, BitVecVal(258, 16)))
    Store(Store(a, 0, 2), 1, 1)
    >>> smt.simplify(SelectConcat(StoreConcat(a, 6, BitVecVal(258, 16)), 6, 2))
    258
    >>> smt.simplify(SelectConcat(StoreConcat(a, 6, BitVecVal(258, 16), le=False), 6, 2, le=False))
    258
    """
    n = data.size()
    assert n % 8 == 0
    for offset in range(n // 8):
        if le:
            a = Store(a, addr + offset, Extract(8 * offset + 7, 8 * offset, data))
        else:
            a = Store(
                a,
                addr + n // 8 - offset - 1,
                Extract(8 * offset + 7, 8 * offset, data),
            )
    return a


@functools.cache
def store_concats(bits, size, le=True):
    _a = Array("a", smt.BitVecSort(bits), smt.BitVecSort(8))
    _addr = BitVec("addr", bits)
    data = BitVec("data", size)
    return define(
        f"store{size}{'le' if le else 'be'}",
        [_a, _addr, data],
        StoreConcat(_a, _addr, data, le=le),
    )


def store_concat(
    a: smt.ArrayRef, addr: smt.BitVecRef | int, data: smt.BitVecRef, le=True
) -> smt.ArrayRef:
    n = data.size()
    if n == 8:
        return Store(a, addr, data)
    else:
        return store_concats(a.domain().size(), n, le=le)(a, addr, data)


def PopCount(x: smt.BitVecRef) -> smt.BitVecRef:
    """
    >>> smt.simplify(PopCount(BitVecVal(6, 3)))
    2
    """
    size = x.size()
    out = BitVecVal(0, size)
    for i in range(size):
        out += (x >> i) & 1
    return out


@functools.cache
def popcounts(size: int) -> smt.FuncDeclRef:
    x = BitVec("x", size)
    return define("popcount" + str(size), [x], PopCount(x))


def popcount(x: smt.BitVecRef):
    return popcounts(x.size())(x)
