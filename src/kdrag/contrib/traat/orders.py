"""
Orders as functions (TRAAT §2.6).

An ordering function returns ``Order.GR`` for x > y, ``Order.EQ`` for
abstract equality and ``Order.NGE`` otherwise. These are executable
counterparts of ``lex.seq_lex`` and ``multiset.mul``.
"""

from typing import Callable, Sequence, TypeVar

from kdrag.rewrite import Order

A = TypeVar("A")
B = TypeVar("B")
OrdFn = Callable[[A, B], Order]


def num_ord(x, y) -> Order:
    """
    The usual order on numbers.

    >>> num_ord(2, 1)
    <Order.GR: 1>
    """
    return Order.GR if x > y else Order.EQ if x == y else Order.NGE


def lex(ord: OrdFn, xs: Sequence, ys: Sequence) -> Order:
    """
    The n-fold lexicographic order on lists of equal length (§2.6.1).

    >>> lex(num_ord, [1, 3, 0], [1, 2, 5])
    <Order.GR: 1>
    """
    if len(xs) != len(ys):
        raise ValueError("lex compares lists of equal length", xs, ys)
    for x, y in zip(xs, ys):
        o = ord(x, y)
        if o != Order.EQ:
            return o
    return Order.EQ


def reml(ord: OrdFn, xs: list, y) -> list:
    """Remove one element equal to ``y`` from ``xs``."""
    for i, x in enumerate(xs):
        if ord(x, y) == Order.EQ:
            return xs[:i] + xs[i + 1 :]
    return xs


def mdiff(ord: OrdFn, xs: list, ys: list) -> list:
    """
    Multiset difference of lists.

    >>> mdiff(num_ord, [1, 2, 2, 3], [2, 4])
    [1, 2, 3]
    """
    for y in ys:
        xs = reml(ord, xs, y)
    return xs


def mul(ord: OrdFn, ms: list, ns: list) -> Order:
    """
    The multiset order on lists, via Lemma 2.5.6 (§2.6.2).

    >>> mul(num_ord, [5, 3, 1, 1], [4, 3, 3, 1])
    <Order.GR: 1>
    >>> mul(num_ord, [1, 2], [2, 1])
    <Order.EQ: 0>
    >>> mul(num_ord, [1], [1, 1])
    <Order.NGE: 2>
    """
    nms, mns = mdiff(ord, ns, ms), mdiff(ord, ms, ns)
    if not nms and not mns:
        return Order.EQ
    if all(any(ord(m, n) == Order.GR for m in mns) for n in nms):
        return Order.GR
    return Order.NGE
