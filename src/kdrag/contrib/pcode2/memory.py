"""Flat byte memory: folded multi-byte loads and stores, and their lemmas.

Memory is an array from addresses to bytes. ``load64(mem, a)`` and
``store64(mem, a, v)`` are definitions, so goals show them folded, like
s2n-bignum's ``read (memory :> bytes64 a) s``. Unfold them, or use
``load_store`` and ``load_store_disjoint``, when a proof needs the bytes.
"""

from functools import cache

import kdrag as kd
from kdrag import smt


def _bytes(nbytes: int, le: bool) -> range:
    return range(nbytes) if le else range(nbytes - 1, -1, -1)


@cache
def load(addr_bits: int, nbytes: int, le: bool = True) -> smt.FuncDeclRef:
    """``load<8n>(mem, a)``: the ``nbytes`` bytes at ``a``, as one bit vector."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a = smt.BitVec("a", addr_bits)
    parts = [mem[a + i if i else a] for i in _bytes(nbytes, le)]
    name = f"load{8 * nbytes}" + ("" if le else "be")
    return kd.define(name, [mem, a], smt.Concat(*reversed(parts)))


@cache
def store(addr_bits: int, nbytes: int, le: bool = True) -> smt.FuncDeclRef:
    """``store<8n>(mem, a, v)``: ``mem`` with ``v`` written at ``a``."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a = smt.BitVec("a", addr_bits)
    v = smt.BitVec("v", 8 * nbytes)
    body = mem
    for k, i in enumerate(_bytes(nbytes, le)):
        body = smt.Store(body, a + i if i else a, smt.Extract(8 * k + 7, 8 * k, v))
    name = f"store{8 * nbytes}" + ("" if le else "be")
    return kd.define(name, [mem, a, v], body)


def read(mem: smt.ExprRef, addr: smt.BitVecRef, nbytes: int, le: bool = True):
    """Load ``nbytes`` bytes. A single byte is a plain ``select``."""
    if nbytes == 1:
        return smt.Select(mem, addr)
    return load(addr.size(), nbytes, le)(mem, addr)


def write(mem: smt.ExprRef, addr: smt.BitVecRef, value: smt.BitVecRef, le: bool = True):
    """Store ``value``, whose width is a whole number of bytes."""
    nbytes = value.size() // 8
    if nbytes == 1:
        return smt.Store(mem, addr, value)
    return store(addr.size(), nbytes, le)(mem, addr, value)


def disjoint(a: smt.BitVecRef, n: int, b: smt.BitVecRef, m: int) -> smt.BoolRef:
    """The byte ranges ``[a, a+n)`` and ``[b, b+m)`` do not overlap, modulo wraparound.

    Stated with subtraction, as s2n-bignum's ``nonoverlapping``: ``b - a``
    is at least ``n`` and ``a - b`` is at least ``m``.
    """
    w = a.size()
    return smt.And(
        smt.UGE(b - a, smt.BitVecVal(n, w)), smt.UGE(a - b, smt.BitVecVal(m, w))
    )


@cache
def load_store(addr_bits: int, nbytes: int, le: bool = True) -> kd.Proof:
    """Reading back a store at the same address gives the stored value."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a, v = smt.BitVec("a", addr_bits), smt.BitVec("v", 8 * nbytes)
    ld, st = load(addr_bits, nbytes, le), store(addr_bits, nbytes, le)
    return kd.prove(
        smt.ForAll([mem, a, v], ld(st(mem, a, v), a) == v), by=[ld.defn, st.defn]
    )


@cache
def store_store(addr_bits: int, nbytes: int, le: bool = True) -> kd.Proof:
    """A store at the same address overwrites an earlier one, as a call's push does."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a = smt.BitVec("a", addr_bits)
    v, w = smt.BitVecs("v w", 8 * nbytes)
    st = store(addr_bits, nbytes, le)
    return kd.prove(
        smt.ForAll([mem, a, v, w], st(st(mem, a, v), a, w) == st(mem, a, w)),
        by=[st.defn],
    )


@cache
def load_store_disjoint(addr_bits: int, n: int, m: int, le: bool = True) -> kd.Proof:
    """A store of ``m`` bytes at ``a + d`` does not change a load of ``n`` bytes at ``a``.

    The offset ``d`` must clear both ranges (``n ≤ d ≤ 2^w - m``), which is
    ``disjoint(a, n, a + d, m)``. Stating it relative to ``a`` keeps the
    bit-vector arithmetic cheap: ``a + i = a + d + j`` cancels ``a``.
    """
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a, d = smt.BitVecs("a d", addr_bits)
    v = smt.BitVec("v", 8 * m)

    def clear(d):
        return smt.And(smt.UGE(d, n), smt.UGE(-d, m))

    def unfolded(mem, a, d, v, goal):
        stored = write(mem, a + d, v, le)
        by_store = [store(addr_bits, m, le).defn(mem, a + d, v)] if m > 1 else []

        # Every byte of the store misses every byte of the load (arithmetic only),
        # then each loaded byte is unchanged (arrays only).
        def at(x, k):
            return x + k if k else x

        apart = smt.Implies(
            clear(d),
            smt.And(*(at(a, i) != at(a + d, j) for i in range(n) for j in range(m))),
        ).by()
        bytes_ = [
            smt.Implies(clear(d), stored[at(a, i)] == mem[at(a, i)]).by(
                apart, *by_store
            )
            for i in range(n)
        ]
        loads = (
            [load(addr_bits, n, le).defn(x, a) for x in (stored, mem)] if n > 1 else []
        )
        return goal.by(*bytes_, *loads)

    return smt.ForAll(
        [mem, a, d, v],
        smt.Implies(
            clear(d), read(write(mem, a + d, v, le), a, n, le) == read(mem, a, n, le)
        ),
    ).fun(unfolded)
