"""Arrays that compile to flat memory written in place, and bitsets on top of them.

An ordinary ``Array`` compiles to a function value: every ``Store`` adds a link to a
chain that ``Select`` walks. ``flat_array(K, V)`` is an array in a wrapper type,
with ``const``, ``get`` and ``set`` defined as ``K``, ``Select`` and ``Store`` on
the array inside. Proofs unfold those definitions; the compiler instead emits
operations on a persistent array (see ``_flat`` in ``_compile``). That the two agree
is tested, not proved.

>>> import kdrag as kd
>>> from kdrag import smt
>>> from kdrag.contrib.wasm import WasmFunction
>>> F = flat_array(smt.BitVecSort(16), smt.IntSort())
>>> a = F.set(F.set(F.const(7), 3, 10), 3, 20)
>>> WasmFunction([], F.get(a, 3) + F.get(a, 4))()
27
>>> kd.prove(F.get(a, 3) == 20, by=[F.get.defn, F.set.defn])
|= FlatArray(BitVec(16),Int).get(FlatArray(BitVec(16),Int).set(FlatArray(BitVec(16),Int).set(FlatArray(BitVec(16),Int).const(7), 3, 10), 3, 20), 3) == 20

The newest version of an array is read and written in constant time. An older version
keeps its contents for 256 more writes and traps after that: reading one walks the
writes made since, and writing one copies the array. Memory is never freed, not even
between calls, so a module that makes many arrays runs out and traps.
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.smt as smt
from kdrag.smt import ForAll


class FlatArray(NamedTuple):
    sort: smt.DatatypeSortRef
    const: smt.FuncDeclRef
    get: smt.FuncDeclRef
    set: smt.FuncDeclRef


# What the compiler looks up: the flat sorts, with their key and value sorts, and
# the operation each function is.
FLAT_SORTS: dict[smt.SortRef, tuple[smt.SortRef, smt.SortRef]] = {}
FLAT_OPS: dict[smt.FuncDeclRef, str] = {}


@functools.cache
def flat_array(K: smt.SortRef, V: smt.SortRef) -> FlatArray:
    """Arrays from ``K``, a bitvector of at most 31 bits, to ``V``, a scalar."""
    if not isinstance(K, smt.BitVecSortRef) or K.size() > 31:
        raise NotImplementedError(
            f"flat arrays are indexed by at most 31 bits, not by {K}"
        )
    if not (
        V in (smt.BoolSort(), smt.IntSort())
        or (isinstance(V, smt.BitVecSortRef) and V.size() <= 64)
    ):
        raise NotImplementedError(f"flat arrays hold Bool, Int or BitVec, not {V}")
    name = f"FlatArray({K},{V})"
    S = kd.Struct(name, ("arr", smt.ArraySort(K, V)))
    a, k, v = smt.Const("a", S), smt.Const("k", K), smt.Const("v", V)
    F = FlatArray(
        sort=S,
        const=kd.define(f"{name}.const", [v], S(smt.K(K, v))),
        get=kd.define(f"{name}.get", [a, k], a.arr[k]),
        set=kd.define(f"{name}.set", [a, k, v], S(smt.Store(a.arr, k, v))),
    )
    FLAT_SORTS[S] = (K, V)
    FLAT_OPS.update({F.const: "const", F.get: "get", F.set: "set"})
    return F


class BitSet(NamedTuple):
    sort: smt.DatatypeSortRef
    empty: smt.ExprRef
    mem: smt.FuncDeclRef
    add: smt.FuncDeclRef
    arr: smt.FuncDeclRef
    mem_eq: kd.Proof
    arr_empty: kd.Proof
    arr_add: kd.Proof


@functools.cache
def bitset(width: int) -> BitSet:
    """Sets of ``BitVec(width)``, 64 to a word of a flat array.

    ``arr`` is the z3 set a bitset stands for.

    >>> B = bitset(16)
    >>> B.arr_add
    |= ForAll([a, k],
           BitSet(16).arr(BitSet(16).add(a, k)) ==
           Store(BitSet(16).arr(a), k, True))
    """
    K, W = smt.BitVecSort(width), smt.BitVecSort(64)
    pad = max(0, 7 - width)  # at least one bit is left to index words
    F = flat_array(smt.BitVecSort(width + pad - 6), W)
    a, w = smt.Const("a", F.sort), smt.Const("w", W)
    j, k = smt.Consts("j k", K)
    name = f"BitSet({width})"

    def word(k):
        return smt.Extract(width + pad - 1, 6, smt.ZeroExt(pad, k))

    def bit(k):
        return 1 << smt.ZeroExt(58, smt.Extract(5, 0, smt.ZeroExt(pad, k)))

    empty = F.const(0)
    mem = kd.define(f"{name}.mem", [a, k], F.get(a, word(k)) & bit(k) != 0)
    add = kd.define(
        f"{name}.add", [a, k], F.set(a, word(k), F.get(a, word(k)) | bit(k))
    )
    arr = kd.define(f"{name}.arr", [a], smt.Lambda([k], mem(a, k)))
    flat = [F.const.defn, F.get.defn, F.set.defn]
    mem_eq = kd.prove(ForAll([a, k], mem(a, k) == arr(a)[k]), by=[arr.defn])
    # the only bitvector reasoning: setting bit k of a word changes only bit k
    or_bit = kd.prove(
        ForAll(
            [w, j, k],
            word(j) == word(k),
            ((w | bit(k)) & bit(j) != 0) == smt.Or(j == k, w & bit(j) != 0),
        )
    )

    @kd.Theorem(ForAll([a, k], arr(add(a, k)) == smt.Store(arr(a), k, True)))
    def arr_add(l):
        a, k = l.fixes()
        l.ext()
        j = l.fix()
        old = F.get(a, word(k))
        l.auto(
            by=[
                mem_eq(add(a, k), j),
                mem_eq(a, j),
                mem.defn(add(a, k), j),
                mem.defn(a, j),
                add.defn(a, k),
                F.set.defn(a, word(k), old | bit(k)),
                F.get.defn(add(a, k), word(j)),
                F.get.defn(a, word(j)),
                F.get.defn(a, word(k)),
                or_bit(old, j, k),
            ]
        )

    return BitSet(
        sort=F.sort,
        empty=empty,
        mem=mem,
        add=add,
        arr=arr,
        mem_eq=mem_eq,
        arr_empty=kd.prove(
            arr(empty) == smt.EmptySet(K), by=[arr.defn, mem.defn, *flat]
        ),
        arr_add=arr_add,
    )
