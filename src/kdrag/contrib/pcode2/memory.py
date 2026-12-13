"""Flat byte memory: folded multi-byte loads and stores, and their lemmas.

Memory is an array from addresses to bytes. ``load64(mem, a)`` and
``store64(mem, a, v)`` are definitions, so goals show them folded, like
s2n-bignum's ``read (memory :> bytes64 a) s``. ``lemmas`` supplies the
read-over-write lemmas a proof usually needs, and ``prove_never_fails`` passes
them by default.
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
    f = kd.define(name, [mem, a], smt.Concat(*reversed(parts)))
    _defs[f.get_id()] = ("load", nbytes, f)
    return f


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
    f = kd.define(name, [mem, a, v], body)
    _defs[f.get_id()] = ("store", nbytes, f)
    return f


_defs: dict[int, tuple[str, int, smt.FuncDeclRef]] = {}


def lemmas(*exprs: smt.ExprRef) -> list[kd.Proof]:
    """Read-over-write lemmas for the load and store widths in ``exprs``.

    z3 instantiates them modulo the equalities it knows, such as
    ``mem(s) = store64(...)`` from an invariant, which a syntactic rewrite misses.
    """
    widths: dict[str, set[int]] = {"load": set(), "store": set()}
    w, le = None, True
    for e in exprs:
        for t in kd.utils.subterms(e):
            if smt.is_select(t) or smt.is_store(t):
                if isinstance(
                    t.sort() if smt.is_select(t) else t.sort().range(),
                    smt.BitVecSortRef,
                ):
                    widths["load" if smt.is_select(t) else "store"].add(1)
            elif smt.is_app(t) and t.decl().get_id() in _defs:
                kind, nbytes, f = _defs[t.decl().get_id()]
                widths[kind].add(nbytes)
                w, le = f.domain(1).size(), not f.name().endswith("be")
    if w is None or not widths["store"]:
        return []
    return [
        *(load_store(w, n, le) for n in widths["store"] if n > 1),
        *(store_store(w, n, le) for n in widths["store"] if n > 1),
        *(
            load_store_disjoint(w, n, m, le)
            for n in widths["load"]
            for m in widths["store"]
            if n > 1 or m > 1
        ),
    ]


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


def disjoint(a: smt.BitVecRef, n, b: smt.BitVecRef, m) -> smt.BoolRef:
    """The byte ranges ``[a, a+n)`` and ``[b, b+m)`` do not overlap, modulo wraparound.

    Stated with subtraction, as s2n-bignum's ``nonoverlapping``: ``b - a``
    is at least ``n`` and ``a - b`` is at least ``m``. Lengths may be terms.
    """
    return smt.And(smt.UGE(b - a, n), smt.UGE(a - b, m))


def within(x: smt.BitVecRef, a: smt.BitVecRef, n) -> smt.BoolRef:
    """Address ``x`` is in ``[a, a+n)``, modulo wraparound."""
    return smt.ULT(x - a, n)


def only_changed(
    m0: smt.ArrayRef, m1: smt.ArrayRef, a: smt.BitVecRef, n
) -> smt.BoolRef:
    """``m1`` is ``m0`` outside ``[a, a+n)``: s2n-bignum's ``MAYCHANGE [memory :> bytes(a, n)]``."""
    x = smt.Const("x", a.sort())
    return smt.ForAll([x], smt.Implies(smt.Not(within(x, a, n)), m1[x] == m0[x]))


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
    """A store at the same address overwrites an earlier one, as a second push does."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a = smt.BitVec("a", addr_bits)
    v, w = smt.BitVecs("v w", 8 * nbytes)
    st = store(addr_bits, nbytes, le)
    return kd.prove(
        smt.ForAll([mem, a, v, w], st(st(mem, a, v), a, w) == st(mem, a, w)),
        by=[st.defn],
    )


@cache
def read_past(addr_bits: int, m: int) -> kd.Proof:
    """Pure arrays: reading ``x`` past ``m`` stores at other indices reads ``mem``."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    x = smt.BitVec("x", addr_bits)
    ys = [smt.BitVec(f"y{j}", addr_bits) for j in range(m)]
    bs = [smt.BitVec(f"b{j}", 8) for j in range(m)]
    chain = mem
    for y, b in zip(ys, bs):
        chain = smt.Store(chain, y, b)
    return kd.prove(
        smt.ForAll(
            [mem, x, *ys, *bs],
            smt.Implies(smt.And(*(x != y for y in ys)), chain[x] == mem[x]),
        )
    )


@cache
def load_store_disjoint(addr_bits: int, n: int, m: int, le: bool = True) -> kd.Proof:
    """A store of ``m`` bytes at ``b`` does not change a load of ``n`` bytes at ``a``
    when ``disjoint(a, n, b, m)``.

    z3 instantiates it modulo equalities, so it serves as a default hint for
    stack and buffer accesses. Its trigger, ``load(store(mem, b, v), a)``, has
    no arithmetic: a trigger such as ``store(mem, a + d, v)`` only matches
    when z3 happens to order the arguments of ``a + d`` the same way, which
    depends on everything else in the context.
    """
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a, b = smt.BitVecs("a b", addr_bits)
    v = smt.BitVec("v", 8 * m)
    by_offset = _load_store_offset(addr_bits, n, m, le)
    return smt.ForAll(
        [mem, a, b, v],
        smt.Implies(
            disjoint(a, n, b, m),
            read(write(mem, b, v, le), a, n, le) == read(mem, a, n, le),
        ),
    ).fun(lambda mem, a, b, v, goal: goal.by(by_offset(mem, a, b - a, v)))


@cache
def _load_store_offset(addr_bits: int, n: int, m: int, le: bool = True) -> kd.Proof:
    """``load_store_disjoint`` with the store at ``a + d``, where ``d`` clears both ranges."""
    mem = smt.Array("mem", smt.BitVecSort(addr_bits), smt.BitVecSort(8))
    a, d = smt.BitVecs("a d", addr_bits)
    v = smt.BitVec("v", 8 * m)

    def clear(d):
        return smt.And(smt.UGE(d, n), smt.UGE(-d, m))

    def at(x, k):
        return x + k if k else x

    # Split the bit-vector arithmetic from the arrays: z3 is slow on the two
    # together (6 s for 8 bytes), fast on each alone.
    def bytewise(mem, a, d, v, goal):
        apart = smt.Implies(
            clear(d),
            smt.And(*(at(a, i) != at(a + d, j) for i in range(n) for j in range(m))),
        ).by()
        # the definition's store chain, in its order
        byte = [smt.Extract(8 * k + 7, 8 * k, v) for k in range(m)]
        stores = [at(a + d, i) for i in _bytes(m, le)]
        misses = [
            read_past(addr_bits, m)(mem, at(a, i), *stores, *byte) for i in range(n)
        ]
        defs = [store(addr_bits, m, le).defn(mem, a + d, v)] if m > 1 else []
        if n > 1:
            defs += [
                load(addr_bits, n, le).defn(x, a)
                for x in (write(mem, a + d, v, le), mem)
            ]
        return goal.by(apart, *misses, *defs)

    return smt.ForAll(
        [mem, a, d, v],
        smt.Implies(
            clear(d), read(write(mem, a + d, v, le), a, n, le) == read(mem, a, n, le)
        ),
    ).fun(bytewise)
