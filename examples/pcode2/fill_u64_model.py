"""The model in fill_u64's spec, and what it means. No machine here.

``fill`` is the C loop ``for (i = 0; i < n; i++) a[i] = v;`` as a function on
memory. ``fill_meets_spec`` reads it back: every word is ``v``, and nothing
outside the buffer changes.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.int import induct_nat
from kdrag.smt import And, ArraySort, BitVecSort, ForAll, Function, If, ULT

Mem = ArraySort(BitVecSort(64), BitVecSort(8))
m = smt.Const("m", Mem)
a, n, v, i = smt.BitVecs("a n v i", 64)
k = smt.Int("k")
load, store = memory.load(64, 8), memory.store(64, 8)

fill = Function(
    "fill_u64.fill", Mem, BitVecSort(64), BitVecSort(64), BitVecSort(64), Mem
)
fill = kd.define(
    "fill_u64.fill",
    [m, a, n, v],
    If(n == 0, m, store(fill(m, a, n - 1, v), a + 8 * (n - 1), v)),
)
"""``for (i = 0; i < n; i++) a[i] = v;`` on memory ``m``: little-endian stores."""


def meets_spec(m, a, n, v):
    """Words ``0 .. n-1`` of ``fill(m, a, n, v)`` are ``v``; the rest is ``m``."""
    after = fill(m, a, n, v)
    return And(
        ForAll([i], ULT(i, n), load(after, a + 8 * i) == v),
        memory.only_changed(m, after, a, 8 * n),
    )


apart = ForAll(
    [a, i, n], ULT(i, n), ULT(n, 2**60), memory.disjoint(a + 8 * i, 8, a + 8 * n, 8)
).fun(lambda a, i, n, goal: goal.by(timeout=5000))
"""Word ``n`` of the buffer misses each earlier word."""

x = smt.BitVec("x", 64)
grow = ForAll(
    [a, n, x],
    ULT(n, 2**60 - 1),
    smt.Not(memory.within(x, a, 8 * (n + 1))),
    And(smt.Not(memory.within(x, a, 8 * n)), smt.Not(memory.within(x, a + 8 * n, 8))),
).fun(lambda a, n, x, goal: goal.by(timeout=5000))
"""A byte outside ``n + 1`` words is outside ``n`` words and outside word ``n``."""


@kd.Theorem(
    ForAll(
        [m, a, n, v],
        ULT(n, 2**60 - 1),
        meets_spec(m, a, n, v),
        meets_spec(m, a, n + 1, v),
    )
)
def fill_succ(l):
    """One more word: the store at ``a + 8n`` sets word ``n`` and misses the others."""
    m, a, n, v = l.fixes()
    l.intros()
    before = fill(m, a, n, v)
    # fill(m, a, n + 1, v) is one more store, at a + 8n
    l.have(
        fill(m, a, n + 1, v) == store(before, a + 8 * n, v),
        by=[fill.defn(m, a, n + 1, v)],
    )
    l.split()
    i = l.fix()  # word i is v: the new word, or an earlier one the store misses
    l.intro()
    l.auto(
        by=[
            memory.load_store(64, 8)(before, a + 8 * n, v),
            memory.load_store_disjoint(64, 8, 8)(before, a + 8 * i, a + 8 * n, v),
            apart(a, i, n),
        ]
    )
    x = l.fix()  # a byte outside n + 1 words is outside n words and the new one
    l.intro()
    l.auto(by=[memory.select_store(64, 8)(before, a + 8 * n, v, x), grow(a, n, x)])


def int_blast() -> smt.Solver:
    """z3 with its integer-blasting bit-vector solver. The default one times out
    relating ``Int2BV`` to bit-vector arithmetic, even without quantifiers."""
    solver = smt.Solver()
    solver.set("smt.bv.solver", 2)
    return solver


int2bv_succ = kd.prove(
    ForAll([k], smt.Int2BV(k + 1, 64) == smt.Int2BV(k, 64) + 1), solver=int_blast
)
int2bv_small = kd.prove(
    ForAll([k], k >= 0, k < 2**60 - 1, ULT(smt.Int2BV(k, 64), 2**60 - 1)),
    solver=int_blast,
)


@kd.Theorem(
    ForAll([m, a, v, k], k >= 0, k < 2**60, meets_spec(m, a, smt.Int2BV(k, 64), v))
)
def fill_meets_spec_int(l):
    """By induction on the number of words, as an integer."""
    m, a, v, k = l.fixes()
    l.intro()
    l.induct(k, using=induct_nat)
    l.auto(by=[fill.defn(m, a, smt.BitVecVal(0, 64), v)])  # no words: fill is m
    k = l.fix()
    l.intros()
    # k + 1 words are k words and one more, which fill_succ adds
    l.auto(by=[int2bv_succ(k), int2bv_small(k), fill_succ(m, a, smt.Int2BV(k, 64), v)])


@kd.Theorem(ForAll([m, a, n, v], ULT(n, 2**60), meets_spec(m, a, n, v)))
def fill_meets_spec(l):
    """Every word of the buffer is ``v``, and nothing outside it changes."""
    m, a, n, v = l.fixes()
    l.intro()
    l.auto(by=[fill_meets_spec_int(m, a, v, smt.BV2Int(n))])
