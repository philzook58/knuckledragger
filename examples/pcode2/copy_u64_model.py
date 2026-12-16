"""The model in copy_u64's spec, and what it means. No machine here.

``copy`` is the C loop ``for (i = 0; i < n; i++) d[i] = s[i];`` as a function
on memory. Each word is read from memory as the loop has left it, so ``copy``
also says what happens when the buffers overlap. ``copy_meets_spec`` reads it
back when they don't: word ``i`` of ``d`` is word ``i`` of ``s``, and nothing
outside ``d`` changes.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.int import induct_nat
from kdrag.smt import And, ArraySort, BitVecSort, ForAll, Function, If, ULT

from examples.pcode2.words import apart, grow, int2bv_small, int2bv_succ

Mem = ArraySort(BitVecSort(64), BitVecSort(8))
m, m1 = smt.Consts("m m1", Mem)
d, s, n, i, x, ln = smt.BitVecs("d s n i x ln", 64)
k = smt.Int("k")
load, store = memory.load(64, 8), memory.store(64, 8)

copy = Function(
    "copy_u64.copy", Mem, BitVecSort(64), BitVecSort(64), BitVecSort(64), Mem
)
before = copy(m, d, s, n - 1)
copy = kd.define(
    "copy_u64.copy",
    [m, d, s, n],
    If(n == 0, m, store(before, d + 8 * (n - 1), load(before, s + 8 * (n - 1)))),
)
"""``for (i = 0; i < n; i++) d[i] = s[i];`` on memory ``m``: word by word, forwards."""


def meets_spec(m, d, s, n):
    """Words ``0 .. n-1`` of ``d`` are those of ``s`` in ``m``; the rest is ``m``."""
    after = copy(m, d, s, n)
    return And(
        ForAll([i], ULT(i, n), load(after, d + 8 * i) == load(m, s + 8 * i)),
        memory.only_changed(m, after, d, 8 * n),
    )


def apart_n(n):
    return memory.disjoint(d, 8 * n, s, 8 * n)


load_unchanged = ForAll(
    [m, m1, d, ln, x],
    memory.only_changed(m, m1, d, ln),
    memory.disjoint(x, 8, d, ln),
    load(m1, x) == load(m, x),
).fun(lambda m, m1, d, ln, x, goal: goal.by(load.defn(m, x), load.defn(m1, x)))
"""A load outside the bytes that changed reads the same."""

D, w = smt.BitVecs("D w", 64)
gap = ForAll(
    [D, w],
    ULT(w, 2**63),
    smt.UGE(D, w + 8),
    smt.UGE(-D, w + 8),
    And(smt.UGE(D - w, 8), smt.UGE(w - D, w)),
).fun(lambda D, w, goal: goal.by())
"""Arithmetic of ``shrink`` with ``D = d - s`` and ``w = 8n`` named. Stated about
``d``, ``s`` and ``n`` it takes 0.3 to 3.4 s, depending on the seed."""

shrink = ForAll(
    [d, s, n],
    ULT(n, 2**60 - 1),
    apart_n(n + 1),
    And(apart_n(n), memory.disjoint(s + 8 * n, 8, d, 8 * n)),
).fun(lambda d, s, n, goal: goal.by(gap(d - s, 8 * n)))
"""Apart for ``n + 1`` words: apart for ``n``, and word ``n`` of ``s`` misses them."""


@kd.Theorem(
    ForAll(
        [m, d, s, n],
        ULT(n, 2**60 - 1),
        apart_n(n + 1),
        smt.Implies(apart_n(n), meets_spec(m, d, s, n)),
        meets_spec(m, d, s, n + 1),
    )
)
def copy_succ(l):
    """One more word: the store at ``d + 8n`` copies word ``n``, which no earlier
    store touched, and misses the words before it."""
    m, d, s, n = l.fixes()
    l.intros()
    c = copy(m, d, s, n)
    new = load(c, s + 8 * n)  # the word the store writes
    l.have(meets_spec(m, d, s, n), by=[shrink(d, s, n)])
    l.have(
        copy(m, d, s, n + 1) == store(c, d + 8 * n, new),
        by=[copy.defn(m, d, s, n + 1)],
    )
    l.have(
        new == load(m, s + 8 * n),
        by=[shrink(d, s, n), load_unchanged(m, c, d, 8 * n, s + 8 * n)],
    )
    l.split()
    i = l.fix()
    l.intro()
    l.cases(i == n, ULT(i, n))
    with l.case(i == n):  # the new word: read back what the store wrote
        l.auto(by=[memory.load_store(64, 8)(c, d + 8 * n, new)])
    with l.case(ULT(i, n)):  # an earlier word: the store misses it
        l.auto(
            by=[
                memory.load_store_disjoint(64, 8, 8)(c, d + 8 * i, d + 8 * n, new),
                apart(d, i, n),
            ]
        )
    x = l.fix()  # a byte outside n + 1 words is outside n words and the new one
    l.intro()
    l.auto(
        by=[
            shrink(d, s, n),
            memory.select_store(64, 8)(c, d + 8 * n, load(c, s + 8 * n), x),
            grow(d, n, x),
        ]
    )


@kd.Theorem(
    ForAll(
        [m, d, s, k],
        k >= 0,
        k < 2**60,
        smt.Implies(apart_n(smt.Int2BV(k, 64)), meets_spec(m, d, s, smt.Int2BV(k, 64))),
    )
)
def copy_meets_spec_int(l):
    """By induction on the number of words, as an integer."""
    m, d, s, k = l.fixes()
    l.intro()
    l.induct(k, using=induct_nat)
    l.auto(by=[copy.defn(m, d, s, smt.BitVecVal(0, 64))])  # no words: copy is m
    k = l.fix()
    l.intros()
    # k + 1 words are k words and one more, which copy_succ adds
    l.auto(
        by=[
            int2bv_succ(k),
            int2bv_small(k),
            shrink(d, s, smt.Int2BV(k, 64)),
            copy_succ(m, d, s, smt.Int2BV(k, 64)),
        ]
    )


@kd.Theorem(ForAll([m, d, s, n], ULT(n, 2**60), apart_n(n), meets_spec(m, d, s, n)))
def copy_meets_spec(l):
    """When the buffers don't overlap, ``d`` ends as ``s`` was, and nothing else changes."""
    m, d, s, n = l.fixes()
    l.intros()
    l.auto(by=[copy_meets_spec_int(m, d, s, smt.BV2Int(n))])
