"""Buffers of 64-bit words, without the machine: lemmas the models share.

``apart`` and ``grow`` are the address arithmetic of one more word. Induction
on a word count goes through ``Int``, since kdrag has no bit-vector induction;
``int2bv_succ`` and ``int2bv_small`` bridge back.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.smt import And, ForAll, ULT

a, n, i, x = smt.BitVecs("a n i x", 64)
k = smt.Int("k")

apart = ForAll(
    [a, i, n], ULT(i, n), ULT(n, 2**60), memory.disjoint(a + 8 * i, 8, a + 8 * n, 8)
).fun(lambda a, i, n, goal: goal.by(timeout=5000))
"""Word ``n`` of the buffer misses each earlier word."""

grow = ForAll(
    [a, n, x],
    ULT(n, 2**60 - 1),
    smt.Not(memory.within(x, a, 8 * (n + 1))),
    And(smt.Not(memory.within(x, a, 8 * n)), smt.Not(memory.within(x, a + 8 * n, 8))),
).fun(lambda a, n, x, goal: goal.by(timeout=5000))
"""A byte outside ``n + 1`` words is outside ``n`` words and outside word ``n``."""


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
