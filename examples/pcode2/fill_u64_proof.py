"""Proof of ``fill_u64_spec``: the binary computes the model ``fill``.

The loop invariant: memory is ``fill(m0, a, w, v)``, the model after ``w``
words. A pass of the unrolled loop stores words ``w`` and ``w + 1``, which is
``fill`` unfolded twice. The rest is address arithmetic: where the pass
stores, when it stops, and that it misses the return address.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, contract
from kdrag.contrib.pcode2.proof import prove_meets_spec
from kdrag.smt import And, ForAll, Implies, LShR, ULE, ULT

from examples.pcode2.fill_u64_model import fill

a, n, x, sp = smt.BitVecs("a n x sp", 64)
load = memory.load(64, 8)

pass_words = ForAll(
    [a, n, x],
    And(
        (x - a) & 7 == 0, ULT(x - a, 8 * n), (8 * n - (x - a)) & 15 == 0, ULT(n, 2**60)
    ),
    And(
        a + 8 * LShR(x - a, 3) == x,
        16 + x + -8 == a + 8 * (LShR(x - a, 3) + 1),
        LShR(16 + x - a, 3) == LShR(x - a, 3) + 1 + 1,
        ULT(LShR(x - a, 3) + 1, n),
        Implies(16 + x - a != 8 * n, ULT(16 + x - a, 8 * n)),
        Implies(16 + x - a == 8 * n, LShR(x - a, 3) + 1 + 1 == n),
    ),
).fun(lambda a, n, x, goal: goal.by(timeout=5000))
"""A pass from RDI = x, word ``(x - a) / 8`` of the buffer, stores that word and
the next (``16 + x + -8`` is the second store's address, as the lifter writes
it), then moves two words on: to the end, or still inside."""

outside = ForAll(
    [a, n, sp, x],
    And(
        ULT(n, 2**60),
        ULE(a, a + 8 * n),
        memory.disjoint(a, 8 * n, sp, 8),
        (x - a) & 7 == 0,
        ULT(x - a, 8 * n),
    ),
    memory.disjoint(sp, 8, x, 8),
).fun(lambda a, n, sp, x, goal: goal.by(timeout=5000))
"""A word of the buffer misses the return address."""

missed = memory.load_store_disjoint(64, 8, 8)

m = smt.Array("m", smt.BitVecSort(64), smt.BitVecSort(8))
v = smt.BitVec("v", 64)
store = memory.store(64, 8)


def two_more(m, a, n, x, v, goal):
    w = LShR(x - a, 3)
    return goal.by(
        pass_words(a, n, x), fill.defn(m, a, w + 1, v), fill.defn(m, a, w + 1 + 1, v)
    )


fill_pass = ForAll(
    [m, a, n, x, v],
    And(
        (x - a) & 7 == 0, ULT(x - a, 8 * n), (8 * n - (x - a)) & 15 == 0, ULT(n, 2**60)
    ),
    store(store(fill(m, a, LShR(x - a, 3), v), x, v), 16 + x + -8, v)
    == fill(m, a, LShR(16 + x - a, 3), v),
).fun(two_more)
"""A pass's two stores, at the lifter's addresses, are two more words of ``fill``."""


def both_miss(m, a, n, sp, x, v, goal):
    return goal.by(
        pass_words(a, n, x),
        outside(a, n, sp, x),
        outside(a, n, sp, 16 + x + -8),
        missed(m, sp, x, v),
        missed(store(m, x, v), sp, 16 + x + -8, v),
    )


pass_keeps_return = ForAll(
    [m, a, n, sp, x, v],
    And(
        (x - a) & 7 == 0,
        ULT(x - a, 8 * n),
        (8 * n - (x - a)) & 15 == 0,
        ULT(n, 2**60),
        ULE(a, a + 8 * n),
        memory.disjoint(a, 8 * n, sp, 8),
    ),
    load(store(store(m, x, v), 16 + x + -8, v), sp) == load(m, sp),
).fun(both_miss)
"""A pass's two stores miss the return address."""


def prove_fill_u64(p, requires, ensures) -> kd.Proof:
    RAX, RDI, RDX, RSP, mem = p["RAX"], p["RDI"], p["RDX"], p["RSP"], p.mem
    loop = next(b for b in p.blocks if b in p.blocks[b].successors)  # the unrolled body
    ret = next(b for b in p.blocks[loop].successors if b != loop)  # the RET after it

    def kept_return(s0, s):  # the return address is still there
        return load(mem(s), RSP(s0)) == load(mem(s0), RSP(s0))

    def at_loop(s0, s):
        a, n, v = arguments(p, s0)[:3]
        k = RDI(s) - a  # bytes filled so far
        return And(
            RAX(s) == a + 8 * n,
            RDX(s) == v,
            RSP(s) == RSP(s0),
            k & 7 == 0,
            ULT(k, 8 * n),
            (8 * n - k) & 15 == 0,  # an even number of words left
            mem(s) == fill(mem(s0), a, LShR(k, 3), v),
            kept_return(s0, s),
        )

    def at_ret(s0, s):  # the model has run all n words
        a, n, v = arguments(p, s0)[:3]
        return And(
            RSP(s) == RSP(s0), mem(s) == fill(mem(s0), a, n, v), kept_return(s0, s)
        )

    def hints(block, s0, s):
        a, n, v = arguments(p, s0)[:3]
        m0, sp = mem(s0), RSP(s0)
        if block.address == loop:  # stores words w and w + 1 at x and 16 + x + -8
            x = RDI(s)
            return [
                pass_words(a, n, x),
                fill_pass(m0, a, n, x, v),
                pass_keeps_return(mem(s), a, n, sp, x, v),
            ]
        if block.address != p.address("fill_u64"):
            return []  # the entry's hints carry along its paths
        zero = smt.BitVecVal(0, 64)
        return [  # no words, or the odd first one
            fill.defn(m0, a, zero, v),
            fill.defn(m0, a, zero + 1, v),
            outside(a, n, sp, a),
            missed(m0, sp, a, v),
        ]

    called, returned, exit = contract(p, "fill_u64", requires, ensures)
    return prove_meets_spec(
        p, called, returned, exit, invariants={loop: at_loop, ret: at_ret}, hints=hints
    )
