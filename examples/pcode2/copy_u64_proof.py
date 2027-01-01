"""Proof of ``copy_u64_spec``: the binary computes the model ``copy``.

The loop invariant: memory is ``copy(m0, d, s, i)``, the model after ``i``
words, with ``i`` in RAX. A pass is ``copy`` unfolded once. The rest is that
the store misses the return address.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, contract
from kdrag.contrib.pcode2.proof import prove_meets_spec
from kdrag.smt import And, ForAll, ULE, ULT

from examples.pcode2.copy_u64_model import copy

d, n, i, sp = smt.BitVecs("d n i sp", 64)
load = memory.load(64, 8)

D, w, W = smt.BitVecs("D w W", 64)
gap = ForAll(
    [D, w, W],
    And(ULT(w, W), ULE(w + 8, W), ULT(W, 2**63), smt.UGE(D, W), smt.UGE(-D, 8)),
    And(smt.UGE(D - w, 8), smt.UGE(w - D, 8)),
).fun(lambda D, w, W, goal: goal.by())
"""Arithmetic of ``word_misses``, with ``D = sp - d`` named."""

word_misses = ForAll(
    [d, n, sp, i],
    ULT(i, n),
    ULT(n, 2**60),
    memory.disjoint(d, 8 * n, sp, 8),
    memory.disjoint(sp, 8, d + 8 * i, 8),
).fun(
    lambda d, n, sp, i, goal: goal.by(
        smt.Implies(And(ULT(i, n), ULT(n, 2**60)), ULE(8 * i + 8, 8 * n)).by(),
        gap(sp - d, 8 * i, 8 * n),
    )
)
"""Word ``i`` of the destination misses the return address."""

missed = memory.load_store_disjoint(64, 8, 8)


def prove_copy_u64(p, requires, ensures) -> kd.Proof:
    RAX, RDI, RSI, RDX, RSP = (p[r] for r in ["RAX", "RDI", "RSI", "RDX", "RSP"])
    mem = p.mem
    loop = next(b for b in p.blocks if b in p.blocks[b].successors)  # the loop body
    ret = next(b for b in p.blocks[loop].successors if b != loop)  # the RET after it

    def kept_return(s0, s):  # the return address is still there
        return load(mem(s), RSP(s0)) == load(mem(s0), RSP(s0))

    def at_loop(s0, s):
        d, src, n = arguments(p, s0)[:3]
        return And(
            RDI(s) == d,
            RSI(s) == src,
            RDX(s) == n,
            RSP(s) == RSP(s0),
            ULT(RAX(s), n),
            mem(s) == copy(mem(s0), d, src, RAX(s)),
            kept_return(s0, s),
        )

    def at_ret(s0, s):  # the model has run all n words
        d, src, n = arguments(p, s0)[:3]
        return And(
            RSP(s) == RSP(s0), mem(s) == copy(mem(s0), d, src, n), kept_return(s0, s)
        )

    def hints(block, s0, s):
        d, src, n = arguments(p, s0)[:3]
        m0, sp = mem(s0), RSP(s0)
        if block.address == loop:  # stores word i at d + 8i
            i, m = RAX(s), mem(s)
            value = load(m, src + 8 * i)
            return [
                copy.defn(m0, d, src, i + 1),
                word_misses(d, n, sp, i),
                missed(m, sp, d + 8 * i, value),
            ]
        if block.address != p.address("copy_u64"):
            return []  # the entry's hints carry along its paths
        return [copy.defn(m0, d, src, smt.BitVecVal(0, 64))]  # no words yet

    called, returned, exit = contract(p, "copy_u64", requires, ensures)
    return prove_meets_spec(
        p, called, returned, exit, invariants={loop: at_loop, ret: at_ret}, hints=hints
    )
