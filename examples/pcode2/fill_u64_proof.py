"""Proof of ``fill_u64_spec``.

The loop invariant: memory is ``filled(m0, a, k, v)``, the initial memory
with its first ``k`` bytes holding copies of ``v``. Storing ``v`` just past
the prefix extends it by a word (``filled_store``), and a prefix of all
``n`` words meets the spec (``filled_meets_spec``).
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, contract
from kdrag.contrib.pcode2.memory import within
from kdrag.contrib.pcode2.proof import prove_meets_spec
from kdrag.smt import And, ForAll, If, Implies, Lambda, Not, ULE, ULT

BV = smt.BitVecSort(64)
m = smt.Array("m", BV, smt.BitVecSort(8))
a, k, v, n, x, i, sp = smt.BitVecs("a k v n x i sp", 64)
load, store, byte = memory.load(64, 8), memory.store(64, 8), memory.byte(64, 8)

filled = kd.define(
    "filled",
    [m, a, k, v],
    Lambda(x, If(within(x, a, k), byte(v, (x - a) & 7), m[x])),
)


def aligned(k):
    """Whole words, with room for one more."""
    return And(k & 7 == 0, ULT(k, 2**63))


next_word = ForAll(
    [a, k, x],
    aligned(k),
    And(
        Implies(
            within(x, a + k, 8), And(x - (a + k) == (x - a) & 7, within(x, a, k + 8))
        ),
        Implies(Not(within(x, a + k, 8)), within(x, a, k) == within(x, a, k + 8)),
    ),
).fun(lambda a, k, x, goal: goal.by())
"""A byte in the word at ``a + k`` has the same offset mod 8 from ``a``; any
other byte is in both prefixes or in neither."""


@ForAll(
    [m, a, k, v],
    aligned(k),
    store(filled(m, a, k, v), a + k, v) == filled(m, a, k + 8, v),
).fun
def filled_store(m, a, k, v, goal):
    """Storing ``v`` just past the prefix extends it by a word."""
    lhs, rhs = store(filled(m, a, k, v), a + k, v), filled(m, a, k + 8, v)
    # extensionality: the two arrays agree at every byte x
    pointwise = ForAll([x], aligned(k), lhs[x] == rhs[x]).fun(
        lambda x, goal: goal.by(
            memory.select_store(64, 8)(filled(m, a, k, v), a + k, v, x),
            filled.defn(m, a, k, v),
            filled.defn(m, a, k + 8, v),
            next_word(a, k, x),
        )
    )
    return goal.by(pointwise, kd.kernel.ext([BV], smt.BitVecSort(8))(lhs, rhs))


filled_zero = ForAll([m, a, v], filled(m, a, 0, v) == m).fun(
    lambda m, a, v, goal: goal.by(filled.defn(m, a, 0, v))
)


@kd.Theorem(
    ForAll(
        [m, a, n, v],
        ULT(n, 2**60),
        And(
            ForAll([i], ULT(i, n), load(filled(m, a, 8 * n, v), a + 8 * i) == v),
            memory.only_changed(m, filled(m, a, 8 * n, v), a, 8 * n),
        ),
    )
)
def filled_meets_spec(l):
    """A full prefix is the spec: every word is ``v``, and the rest is ``m``."""
    m, a, n, v = l.fixes()
    l.intro()
    l.split()
    i = l.fix()
    l.intro()
    # word i covers offsets 8i .. 8i+7, all inside the prefix
    inside = Implies(
        And(ULT(n, 2**60), ULT(i, n)),
        And(*(ULT(8 * i + j, 8 * n) for j in range(8))),
    ).by()
    l.auto(
        by=[
            inside,
            load.defn(filled(m, a, 8 * n, v), a + 8 * i),
            filled.defn(m, a, 8 * n, v),
            byte.defn,
        ]
    )
    l.auto(by=[filled.defn(m, a, 8 * n, v)])


@kd.Theorem(
    ForAll(
        [m, a, k, v, x],
        And(*(Not(within(x + j, a, k)) for j in range(8))),
        load(filled(m, a, k, v), x) == load(m, x),
    )
)
def filled_load_outside(l):
    """A word outside the prefix reads as in ``m``."""
    m, a, k, v, x = l.fixes()
    l.intro()
    l.auto(
        by=[load.defn(filled(m, a, k, v), x), load.defn(m, x), filled.defn(m, a, k, v)]
    )


slot_outside = ForAll(
    [a, n, sp, k],
    And(ULT(n, 2**60), memory.disjoint(a, 8 * n, sp, 8), ULE(k, 8 * n)),
    And(*(Not(within(sp + j, a, k)) for j in range(8))),
).fun(lambda a, n, sp, k, goal: goal.by(timeout=5000))
"""The return address, outside the buffer, is outside each prefix of it."""


def prove_fill_u64(p, requires, ensures) -> kd.Proof:
    RAX, RDI, RDX, RSP, mem = p["RAX"], p["RDI"], p["RDX"], p["RSP"], p.mem
    loop = next(b for b in p.blocks if b in p.blocks[b].successors)  # the unrolled body
    ret = next(b for b in p.blocks[loop].successors if b != loop)  # the RET after it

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
            mem(s) == filled(mem(s0), a, k, v),
        )

    def at_ret(s0, s):  # the whole buffer is filled
        a, n, v = arguments(p, s0)[:3]
        return And(RSP(s) == RSP(s0), mem(s) == filled(mem(s0), a, 8 * n, v))

    def hints(block, s0, s):
        a, n, v = arguments(p, s0)[:3]
        m0, sp = mem(s0), RSP(s0)

        def outside(k):  # the return address is outside the first k bytes
            return [slot_outside(a, n, sp, k), filled_load_outside(m0, a, k, v, sp)]

        if block.address == loop:  # the body stores at a + k and a + k + 8
            k = RDI(s) - a
            return [
                filled_store(m0, a, k, v),
                filled_store(m0, a, k + 8, v),
                *outside(k + 16),
            ]
        # entry, the odd first word, and the returns
        return [
            filled_meets_spec(m0, a, n, v),
            filled_zero(m0, a, v),
            filled_store(m0, a, smt.BitVecVal(0, 64), v),
            *outside(8 * n),
        ]

    called, returned, exit = contract(p, "fill_u64", requires, ensures)
    return prove_meets_spec(
        p, called, returned, exit, invariants={loop: at_loop, ret: at_ret}, hints=hints
    )
