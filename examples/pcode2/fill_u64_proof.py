"""Proof of ``fill_u64_spec``.

The loop invariant: memory is ``filled(m0, a, done, v)``, the initial memory
with its first ``done`` words set to ``v``. Each store extends the prefix by
a word (``filled_store``), and a full prefix meets the spec
(``filled_meets_spec``). The lemmas reason in offsets from ``a``: z3
handles ``y < 8k`` far better than ``x - a < 8k``.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, contract
from kdrag.contrib.pcode2.proof import prove_never_fails
from kdrag.smt import And, Extract, ForAll, If, Implies, Lambda, LShR, Not, ULT

BV = smt.BitVecSort(64)
m = smt.Array("m", BV, smt.BitVecSort(8))
a, k, v, n, y, x, q = smt.BitVecs("a k v n y x q", 64)
load, store = memory.load(64, 8), memory.store(64, 8)


def byte(v, j):
    """Byte ``j`` of the little-endian word ``v``."""
    out = Extract(63, 56, v)
    for b in reversed(range(7)):
        out = If(j == b, Extract(8 * b + 7, 8 * b, v), out)
    return out


filled = kd.define(
    "filled",
    [m, a, k, v],
    Lambda([x], If(memory.within(x, a, 8 * k), byte(v, (x - a) & 7), m[x])),
)


def small(k):
    return ULT(k, 2**61 - 1)  # 8 * (k + 1) does not overflow


def _store_at(case):
    """``filled_store`` at the byte ``a + y``, in one case of ``y``."""

    def unfold(m, a, k, v, y, goal):
        stores = [a + 8 * k + j for j in range(8)]
        # the offset arithmetic first; then the store misses or hits byte a + y
        apart = Implies(
            And(small(k), Not(ULT(y, 8 * k + 8))),
            And(Not(ULT(y, 8 * k)), *(y != 8 * k + j for j in range(8))),
        ).by(timeout=5000)
        differ = Implies(
            And(*(y != 8 * k + j for j in range(8))), And(*(a + y != s for s in stores))
        ).by(timeout=5000)
        values = [Extract(8 * j + 7, 8 * j, v) for j in range(8)]
        miss = memory.read_past(64, 8)(filled(m, a, k, v), a + y, *stores, *values)
        return goal.by(
            apart,
            differ,
            miss,
            store.defn(filled(m, a, k, v), a + 8 * k, v),
            filled.defn(m, a, k, v),
            filled.defn(m, a, k + 1, v),
        )

    return ForAll(
        [m, a, k, v, y],
        small(k),
        case(k, y),
        store(filled(m, a, k, v), a + 8 * k, v)[a + y] == filled(m, a, k + 1, v)[a + y],
    ).fun(unfold)


# Every byte a + y is in the old prefix, in the new word, or beyond it.
_cases = [_store_at(lambda k, y, d=d: y == 8 * k + d) for d in range(8)]
_cases += [_store_at(lambda k, y: ULT(y, 8 * k))]
_cases += [_store_at(lambda k, y: Not(ULT(y, 8 * k + 8)))]
_cover = ForAll(
    [k, y],
    small(k),
    smt.Or(ULT(y, 8 * k), Not(ULT(y, 8 * k + 8)), *(y == 8 * k + d for d in range(8))),
).fun(lambda k, y, goal: goal.by(timeout=5000))


def _extend(m, a, k, v, goal):
    lhs = store(filled(m, a, k, v), a + 8 * k, v)
    rhs = filled(m, a, k + 1, v)
    # extensionality: compare at every byte x, at its offset x - a
    x = smt.Const("x", BV)
    pointwise = ForAll([x], small(k), lhs[x] == rhs[x]).fun(
        lambda x, goal: goal.by(
            *(c(m, a, k, v, x - a) for c in _cases), _cover(k, x - a)
        )
    )
    return goal.by(pointwise, kd.kernel.ext([BV], smt.BitVecSort(8))(lhs, rhs))


filled_store = ForAll(
    [m, a, k, v],
    small(k),
    store(filled(m, a, k, v), a + 8 * k, v) == filled(m, a, k + 1, v),
).fun(_extend)
"""Storing ``v`` just past the prefix extends it by one word."""


filled_zero = ForAll([m, a, v], filled(m, a, 0, v) == m).fun(
    lambda m, a, v, goal: goal.by(filled.defn(m, a, 0, v))
)


@kd.Theorem(
    ForAll(
        [m, a, n, v],
        ULT(n, 2**60),
        And(
            ForAll([y], ULT(y, n), load(filled(m, a, n, v), a + 8 * y) == v),
            memory.only_changed(m, filled(m, a, n, v), a, 8 * n),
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
    ).by(timeout=5000)
    l.auto(
        by=[inside, load.defn(filled(m, a, n, v), a + 8 * i), filled.defn(m, a, n, v)]
    )
    l.auto(by=[filled.defn(m, a, n, v)])


@kd.Theorem(
    ForAll(
        [m, a, k, v, q],
        And(*(Not(memory.within(q + j, a, 8 * k)) for j in range(8))),
        load(filled(m, a, k, v), q) == load(m, q),
    )
)
def filled_load_outside(l):
    """A word outside the prefix reads as in ``m``."""
    m, a, k, v, q = l.fixes()
    l.intro()
    l.auto(
        by=[load.defn(filled(m, a, k, v), q), load.defn(m, q), filled.defn(m, a, k, v)]
    )


sp, j, r = smt.BitVecs("sp j r", 64)
slot_outside = ForAll(
    [a, n, sp, j],
    And(ULT(n, 2**60), memory.disjoint(a, 8 * n, sp, 8), smt.ULE(j, n)),
    And(*(Not(memory.within(sp + i, a, 8 * j)) for i in range(8))),
).fun(lambda a, n, sp, j, goal: goal.by(timeout=5000))
"""The return slot, outside the buffer, is outside each prefix of it."""

two_words = ForAll(
    [a, n, r],
    And(ULT(n, 2**60), (r - a) & 7 == 0, ULT(r - a, 8 * n), (a + 8 * n - r) & 15 == 0),
    And(
        r == a + 8 * LShR(r - a, 3),
        r + 8 == a + 8 * (LShR(r - a, 3) + 1),
        small(LShR(r - a, 3)),
        small(LShR(r - a, 3) + 1),
        smt.ULE(LShR(r - a, 3) + 2, n),
        LShR(r + 16 - a, 3) == LShR(r - a, 3) + 2,
        Implies(r + 16 == a + 8 * n, LShR(r - a, 3) + 2 == n),  # leaving the loop
    ),
).fun(lambda a, n, r, goal: goal.by(timeout=5000))
"""In the loop, RDI and RDI + 8 are words k and k + 1; at least two words remain."""


def prove_fill_u64(p, requires, ensures) -> kd.Proof:
    RAX, RDI, RDX, RSP = p["RAX"], p["RDI"], p["RDX"], p["RSP"]
    mem = p.mem
    loop = next(b for b in p.blocks if b in p.blocks[b].successors)  # the unrolled body
    ret = next(b for b in p.blocks[loop].successors if b != loop)  # the RET after it

    def done(s0, s):  # words filled so far
        return LShR(RDI(s) - arguments(p, s0)[0], 3)

    def at_loop(s0, s):
        a, n, v = arguments(p, s0)[:3]
        return And(
            RAX(s) == a + 8 * n,
            RDX(s) == v,
            RSP(s) == RSP(s0),
            (RDI(s) - a) & 7 == 0,  # word aligned
            ULT(RDI(s) - a, 8 * n),  # inside the buffer
            (RAX(s) - RDI(s)) & 15 == 0,  # an even number of words left
            mem(s) == filled(mem(s0), a, done(s0, s), v),
        )

    def at_ret(s0, s):  # the whole buffer is filled
        a, n, v = arguments(p, s0)[:3]
        return And(RSP(s) == RSP(s0), mem(s) == filled(mem(s0), a, n, v))

    def hints(block, s0, s):
        a, n, v = arguments(p, s0)[:3]
        sp, m0 = RSP(s0), mem(s0)

        def outside(j):  # the return slot is outside the first j words
            return [slot_outside(a, n, sp, j), filled_load_outside(m0, a, j, v, sp)]

        if block.address != loop:  # entry, the odd first word, and the returns
            return [
                filled_meets_spec(m0, a, n, v),
                filled_zero(m0, a, v),
                filled_store(m0, a, 0, v),
                *outside(n),
                *outside(smt.BitVecVal(1, 64)),
            ]
        # the body stores at RDI and RDI + 8: words k and k + 1
        k = done(s0, s)
        return [
            two_words(a, n, RDI(s)),
            filled_store(m0, a, k, v),
            filled_store(m0, a, k + 1, v),
            *outside(k + 2),
        ]

    called, returned, exit = contract(p, "fill_u64", requires, ensures)
    return prove_never_fails(
        p, called, returned, exit, invariants={loop: at_loop, ret: at_ret}, hints=hints
    )
