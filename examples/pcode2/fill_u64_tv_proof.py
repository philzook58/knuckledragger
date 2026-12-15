"""Proof of ``fill_u64_tv_spec``: the binary follows a checked run of the C code.

The invariant at the binary's loop says where the C run is: at its loop
head, after ``k / 8`` iterations (``k`` bytes stored), with the binary's memory
as its heap. One pass of the unrolled loop is two C iterations; the odd
first word is one. C stores, which address bytes within the object, are
machine stores (``c_step``), because a valid range's offsets do not overflow.
"""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import RETURNED_PC
from kdrag.contrib.cbmc.memory import valid_byte_range
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, contract
from kdrag.contrib.pcode2.proof import prove_meets_spec
from kdrag.smt import And, ForAll, Implies, LShR, ULE, ULT

from examples.pcode2.fill_u64_tv_spec import (
    C,
    c_call,
    checked_run,
    checked_trace,
    ensures,
    fill_u64_tv_spec,
    heap,
    mem,
    p,
    requires,
    RSP,
    State,
)

f = C.functions["fill_u64"]
store8 = C.memory_ops["store8"]
store64, load64 = memory.store(64, 8), memory.load(64, 8)

# ---------------------------------------------------------------- checked runs

s1, s2, s3 = smt.Consts("s1 s2 s3", State)
ss = smt.Const("ss", smt.SeqSort(State))
i = smt.Int("i")


def snoc(ss, s2, s3, goal):
    """Each step of ``ss ++ [z]`` is a step of ``ss`` or the new last one."""
    ext, n = smt.Concat(ss, smt.Unit(s3)), smt.Length(ss)

    def worker(i, goal):
        return goal.by(
            Implies(
                And(i >= 0, i + 1 < n), And(ext[i] == ss[i], ext[i + 1] == ss[i + 1])
            ).by(),
            Implies(
                And(i >= 0, i + 1 == n), And(ext[i] == ss[n - 1], ext[i + 1] == s3)
            ).by(),
        )

    steps = ForAll(
        [i],
        And(i >= 0, i + 1 < n + 1),
        smt.Or(
            And(i + 1 < n, ext[i] == ss[i], ext[i + 1] == ss[i + 1]),
            And(i + 1 == n, ext[i] == ss[n - 1], ext[i + 1] == s3),
        ),
    ).fun(worker)
    return goal.by(
        checked_trace.defn(ss),
        checked_trace.defn(ext),
        Implies(n > 0, ext[0] == ss[0]).by(),
        (ext[n] == s3).by(),
        steps,
    )


checked_trace_snoc = ForAll(
    [ss, s2, s3],
    checked_trace(ss),
    ss[smt.Length(ss) - 1] == s2,
    C.step(s2, 0, s3),
    And(
        checked_trace(smt.Concat(ss, smt.Unit(s3))),
        smt.Concat(ss, smt.Unit(s3))[0] == ss[0],
        smt.Concat(ss, smt.Unit(s3))[smt.Length(ss)] == s3,
    ),
).fun(snoc)

checked_run_refl = ForAll([s1], checked_run(s1, s1)).fun(
    lambda s1, goal: goal.by(checked_run.defn(s1, s1), checked_trace.defn(smt.Unit(s1)))
)


@kd.Theorem(
    ForAll([s1, s2, s3], checked_run(s1, s2), C.step(s2, 0, s3), checked_run(s1, s3))
)
def checked_run_step(l):
    s1, s2, s3 = l.fixes()
    l.intros()
    l.unfold(checked_run, at=0)
    ss, _ = l.obtain(0)
    l.unfold(checked_run)
    l.exists(smt.Concat(ss, smt.Unit(s3)))
    l.auto(by=[checked_trace_snoc(ss, s2, s3)])


# ---------------------------------------------------------------- the C loop

a, n, v, k, u, x, sp = smt.BitVecs("a n v k u x sp", 64)
h = smt.Array("h", smt.BitVecSort(64), smt.BitVecSort(8))
w0 = smt.Const("w0", C.World)
c0 = smt.Const("c0", State)

entry = f.entry_pc
(head,) = f.loop_heads
leave, body = f.blocks[head].successors
(back,) = f.blocks[body].successors
(ret,) = f.blocks[leave].successors


def at(pc, k, h, w0=w0, a=a, n=n, v=v):
    """fill_u64 at ``pc`` after ``k`` iterations, called directly, with heap ``h``."""
    frame = f.constructor(pc, a, n, v, k)
    return State.mk(frame, smt.Empty(smt.SeqSort(C.Frame)), w0.update_field(heap, h))


def ptr(a, k):
    """Word ``k`` of ``a`` as C addresses it: an offset within ``a``'s object."""
    offset = C.pointer_offset(a) + 8 * smt.Extract(55, 0, k)
    return smt.Concat(C.pointer_object(a), offset)


def safe(w0, a, n, k):
    return And(ULT(k, n), ULT(n, 2**60), valid_byte_range(C, w0, a, 8 * n))


def moves(pc, step):
    """``∀ a n v k h w0, hyp → step(before, 0, after)`` by the block at ``pc``.

    ``step(a, n, v, k, h, w0)`` gives ``(hyp, before, after)``.
    """
    vs = [a, n, v, k, h, w0]

    def worker(a, n, v, k, h, w0, goal):
        _, b, c = step(a, n, v, k, h, w0)
        return goal.by(
            C.step.defn(b, 0, c), f.blocks[pc].step.defn(b, 0, c), timeout=10000
        )

    hyp, b, c = step(*vs)
    return ForAll(vs, hyp, C.step(b, 0, c)).fun(worker)


enter = moves(
    entry,
    lambda a, n, v, k, h, w0: (
        True,
        at(entry, 0, heap(w0), w0, a, n, v),
        at(head, 0, heap(w0), w0, a, n, v),
    ),
)
go_in = moves(
    head,
    lambda a, n, v, k, h, w0: (
        ULT(k, n),
        at(head, k, h, w0, a, n, v),
        at(body, k, h, w0, a, n, v),
    ),
)
go_out = moves(
    head,
    lambda a, n, v, k, h, w0: (
        ULE(n, k),
        at(head, k, h, w0, a, n, v),
        at(leave, k, h, w0, a, n, v),
    ),
)
store = moves(  # passes all 13 of its checks
    body,
    lambda a, n, v, k, h, w0: (
        safe(w0, a, n, k),
        at(body, k, h, w0, a, n, v),
        at(back, k + 1, store8(h, ptr(a, k), v), w0, a, n, v),
    ),
)
loop_back = moves(
    back,
    lambda a, n, v, k, h, w0: (
        True,
        at(back, k, h, w0, a, n, v),
        at(head, k, h, w0, a, n, v),
    ),
)
done = moves(
    leave,
    lambda a, n, v, k, h, w0: (
        True,
        at(leave, k, h, w0, a, n, v),
        at(ret, k, h, w0, a, n, v),
    ),
)
returns = moves(
    ret,
    lambda a, n, v, k, h, w0: (
        True,
        at(ret, k, h, w0, a, n, v),
        at(RETURNED_PC, k, h, w0, a, n, v),
    ),
)


def run(c0, states, *steps):
    """``checked_run(c0, states[0]) → checked_run(c0, states[-1])``, from ``steps``."""
    return [*steps, *(checked_run_step(c0, s, t) for s, t in zip(states, states[1:]))]


c_start = ForAll(
    [a, n, v, w0], checked_run(at(entry, 0, heap(w0)), at(head, 0, heap(w0)))
).fun(
    lambda a, n, v, w0, goal: goal.by(
        checked_run_refl(at(entry, 0, heap(w0), w0, a, n, v)),
        *run(
            at(entry, 0, heap(w0), w0, a, n, v),
            [at(pc, 0, heap(w0), w0, a, n, v) for pc in (entry, head)],
            enter(a, n, v, 0, heap(w0), w0),
        ),
    )
)
"""The call reaches the loop head."""


def iterate(c0, a, n, v, k, h, w0, goal):
    h1 = store8(h, ptr(a, k), v)
    states = [
        at(head, k, h, w0, a, n, v),
        at(body, k, h, w0, a, n, v),
        at(back, k + 1, h1, w0, a, n, v),
        at(head, k + 1, h1, w0, a, n, v),
    ]
    steps = [
        go_in(a, n, v, k, h, w0),
        store(a, n, v, k, h, w0),
        loop_back(a, n, v, k + 1, h1, w0),
    ]
    return goal.by(*run(c0, states, *steps))


c_iter = ForAll(
    [c0, a, n, v, k, h, w0],
    safe(w0, a, n, k),
    checked_run(c0, at(head, k, h)),
    checked_run(c0, at(head, k + 1, store8(h, ptr(a, k), v))),
).fun(iterate)
"""One iteration stores word ``k``."""


def leaving(c0, a, n, v, k, h, w0, goal):
    states = [at(pc, k, h, w0, a, n, v) for pc in (head, leave, ret, RETURNED_PC)]
    steps = [
        go_out(a, n, v, k, h, w0),
        done(a, n, v, k, h, w0),
        returns(a, n, v, k, h, w0),
    ]
    return goal.by(*run(c0, states, *steps))


c_exit = ForAll(
    [c0, a, n, v, k, h, w0],
    ULE(n, k),
    checked_run(c0, at(head, k, h)),
    checked_run(c0, at(RETURNED_PC, k, h)),
).fun(leaving)
"""After ``n`` iterations the call returns."""


def bytewise(w0, a, n, k, h, v, goal):
    obj, offset = C.pointer_object(a), C.pointer_offset(a)
    # The offset of each byte of word k does not overflow: it is at a + 8k + j.
    fits = And(
        ULT(k, n),
        ULT(n, 2**60),
        offset >= 0,
        ULE(8 * n, 2**55 - smt.ZeroExt(8, offset)),
    )
    at_byte = Implies(
        fits,
        And(
            *(
                smt.Concat(obj, offset + 8 * smt.Extract(55, 0, k) + j) == a + 8 * k + j
                for j in range(8)
            )
        ),
    ).by(timeout=5000)
    return goal.by(
        at_byte,
        Implies(safe(w0, a, n, k), fits).by(),
        store8.defn(h, ptr(a, k), v),
        store64.defn(h, a + 8 * k, v),
    )


store8_eq_store64 = ForAll(
    [w0, a, n, k, h, v],
    safe(w0, a, n, k),
    store8(h, ptr(a, k), v) == store64(h, a + 8 * k, v),
).fun(bytewise)
"""In a valid range, C's store of word ``k`` is the machine's store at ``a + 8k``."""

c_step = ForAll(
    [c0, a, n, v, k, h, w0, x, u],
    And(safe(w0, a, n, k), x == a + 8 * k, u == v),
    checked_run(c0, at(head, k, h)),
    checked_run(c0, at(head, k + 1, store64(h, x, u))),
).fun(
    lambda c0, a, n, v, k, h, w0, x, u, goal: goal.by(
        c_iter(c0, a, n, v, k, h, w0), store8_eq_store64(w0, a, n, k, h, v)
    )
)
"""One iteration, with its store as the binary writes it: ``store64(h, x, u)``."""

# ---------------------------------------------------------------- the binary's loop

moved = 16 + x  # RDI after a pass, as the lifter writes it
word = LShR(x - a, 3)
words = ForAll(
    [a, n, x],
    And(
        (x - a) & 7 == 0, ULT(x - a, 8 * n), (8 * n - (x - a)) & 15 == 0, ULT(n, 2**60)
    ),
    And(
        a + 8 * word == x,
        moved + -8 == a + 8 * (word + 1),
        LShR(moved - a, 3) == word + 1 + 1,
        ULT(word + 1, n),
        Implies(moved - a != 8 * n, ULT(moved - a, 8 * n)),
        Implies(moved - a == 8 * n, word + 1 + 1 == n),
    ),
).fun(lambda a, n, x, goal: goal.by(timeout=5000))
"""A pass from RDI = x stores words ``(x - a) / 8`` and the next, then moves two words on."""

no_wrap = ForAll(
    [w0, a, n],
    And(ULT(n, 2**60), valid_byte_range(C, w0, a, 8 * n)),
    ULE(a, a + 8 * n),
).fun(lambda w0, a, n, goal: goal.by(timeout=5000))
"""A valid C range does not wrap around the address space."""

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


def prove_fill_u64_tv() -> kd.Proof:
    RAX, RDI, RDX = p["RAX"], p["RDI"], p["RDX"]
    loop = next(b for b in p.blocks if b in p.blocks[b].successors)  # the unrolled body
    exit_ret = next(
        b for b in p.blocks[loop].successors if b != loop
    )  # the RET after it

    def follow(w0, goal):
        """The binary, for any C world ``w0``."""

        def at_loop(s0, s):
            a, n, v = arguments(p, s0)[:3]
            k = RDI(s) - a  # bytes stored so far
            return And(
                RAX(s) == a + 8 * n,
                RDX(s) == v,
                RSP(s) == RSP(s0),
                k & 7 == 0,
                ULT(k, 8 * n),
                (8 * n - k) & 15 == 0,  # an even number of words left
                load64(mem(s), RSP(s0)) == load64(mem(s0), RSP(s0)),
                # C has run k / 8 iterations, to this memory
                checked_run(c_call(s0, w0), at(head, LShR(k, 3), mem(s), w0, a, n, v)),
            )

        def at_ret(s0, s):
            a, n, v = arguments(p, s0)[:3]
            return And(
                RSP(s) == RSP(s0),
                load64(mem(s), RSP(s0)) == load64(mem(s0), RSP(s0)),
                checked_run(c_call(s0, w0), at(RETURNED_PC, n, mem(s), w0, a, n, v)),
            )

        def hints(block, s0, s):
            a, n, v = arguments(p, s0)[:3]
            m0, sp0, c = mem(s0), RSP(s0), c_call(s0, w0)
            if block.address == loop:  # two C iterations, at the binary's stores
                x, u = RDI(s), RDX(s)
                x2 = 16 + x + -8  # the second MOV's address
                k = LShR(x - a, 3)
                m1 = store64(mem(s), x, u)
                return [
                    words(a, n, x),
                    no_wrap(w0, a, n),
                    c_step(c, a, n, v, k, mem(s), w0, x, u),
                    c_step(c, a, n, v, k + 1, m1, w0, x2, u),
                    c_exit(c, a, n, v, k + 1 + 1, store64(m1, x2, u), w0),
                    outside(a, n, sp0, x),
                    outside(a, n, sp0, x2),
                    missed(mem(s), sp0, x, u),
                    missed(m1, sp0, x2, u),
                ]
            if block.address != p.address("fill_u64"):
                return []  # the entry's hints carry along its paths
            zero = smt.BitVecVal(0, 64)
            return [  # no words, or the odd first one
                c_start(a, n, v, w0),
                c_step(c, a, n, v, zero, m0, w0, a, v),
                c_exit(c, a, n, v, zero, m0, w0),
                c_exit(c, a, n, v, zero + 1, store64(m0, a, v), w0),
                no_wrap(w0, a, n),
                outside(a, n, sp0, a),
                missed(m0, sp0, a, v),
            ]

        called, returned, exit = contract(
            p, "fill_u64", lambda s0: requires(s0, w0), lambda s0, t: ensures(s0, t, w0)
        )
        return goal.exact(
            prove_meets_spec(
                p,
                called,
                returned,
                exit,
                invariants={loop: at_loop, exit_ret: at_ret},
                hints=hints,
            )
        )

    return fill_u64_tv_spec.fun(follow)


if __name__ == "__main__":
    print(kd.pretty_expr(prove_fill_u64_tv().thm))
