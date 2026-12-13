"""Prove the AutoCorres copies by per-PC invariants over each entry point."""

from collections.abc import Callable

import kdrag as kd
from kdrag.contrib.cbmc import RETURNED_PC, Block, Function, Program, StateRef, WorldRef
from kdrag.contrib.cbmc.memory import (
    indexed_byte_access,
    indexed_byte_bound,
    valid_byte_range,
)
from kdrag.contrib.cbmc.proof import discharge_call_safety, prove_invariant
from kdrag.datatype import datatype_replace
from kdrag.smt import (
    And,
    BitVec,
    BitVecVal,
    BitVecs,
    BoolRef,
    Const,
    DatatypeRef,
    ExprRef,
    Ext,
    ForAll,
    FuncDeclRef,
    If,
    Implies,
    Length,
    Not,
    Or,
    SeqRef,
    Store,
    ULE,
    ULT,
)

# One copy an entry point makes: (dst, src, size, world before the copy).
type Copy = tuple[ExprRef, ExprRef, ExprRef, WorldRef]


def copy_lemmas(
    program: Program, valid_copy: FuncDeclRef, copied_world: FuncDeclRef
) -> tuple[kd.Proof, kd.Proof, kd.Proof, kd.Proof]:
    """Facts about the model: copying zero bytes, one more byte, and the source."""
    heap = program.World.heap
    world = Const("world", program.World)
    d, r, n, k, j = BitVecs("dst src size count offset", 64)
    zero = kd.prove(
        ForAll([world, d, r], copied_world(world, d, r, 0) == world),
        unfold=[copied_world],
    )

    # One more byte: the copy of k + 1 bytes stores byte k into the copy of k.
    def next_heap(world: WorldRef, d: ExprRef, r: ExprRef, k: ExprRef) -> ExprRef:
        """The heap after copying k bytes, then byte k."""
        return Store(heap(copied_world(world, d, r, k)), d + k, heap(world)[r + k])

    after = copied_world(world, d, r, k + 1)
    at = kd.prove(
        ForAll(
            [world, d, r, k, j],
            Implies(k != -1, heap(after)[d + j] == next_heap(world, d, r, k)[d + j]),
        ),
        by=[copied_world.defn],
        timeout=5000,
    )
    step = kd.Lemma(
        ForAll(
            [world, d, r, k],
            Implies(
                k != -1,
                after
                == copied_world(world, d, r, k).update_field(
                    heap, next_heap(world, d, r, k)
                ),
            ),
        )
    )
    w0, d0, r0, k0 = step.fixes()
    witness = Ext(heap(copied_world(w0, d0, r0, k0 + 1)), next_heap(w0, d0, r0, k0))
    step.auto(by=[copied_world.defn, at(w0, d0, r0, k0, witness - d0)], timeout=5000)

    # Disjoint ranges: copying never changes the bytes still to be read.
    # A valid range does not wrap around; with that, disjointness is plain
    # unsigned arithmetic.
    no_wrap = kd.prove(
        ForAll(
            [world, d, n],
            Implies(valid_byte_range(program, world, d, n), ULE(d, d + n)),
        ),
    )
    ranges = And(
        ULT(k, n), ULE(d, d + n), ULE(r, r + n), Or(ULE(d + n, r), ULE(r + n, d))
    )
    # Source byte k is not among the first k destination bytes. As one
    # 64-bit query this takes 1.5s or more, so split on which range is first.
    inside = kd.prove(
        ForAll(
            [r, n, k],
            Implies(
                And(ULT(k, n), ULE(r, r + n)), And(ULE(r, r + k), ULT(r + k, r + n))
            ),
        )
    )
    outside = kd.Lemma(ForAll([d, r, n, k], Implies(ranges, Not(ULT(r + k - d, k)))))
    d1, r1, n1, k1 = outside.fixes()
    outside.intro()
    outside.have(And(ULE(r1, r1 + k1), ULT(r1 + k1, r1 + n1)), by=[inside(r1, n1, k1)])
    outside.cases(ULE(d1 + n1, r1), ULE(r1 + n1, d1))
    outside.auto()  # the destination comes first
    outside.auto()  # the source comes first: r + k < d
    outside = outside.qed()
    apart = kd.Lemma(
        ForAll(
            [world, d, r, n, k],
            Implies(
                ranges, heap(copied_world(world, d, r, k))[r + k] == heap(world)[r + k]
            ),
        )
    )
    w1, d1, r1, n1, k1 = apart.fixes()
    apart.auto(by=[copied_world.defn(w1, d1, r1, k1), outside(d1, r1, n1, k1)])
    apart = apart.qed()
    source = kd.Lemma(
        ForAll(
            [world, d, r, n, k],
            Implies(
                And(valid_copy(world, d, r, n), ULT(k, n)),
                heap(copied_world(world, d, r, k))[r + k] == heap(world)[r + k],
            ),
        )
    )
    w1, d1, r1, n1, k1 = source.fixes()
    source.auto(
        by=[
            valid_copy.defn(w1, d1, r1, n1),
            no_wrap(w1, d1, n1),
            no_wrap(w1, r1, n1),
            apart(w1, d1, r1, n1, k1),
        ]
    )
    source = source.qed()
    # A copy changes only the heap.
    same = kd.prove(
        ForAll(
            [world, d, r, k],
            copied_world(world, d, r, k)
            == world.update_field(heap, heap(copied_world(world, d, r, k))),
        ),
        unfold=[copied_world],
    )
    return zero, step.qed(), source, same


def memcpy_facts(
    program: Program,
    valid_copy: FuncDeclRef,
    copied_world: FuncDeclRef,
    call: Callable[[StateRef], Copy],
) -> tuple[
    Function,
    Callable[[StateRef], dict[int, BoolRef]],
    tuple[int, int],
    tuple[FuncDeclRef, FuncDeclRef, FuncDeclRef, FuncDeclRef],
]:
    """memcpy's loop invariant, for the call ``call(state)`` describes.

    ``call(state)`` gives the expected copy. Returns memcpy, its facts, the
    PCs of its declaration and loop body blocks, and its dst, src, size and
    i slots.
    """
    memcpy = program.functions["memcpy"]
    dst, src, size, i, d, s = (
        memcpy.locals[f"memcpy::{n}"]
        for n in ("dest", "src", "size", "1::i", "1::d", "1::s")
    )
    blocks = sorted(memcpy.blocks)
    head = memcpy.loop_heads[0]
    leave, body = memcpy.blocks[head].successors
    (back,) = memcpy.blocks[body].successors
    frame_of, world_of = program.State.frame, program.State.world

    def facts(state: StateRef) -> dict[int, BoolRef]:
        """The facts at each PC of memcpy."""
        frame, world = frame_of(state), world_of(state)
        D, S, N, W = call(state)
        common = And(
            dst(frame) == D, src(frame) == S, size(frame) == N, valid_copy(W, D, S, N)
        )
        before = And(common, world == W)
        # The loop only writes the heap, so the checks can read every other
        # field off the starting world.
        unchanged = [
            field(world) == field(W)
            for field in (program.World.object_size, program.World.next_object)
        ] + [var(world) == var(W) for var in program.globals.values()]
        loop = And(
            common,
            ULE(i(frame), N),
            d(frame) == D,
            s(frame) == S,
            world == copied_world(W, D, S, i(frame)),
            *unchanged,
        )
        done = And(common, world == copied_world(W, D, S, N))
        return {
            memcpy.entry_pc: before,
            blocks[1]: before,
            head: loop,
            body: And(loop, ULT(i(frame), N)),
            back: loop,
            leave: done,
            blocks[-1]: And(done, memcpy.return_value(frame) == D),
            RETURNED_PC: And(done, memcpy.return_value(frame) == D),
        }

    return memcpy, facts, (blocks[1], body), (dst, src, size, i)


def prove_memcpy(
    program: Program,
    specs: dict[str, BoolRef],
    valid_copy: FuncDeclRef,
    copied_world: FuncDeclRef,
) -> dict[str, kd.Proof]:
    """Prove each of ``specs``, keyed by entry point."""
    # Check that the premises admit disjoint interior slices of one object.
    empty = program.zero_world
    assert isinstance(empty, DatatypeRef)
    live_world = datatype_replace(
        empty,
        next_object=BitVecVal(3, 8),
        live=Store(program.World.live(empty), 2, True),
        object_size=Store(program.World.object_size(empty), 2, 6),
    )
    base = 2 << 56
    kd.prove(
        And(
            valid_copy(live_world, base + 4, base + 1, 2),
            valid_copy(live_world, base + 2, base + 4, 2),
        ),
        unfold=[valid_copy],
    )
    kd.prove(Not(valid_copy(live_world, base + 2, base + 1, 2)), unfold=[valid_copy])
    kd.prove(valid_copy(empty, 0, 0, 0), unfold=[valid_copy])
    lemmas = copy_lemmas(program, valid_copy, copied_world)
    return {
        name: prove_entry(program, name, statement, valid_copy, copied_world, lemmas)
        for name, statement in specs.items()
    }


def prove_entry(
    program: Program,
    name: str,
    statement: BoolRef,
    valid_copy: FuncDeclRef,
    copied_world: FuncDeclRef,
    lemmas: tuple[kd.Proof, kd.Proof, kd.Proof, kd.Proof],
) -> kd.Proof:
    """Prove one entry point's spec, with memcpy's facts for each call it makes."""
    copy_zero, copy_step, read_original, copy_same = lemmas
    frame_of, world_of, stack = (
        program.State.frame,
        program.State.world,
        program.State.call_stack,
    )
    theorem = kd.Lemma(statement)
    *args, initial_world = theorem.fixes()
    requires = theorem.intro()
    entry = program.functions[name]
    params = [entry.locals[p] for p in entry.parameters]

    def has_args(frame: ExprRef) -> BoolRef:
        """The entry point's parameters hold its arguments."""
        return And(*(slot(frame) == a for slot, a in zip(params, args, strict=True)))

    # The copies each entry point makes: (dst, src, size, world before).
    copies: list[Copy]
    match name:
        case "memcpy_seq":
            dst, scratch, src, size = args
            staged = copied_world(initial_world, scratch, src, size)
            copies = [(scratch, src, size, initial_world), (dst, scratch, size, staged)]
        case "memcpy_int":
            dst, src = args
            copies = [(dst, src, BitVecVal(4, 64), initial_world)]
        case _:
            dst, src, size = args
            copies = [(dst, src, size, initial_world)]

    def copied(c: Copy) -> WorldRef:
        """The world after copy ``c``."""
        dst_c, src_c, size_c, before = c
        return copied_world(before, dst_c, src_c, size_c)

    facts: dict[str, Callable[[StateRef], dict[int, BoolRef]]] = {}
    contexts: dict[str, Callable[[SeqRef], BoolRef]] = {}
    if name == "memcpy":

        def call(state: StateRef) -> Copy:
            """memcpy called directly: the only copy."""
            return copies[0]

        contexts[name] = lambda calls: Length(calls) == 0
    else:
        # The entry point's straight-line blocks, and the world at each.
        calls = sorted(pc for pc, block in entry.blocks.items() if block.callee)
        blocks = sorted(entry.blocks)
        tmp = entry.locals[f"{name}::$tmp::return_value_memcpy"]

        def site(calls_: SeqRef) -> list[BoolRef]:
            """Which call the suspended entry point is waiting at."""
            top = calls_[0]
            return [And(entry.recognizer(top), entry.pc(top) == pc) for pc in calls]

        def call(state: StateRef) -> Copy:
            """The copy of the call the entry point is waiting at."""
            at = site(stack(state))
            if len(copies) == 1:
                return copies[0]
            (d0, s0, n0, w0), (d1, s1, n1, w1) = copies
            return (
                If(at[0], d0, d1),
                If(at[0], s0, s1),
                If(at[0], n0, n1),
                If(at[0], w0, w1),
            )

        def entry_facts(state: StateRef) -> dict[int, BoolRef]:
            """The facts at each PC of the entry point.

            The world is the one after the calls completed so far; after the
            last call, the temporary and then the return value hold dst.
            """
            frame, world = frame_of(state), world_of(state)
            out = {}
            for pc in [*blocks, RETURNED_PC]:
                done = sum(c < pc for c in calls) if pc != RETURNED_PC else len(calls)
                now = initial_world if done == 0 else copied(copies[done - 1])
                fact = And(has_args(frame), world == now)
                if done == len(calls):
                    first = pc == min(
                        block_pc for block_pc in blocks if block_pc > calls[-1]
                    )
                    value = tmp(frame) if first else entry.return_value(frame)
                    fact = And(fact, value == dst)
                out[pc] = fact
            return out

        facts[name] = entry_facts
        contexts[name] = lambda calls_: Length(calls_) == 0
        contexts["memcpy"] = lambda calls_: And(
            Length(calls_) == 1, has_args(calls_[0]), Or(*site(calls_))
        )

    mc, mc_facts, (decl, body), (dst_, src_, size_, i_) = memcpy_facts(
        program, valid_copy, copied_world, call
    )
    facts["memcpy"] = mc_facts
    if name == "memcpy":
        contexts["memcpy"] = lambda calls_: Length(calls_) == 0

    def hints(
        fn: Function, block: Block, before: StateRef, event: ExprRef, after: StateRef
    ) -> list[kd.Proof]:
        """Lemma instances for each block's step."""
        frame = frame_of(before)
        D, S, N, i = dst_(frame), src_(frame), size_(frame), i_(frame)
        W = call(before)[3]
        if fn is mc and block.pc in (decl, body):
            # Copying keeps every field but the heap.
            same = [copy_same(W, D, S, i), copy_same(W, D, S, i + 1)]
        else:
            same = []
        if fn is mc and block.pc == decl:
            return [copy_zero(W, D, S)]
        if fn is mc and block.pc == body:
            # Byte i of each range is at D + i and S + i; the copy so far
            # stores byte i next, and has not touched the source.
            access = indexed_byte_access(program)
            return [
                copy_step(W, D, S, i),
                read_original(W, D, S, N, i),
                valid_copy.defn(W, D, S, N),
                access(W, D, N, i),
                access(W, S, N, i),
                *same,
            ]
        if fn is not mc and block.callee and len(copies) == 2:
            # Copying bytes keeps both ranges' object metadata.
            return [
                kd.prove(
                    Implies(requires, valid_copy(staged, dst, scratch, size)),
                    unfold=[valid_copy, copied_world],
                )
            ]
        return []

    def safety_hints(
        fn: Function, block: Block, before: StateRef, event: ExprRef, after: StateRef
    ) -> list[kd.Proof]:
        """Lemma instances for the loop body's pointer checks."""
        if fn is not mc or block.pc != body:
            return []
        frame = frame_of(before)
        D, S, N, i = dst_(frame), src_(frame), size_(frame), i_(frame)
        W = call(before)[3]
        bound = indexed_byte_bound(program)
        return [valid_copy.defn(W, D, S, N), bound(W, D, N, i), bound(W, S, N, i)]

    proof = prove_invariant(
        program,
        program.entry(name, *args, world=initial_world),
        requires,
        facts,
        contexts,
        hints,
        safety_hints=safety_hints,
    )
    discharge_call_safety(program, theorem, proof.reachable, proof.step)
    final = theorem.fix()
    by = [proof.reachable(final), proof.at[name, RETURNED_PC].defn(final)]
    by += [copied_world.defn(c[3], *c[:3]) for c in copies]
    theorem.auto(by=by, timeout=5000)
    return theorem.qed()
