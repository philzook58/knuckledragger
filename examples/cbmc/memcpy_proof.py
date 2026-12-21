"""Prove the AutoCorres copies by per-PC invariants over each entry point."""

from collections.abc import Callable

import kdrag as kd
from kdrag.contrib.cbmc import RETURNED_PC, Block, Function, Program, StateRef, WorldRef
from kdrag.contrib.cbmc.memory import (
    indexed_byte_access,
    indexed_byte_bound,
    valid_byte_range,
)
from kdrag.contrib.cbmc.proof import PCInvariant, finish_meets_spec, prove_invariant
from kdrag.datatype import datatype_replace
from kdrag.smt import (
    And,
    BitVec,
    BitVecVal,
    BitVecs,
    BoolRef,
    Const,
    DatatypeRef,
    Exists,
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
) -> tuple[kd.Proof, kd.Proof, kd.Proof, kd.Proof, kd.Proof, kd.Proof]:
    """Facts about the model: copying zero bytes, one more byte, and the source."""
    heap = program.World.heap
    world = Const("world", program.World)
    dst, src, size, count, offset = BitVecs("dst src size count offset", 64)
    zero = kd.prove(
        ForAll([world, dst, src], copied_world(world, dst, src, 0) == world),
        unfold=[copied_world],
    )

    # One more byte: the copy of k + 1 bytes stores byte k into the copy of k.
    def next_heap(
        world: WorldRef, dst: ExprRef, src: ExprRef, count: ExprRef
    ) -> ExprRef:
        """The heap after copying k bytes, then byte k."""
        return Store(
            heap(copied_world(world, dst, src, count)),
            dst + count,
            heap(world)[src + count],
        )

    after = copied_world(world, dst, src, count + 1)
    at = kd.prove(
        ForAll(
            [world, dst, src, count, offset],
            Implies(
                count != -1,
                heap(after)[dst + offset]
                == next_heap(world, dst, src, count)[dst + offset],
            ),
        ),
        by=[copied_world.defn],
        timeout=5000,
    )
    step = kd.Lemma(
        ForAll(
            [world, dst, src, count],
            Implies(
                count != -1,
                after
                == copied_world(world, dst, src, count).update_field(
                    heap, next_heap(world, dst, src, count)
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
            [world, dst, size],
            Implies(valid_byte_range(program, world, dst, size), ULE(dst, dst + size)),
        ),
    )
    ranges = And(
        ULT(count, size),
        ULE(dst, dst + size),
        ULE(src, src + size),
        Or(ULE(dst + size, src), ULE(src + size, dst)),
    )
    # Source byte k is not among the first k destination bytes. As one
    # 64-bit query this takes 1.5s or more, so split on which range is first
    # and prove each order from only the facts it needs.
    inside = kd.prove(
        ForAll(
            [src, size, count],
            Implies(
                And(ULT(count, size), ULE(src, src + size)),
                And(ULE(src, src + count), ULT(src + count, src + size)),
            ),
        )
    )
    dst_first = kd.Lemma(
        ForAll(
            [dst, src, size, count],
            ULE(dst, dst + size),
            ULE(dst + size, src),
            ULE(src, src + count),
            Not(ULT(src + count - dst, count)),
        )
    )
    d, s, n, k = dst_first.fixes()
    no_wrap_dst, dst_below, no_wrap_src = dst_first.intros()
    # Each 64-bit query sees only the facts it needs: extra adders make it slow.
    dst_le_src = dst_first.have(ULE(d, s), by=[])
    dst_first.clear(no_wrap_dst)
    dst_first.clear(dst_below)
    # Name the gap s - d: it fits below s, so adding k cannot wrap.
    g = BitVec("g", 64)
    gap = dst_first.have(Exists(g, g + d == s))
    with dst_first:
        dst_first.exists(s - d)
        dst_first.auto()
    g, gap = dst_first.obtain(gap)
    gap_le_src = dst_first.have(ULE(g, s), by=[])
    dst_first.clear(dst_le_src)
    dst_first.have(ULE(k, g + k), by=[])
    dst_first.clear(gap_le_src)
    dst_first.clear(no_wrap_src)
    dst_first.auto()
    dst_first = dst_first.qed()
    src_first = kd.Lemma(
        ForAll(
            [dst, src, size, count],
            ULT(src + count, src + size),
            ULE(src + size, dst),
            ULE(src, src + count),
            Not(ULT(src + count - dst, count)),
        )
    )
    d, s, n, k = src_first.fixes()
    src_first.intros()
    src_first.have(ULT(s + k, d), by=[])
    src_first.auto()
    src_first = src_first.qed()
    outside = kd.Lemma(
        ForAll(
            [dst, src, size, count], Implies(ranges, Not(ULT(src + count - dst, count)))
        )
    )
    d1, r1, n1, k1 = outside.fixes()
    outside.intro()
    outside.have(And(ULE(r1, r1 + k1), ULT(r1 + k1, r1 + n1)), by=[inside(r1, n1, k1)])
    outside.cases(ULE(d1 + n1, r1), ULE(r1 + n1, d1))
    outside.auto(by=[dst_first(d1, r1, n1, k1)])
    outside.auto(by=[src_first(d1, r1, n1, k1)])
    outside = outside.qed()
    apart = kd.Lemma(
        ForAll(
            [world, dst, src, size, count],
            Implies(
                ranges,
                heap(copied_world(world, dst, src, count))[src + count]
                == heap(world)[src + count],
            ),
        )
    )
    w1, d1, r1, n1, k1 = apart.fixes()
    apart.auto(by=[copied_world.defn(w1, d1, r1, k1), outside(d1, r1, n1, k1)])
    apart = apart.qed()
    source = kd.Lemma(
        ForAll(
            [world, dst, src, size, count],
            Implies(
                And(valid_copy(world, dst, src, size), ULT(count, size)),
                heap(copied_world(world, dst, src, count))[src + count]
                == heap(world)[src + count],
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
            [world, dst, src, count],
            copied_world(world, dst, src, count)
            == world.update_field(heap, heap(copied_world(world, dst, src, count))),
        ),
        unfold=[copied_world],
    )

    # Lift indexed_byte_access and indexed_byte_bound through valid_copy so the
    # loop body cases do not unfold valid_copy's range arithmetic or disjointness.
    def lift(lemma: kd.Proof) -> kd.Proof:
        goal = kd.Lemma(
            ForAll(
                [world, dst, src, size, count],
                Implies(
                    And(valid_copy(world, dst, src, size), ULT(count, size)),
                    And(
                        lemma(world, dst, size, count).thm.arg(1),
                        lemma(world, src, size, count).thm.arg(1),
                    ),
                ),
            )
        )
        w1, d1, r1, n1, k1 = goal.fixes()
        goal.auto(
            by=[
                valid_copy.defn(w1, d1, r1, n1),
                lemma(w1, d1, n1, k1),
                lemma(w1, r1, n1, k1),
            ]
        )
        return goal.qed()

    byte_access = lift(indexed_byte_access(program))
    byte_valid = lift(indexed_byte_bound(program))
    return zero, step.qed(), source, same, byte_access, byte_valid


def memcpy_invariants(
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

    ``call(state)`` gives the expected copy. Returns memcpy, its invariants, the
    PCs of its declaration and loop body blocks, and its dst, src, size and
    i slots.
    """
    memcpy = program.functions["memcpy"]
    dst_slot, src_slot, size_slot, i_slot, d_slot, s_slot = (
        memcpy.locals[f"memcpy::{n}"]
        for n in ("dest", "src", "size", "1::i", "1::d", "1::s")
    )
    blocks = sorted(memcpy.blocks)
    head = memcpy.loop_heads[0]
    leave, body = memcpy.blocks[head].successors
    (back,) = memcpy.blocks[body].successors
    frame_of, world_of = program.State.frame, program.State.world

    def at_pc(state: StateRef) -> dict[int, BoolRef]:
        """The invariant at each PC of memcpy."""
        frame, world = frame_of(state), world_of(state)
        dst, src, size, start = call(state)
        common = And(
            dst_slot(frame) == dst,
            src_slot(frame) == src,
            size_slot(frame) == size,
            valid_copy(start, dst, src, size),
        )
        before = And(common, world == start)
        # The loop only writes the heap, so the checks can read every other
        # field off the starting world.
        unchanged = [
            field(world) == field(start)
            for field in (program.World.object_size, program.World.next_object)
        ] + [var(world) == var(start) for var in program.globals.values()]
        loop = And(
            common,
            ULE(i_slot(frame), size),
            d_slot(frame) == dst,
            s_slot(frame) == src,
            world == copied_world(start, dst, src, i_slot(frame)),
            *unchanged,
        )
        done = And(common, world == copied_world(start, dst, src, size))
        return {
            memcpy.entry_pc: before,
            blocks[1]: before,
            head: loop,
            body: And(loop, ULT(i_slot(frame), size)),
            back: loop,
            leave: done,
            blocks[-1]: And(done, memcpy.return_value(frame) == dst),
            RETURNED_PC: And(done, memcpy.return_value(frame) == dst),
        }

    return memcpy, at_pc, (blocks[1], body), (dst_slot, src_slot, size_slot, i_slot)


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
    lemmas: tuple[kd.Proof, kd.Proof, kd.Proof, kd.Proof, kd.Proof, kd.Proof],
) -> kd.Proof:
    """Prove one entry point's spec, with memcpy's invariants for each call it makes."""
    copy_zero, copy_step, read_original, copy_same, byte_access, byte_valid = lemmas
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

    invariants: dict[str, Callable[[StateRef], dict[int, BoolRef]]] = {}
    call_stacks: dict[str, Callable[[SeqRef], BoolRef]] = {}
    if name == "memcpy":

        def call(state: StateRef) -> Copy:
            """memcpy called directly: the only copy."""
            return copies[0]

        call_stacks[name] = lambda calls: Length(calls) == 0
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

        def entry_invariants(state: StateRef) -> dict[int, BoolRef]:
            """The invariant at each PC of the entry point.

            The world is the one after the calls completed so far; after the
            last call, the temporary and then the return value hold dst.
            """
            frame, world = frame_of(state), world_of(state)
            out = {}
            for pc in [*blocks, RETURNED_PC]:
                done = sum(c < pc for c in calls) if pc != RETURNED_PC else len(calls)
                now = initial_world if done == 0 else copied(copies[done - 1])
                inv = And(has_args(frame), world == now)
                if done == len(calls):
                    first = pc == min(
                        block_pc for block_pc in blocks if block_pc > calls[-1]
                    )
                    value = tmp(frame) if first else entry.return_value(frame)
                    inv = And(inv, value == dst)
                out[pc] = inv
            return out

        invariants[name] = entry_invariants
        call_stacks[name] = lambda calls_: Length(calls_) == 0
        call_stacks["memcpy"] = lambda calls_: And(
            Length(calls_) == 1, has_args(calls_[0]), Or(*site(calls_))
        )

    memcpy, memcpy_invariant, (decl, body), (dst_slot, src_slot, size_slot, i_slot) = (
        memcpy_invariants(program, valid_copy, copied_world, call)
    )
    invariants["memcpy"] = memcpy_invariant
    if name == "memcpy":
        call_stacks["memcpy"] = lambda calls_: Length(calls_) == 0

    def hints(
        fn: Function, block: Block, before: StateRef, event: ExprRef, after: StateRef
    ) -> list[kd.Proof]:
        """Lemma instances for each block's step."""
        frame = frame_of(before)
        copy_dst, copy_src, copy_size, i = (
            dst_slot(frame),
            src_slot(frame),
            size_slot(frame),
            i_slot(frame),
        )
        copy_start = call(before)[3]
        if fn is memcpy and block.pc in (decl, body):
            # Copying keeps every field but the heap.
            same = [
                copy_same(copy_start, copy_dst, copy_src, i),
                copy_same(copy_start, copy_dst, copy_src, i + 1),
            ]
        else:
            same = []
        if fn is memcpy and block.pc == decl:
            return [copy_zero(copy_start, copy_dst, copy_src)]
        if fn is memcpy and block.pc == body:
            # Byte i of each range is at copy_dst + i and copy_src + i; the copy so far
            # stores byte i next, and has not touched the source.
            return [
                copy_step(copy_start, copy_dst, copy_src, i),
                read_original(copy_start, copy_dst, copy_src, copy_size, i),
                byte_access(copy_start, copy_dst, copy_src, copy_size, i),
                *same,
            ]
        if fn is not memcpy and block.callee and len(copies) == 2:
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
        if fn is not memcpy or block.pc != body:
            return []
        frame = frame_of(before)
        copy_dst, copy_src, copy_size, i = (
            dst_slot(frame),
            src_slot(frame),
            size_slot(frame),
            i_slot(frame),
        )
        copy_start = call(before)[3]
        return [byte_valid(copy_start, copy_dst, copy_src, copy_size, i)]

    invariant: PCInvariant = prove_invariant(
        program,
        program.entry(name, *args, world=initial_world),
        requires,
        invariants=invariants,
        call_stacks=call_stacks,
        hints=hints,
        safety_hints=safety_hints,
    )
    # The final world is the last copy's.
    by = [copied_world.defn(c[3], *c[:3]) for c in copies]
    finish_meets_spec(program, theorem, invariant, name, by=by, timeout=5000)
    return theorem.qed()
