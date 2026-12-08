"""Prove the AutoCorres byte-copy loop once and use it in both wrappers."""

from pathlib import Path

import pytest
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import reflect
from kdrag.contrib.cbmc.memory import indexed_byte_access, valid_byte_range
from kdrag.contrib.cbmc.proof import (
    block_dispatch,
    discharge_call_safety,
    reachable_invariant,
    suspended_caller,
)
from kdrag.datatype import datatype_replace

from tests.cbmc_memcpy_statement import (
    copy_definitions,
    memcpy_int_statement,
    memcpy_seq_statement,
    memcpy_statement,
)

cp = pytest.importorskip("cbmcpy")


def prove_copy(program, requires, copied_world):
    f = program.functions["memcpy"]
    result = f.result
    assert result is not None
    active, callers, world = (
        program.State.active,
        program.State.callers,
        program.State.world,
    )
    bytes_at = program.World.bytes
    dst_slot, src_slot, size_slot, index, d_slot, s_slot = f.locals.values()
    dst, src, size = smt.BitVecs("dst src size", 64)
    initial_world = smt.Const("initial_world", program.World)
    stack = smt.Const("stack", smt.SeqSort(program.Frame))
    s, t = smt.Consts("before after", program.State)
    event = smt.Int("event")
    frame = active(s)
    pc, i = f.pc(frame), index(frame)
    (head_location,) = f.loop_heads
    head = f.blocks[head_location]
    leave, next_pc = head.successor_pcs
    (decl,) = program.blocks_by_pc[f.entry_pc].successor_pcs
    (ret,) = program.blocks_by_pc[leave].successor_pcs
    body = []
    while next_pc != head.pc:
        body.append(next_pc)
        (next_pc,) = program.blocks_by_pc[next_pc].successor_pcs
    write = body[-2]
    before_loop = smt.Or(pc == f.entry_pc, pc == decl)
    in_loop = smt.Or(pc == head.pc, pc == leave, *(pc == b for b in body))

    running = kd.kernel.define_simple(
        f"{program.State}.copy_running",
        [dst, src, size, initial_world, s],
        smt.And(
            requires(initial_world, dst, src, size),
            f.recognizer(frame),
            dst_slot(frame) == dst,
            src_slot(frame) == src,
            size_slot(frame) == size,
            smt.Or(before_loop, in_loop, pc == ret),
            smt.Implies(before_loop, world(s) == initial_world),
            smt.Implies(
                in_loop,
                smt.And(
                    smt.ULE(i, size),
                    d_slot(frame) == dst,
                    s_slot(frame) == src,
                    world(s) == copied_world(initial_world, dst, src, i),
                ),
            ),
            smt.Implies(smt.Or(*(pc == b for b in body[:-1])), smt.ULT(i, size)),
            smt.Implies(pc == leave, i == size),
            smt.Implies(
                pc == ret,
                smt.And(
                    result(frame) == dst,
                    world(s) == copied_world(initial_world, dst, src, size),
                ),
            ),
        ),
    )
    start = program.State.mk(
        active(program.entry(f.name, dst, src, size)), stack, initial_world
    )
    enter = kd.prove(
        smt.ForAll(
            [dst, src, size, initial_world, stack],
            smt.Implies(
                requires(initial_world, dst, src, size),
                running(dst, src, size, initial_world, start),
            ),
        ),
        unfold=[running],
    )
    byte_count = smt.BitVec("byte_count", 64)
    previous = copied_world(initial_world, dst, src, byte_count)
    following = copied_world(initial_world, dst, src, byte_count + 1)
    copy_zero = kd.prove(
        smt.ForAll(
            [initial_world, dst, src],
            copied_world(initial_world, dst, src, 0) == initial_world,
        ),
        unfold=[copied_world],
    )
    copy_step = kd.prove(
        smt.ForAll(
            [initial_world, dst, src, byte_count],
            smt.Implies(
                byte_count != -1,
                following
                == previous.update_field(
                    bytes_at,
                    smt.Store(
                        bytes_at(previous),
                        dst + byte_count,
                        bytes_at(initial_world)[src + byte_count],
                    ),
                ),
            ),
        ),
        unfold=[copied_world],
        timeout=8000,
    )
    read_original = kd.prove(
        smt.ForAll(
            [initial_world, dst, src, size, byte_count],
            smt.Implies(
                smt.And(
                    requires(initial_world, dst, src, size), smt.ULT(byte_count, size)
                ),
                bytes_at(previous)[src + byte_count]
                == bytes_at(initial_world)[src + byte_count],
            ),
        ),
        unfold=[requires, copied_world],
        timeout=15000,
    )

    value = smt.BitVec("value", 64)
    finished = smt.Const("copied_world", program.World)
    exit_state = program.State.mk(
        f.constructor(ret, 0, 0, 0, 0, 0, 0, value), stack, finished
    )
    exit_block = program.blocks_by_pc[ret]
    resume = kd.kernel.define_simple(
        f"{program.State}.copy_resume",
        [stack, finished, value, t],
        smt.If(
            smt.Length(stack) == 0,
            smt.And(
                program.returned(f.name, t),
                smt.Length(callers(t)) == 0,
                result(active(t)) == value,
                world(t) == finished,
            ),
            smt.simplify(kd.rewrite.unfold(exit_block.relation(exit_state, 0, t))),
        ),
    )

    def progress(s, e, t):
        return smt.And(
            e == 0,
            smt.Or(
                smt.And(
                    callers(t) == callers(s), running(dst, src, size, initial_world, t)
                ),
                resume(callers(s), copied_world(initial_world, dst, src, size), dst, t),
            ),
        )

    proof = kd.Lemma(
        smt.ForAll(
            [dst, src, size, initial_world, s, event, t],
            smt.Implies(
                smt.And(
                    running(dst, src, size, initial_world, s), program.step(s, event, t)
                ),
                progress(s, event, t),
            ),
        )
    )
    dst, src, size, initial_world, s, event, t = proof.fixes()
    frame = active(s)
    pc, i = f.pc(frame), index(frame)
    inv = running(dst, src, size, initial_world, s)
    inv_def = running.defn(dst, src, size, initial_world, s)
    copy_at_i = copied_world.defn(initial_world, dst, src, i)
    pre_def = requires.defn(initial_world, dst, src, size)
    pre = requires(initial_world, dst, src, size)
    prefix_world = copied_world(initial_world, dst, src, i)

    access = indexed_byte_access(program)
    accesses = [
        proof
        for ptr in (dst, src)
        for proof in (
            kd.prove(
                smt.Implies(
                    smt.And(pre, smt.ULT(i, size)),
                    valid_byte_range(program, prefix_world, ptr, size),
                ),
                by=[pre_def, copy_at_i],
            ),
            access(prefix_world, ptr, size, i),
        )
    ]
    branches = []
    for block in f.blocks.values():
        guard = smt.And(f.recognizer(frame), pc == block.pc)
        by = [
            inv_def,
            block_dispatch(program, f, block)(s, event, t),
            block.relation.defn(s, event, t),
        ]
        if block.pc == ret:
            by.append(
                resume.defn(
                    callers(s), copied_world(initial_world, dst, src, size), dst, t
                )
            )
        else:
            by.append(running.defn(dst, src, size, initial_world, t))
        if block.pc == decl:
            by.append(copy_zero(initial_world, dst, src))
        if block.pc in body[:-1] and block.pc != write:
            by.extend([copy_at_i, pre_def])
        if block.pc == write:
            by.extend(
                [
                    *accesses,
                    copy_step(initial_world, dst, src, i),
                    read_original(initial_world, dst, src, size, i),
                ]
            )
        try:
            branches.append(
                kd.prove(
                    smt.Implies(
                        smt.And(inv, guard, program.step(s, event, t)),
                        progress(s, event, t),
                    ),
                    by=by,
                    timeout=10000,
                )
            )
        except kd.kernel.SolverFailure as exc:
            raise RuntimeError(block.name) from exc
    proof.auto(by=[inv_def, *branches])
    return running, resume, enter, proof.qed()


def test_memcpy():
    source = Path(__file__).parent / "fixtures/cbmc_memcpy.c"
    goto = cp.initialize_goto_model([str(source)], {"function": "memcpy_int"})
    cp.goto_check_c({"pointer-check": True, "bounds-check": True}, goto)
    program = reflect(goto, entries=("memcpy_int", "memcpy_seq"))
    requires, copied_world = copy_definitions(program)
    # Check that the premises admit disjoint interior slices of one object.
    empty = program.empty_world
    assert isinstance(empty, smt.DatatypeRef)
    live_world = datatype_replace(
        empty,
        next_object=smt.IntVal(3),
        live=smt.Store(program.World.live(empty), 2, True),
        size=smt.Store(program.World.size(empty), 2, 6),
    )
    base = 2 << 56
    kd.prove(
        smt.And(
            requires(live_world, base + 4, base + 1, 2),
            requires(live_world, base + 2, base + 4, 2),
        ),
        unfold=[requires],
    )
    kd.prove(smt.Not(requires(live_world, base + 2, base + 1, 2)), unfold=[requires])
    kd.prove(requires(empty, 0, 0, 0), unfold=[requires])
    contract = prove_copy(program, requires, copied_world)
    for name, statement in (
        ("memcpy", memcpy_statement),
        ("memcpy_int", memcpy_int_statement),
        ("memcpy_seq", memcpy_seq_statement),
    ):
        prove_calls(program, requires, copied_world, contract, name, statement)


def prove_calls(program, requires, copied_world, contract, name, statement):
    running, resume, enter, advance = contract
    f = program.functions[name]
    result = f.result
    assert result is not None
    active, callers, world = (
        program.State.active,
        program.State.callers,
        program.State.world,
    )
    theorem = kd.Lemma(statement(program, requires, copied_world))
    *arguments, memory = theorem.fixes()
    dst = arguments[0]
    pre = theorem.intro()
    initial = program.entry(name, *arguments, world=memory)
    s, t = smt.Consts("before after", program.State)
    event = smt.Int("event")
    empty_stack = smt.Empty(smt.SeqSort(program.Frame))

    match name:
        case "memcpy_seq":
            _, scratch, src, size = arguments
            middle = copied_world(memory, scratch, src, size)
            copies = [(scratch, src, size, memory), (dst, scratch, size, middle)]
        case "memcpy_int":
            _, src = arguments
            size = smt.BitVecVal(4, 64)
            copies = [(dst, src, size, memory)]
        case _:
            _, src, size = arguments
            copies = [(dst, src, size, memory)]

    def effect(copy):
        dest, source, count, before = copy
        return copied_world(before, dest, source, count)

    final_world = effect(copies[-1])
    direct = name == "memcpy"
    calls = {}
    if direct:

        def in_caller(state):
            return smt.And(
                program.returned(name, state),
                callers(state) == empty_stack,
                world(state) == final_world,
                result(active(state)) == dst,
            )

        def in_copy(call, copy, state):
            return smt.And(callers(state) == empty_stack, running(*copy, state))

        calls[None] = copies[0]
    else:
        # The wrappers are straight-line. Walk their CFG to collect the world
        # expected at each block and to associate each call with its contract.
        at_pc = {}
        pending = iter(copies)
        pc, expected_world = f.entry_pc, memory
        while pc:
            at_pc[pc] = expected_world
            block = program.blocks_by_pc[pc]
            if block.callee:
                call = block
                calls[call] = copy = next(pending)
                expected_world = effect(copy)
            (pc,) = block.successor_pcs or (0,)
        assert len(calls) == len(copies)
        (last_resume,) = call.successor_pcs
        past_return = list(at_pc)[list(at_pc).index(last_resume) + 1 :]
        *parameter_slots, temporary = f.locals.values()

        def parameters(frame):
            return smt.And(
                *(
                    slot(frame) == arg
                    for slot, arg in zip(parameter_slots, arguments, strict=True)
                )
            )

        def in_caller(state):
            frame = active(state)
            pc = f.pc(frame)
            return smt.And(
                f.recognizer(frame),
                callers(state) == empty_stack,
                parameters(frame),
                smt.Or(pc == 0, *(pc == loc for loc in at_pc)),
                *(
                    smt.Implies(pc == loc, world(state) == fact)
                    for loc, fact in at_pc.items()
                ),
                smt.Implies(pc == 0, world(state) == final_world),
                smt.Implies(pc == last_resume, temporary(frame) == dst),
                smt.Implies(
                    smt.Or(pc == 0, *(pc == loc for loc in past_return)),
                    result(frame) == dst,
                ),
            )

        def in_copy(call, copy, state):
            saved, suspended = suspended_caller(program, f, call, state)
            return smt.And(
                smt.Length(callers(state)) == 1,
                suspended,
                parameters(saved),
                running(*copy, state),
            )

    def invariant(state):
        return smt.Implies(
            pre,
            smt.Or(
                in_caller(state),
                *(in_copy(site, copy, state) for site, copy in calls.items()),
            ),
        )

    def post(event, state):
        return smt.And(smt.Implies(pre, event == 0), invariant(state))

    preserve = kd.Lemma(
        smt.ForAll(
            [s, event, t],
            smt.Implies(
                smt.And(invariant(s), program.step(s, event, t)), post(event, t)
            ),
        )
    )
    s0, event, t = preserve.fixes()
    terminal = kd.prove(
        smt.Implies(program.returned(name, s0), smt.Not(program.step(s0, event, t))),
        by=[
            program.step.defn(s0, event, t),
            *(b.relation.defn(s0, event, t) for b in program.blocks_by_pc.values()),
        ],
    )
    branches = [terminal]
    for site, copy in calls.items():
        branches.append(
            kd.prove(
                smt.Implies(
                    smt.And(in_copy(site, copy, s0), program.step(s0, event, t)),
                    post(event, t),
                ),
                by=[
                    advance(*copy, s0, event, t),
                    resume.defn(callers(s0), effect(copy), copy[0], t),
                ],
            )
        )
    if not direct:
        for block in f.blocks.values():
            by = [
                block_dispatch(program, f, block)(s0, event, t),
                block.relation.defn(s0, event, t),
            ]
            if block in calls:
                copy = calls[block]
                by.append(enter(*copy, callers(t)))
                if name == "memcpy_seq" and copy is copies[1]:
                    # Copying bytes preserves both ranges' object metadata.
                    by.append(
                        kd.prove(
                            smt.Implies(pre, requires(middle, dst, scratch, size)),
                            unfold=[requires, copied_world],
                        )
                    )
            branches.append(
                kd.prove(
                    smt.Implies(
                        smt.And(
                            in_caller(s0),
                            f.pc(active(s0)) == block.pc,
                            program.step(s0, event, t),
                        ),
                        post(event, t),
                    ),
                    by=by,
                )
            )
    preserve.auto(by=branches)
    step = preserve.qed()
    base = kd.prove(
        invariant(initial), by=[enter(*copies[0], empty_stack)] if direct else []
    )
    reach = reachable_invariant(program, initial, invariant, base, step)
    discharge_call_safety(program, theorem, reach, step)
    final = theorem.fix()
    by = [reach(final)]
    if direct:
        by.append(running.defn(*copies[0], final))
    elif name == "memcpy_int":
        by.append(copied_world.defn(memory, dst, src, size))
    else:
        i = smt.BitVec("offset", 64)
        image = program.World.bytes
        by.append(
            kd.prove(
                smt.ForAll(
                    [i],
                    smt.Implies(
                        smt.ULT(i, size),
                        image(final_world)[dst + i] == image(memory)[src + i],
                    ),
                ),
                by=[
                    copied_world.defn(memory, scratch, src, size),
                    copied_world.defn(middle, dst, scratch, size),
                ],
            )
        )
    theorem.auto(by=by)
    return theorem.qed()
