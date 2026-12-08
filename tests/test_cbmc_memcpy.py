"""Prove the AutoCorres byte-copy loop once and use it in memcpy_int."""

from pathlib import Path
from typing import cast

import pytest
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import reflect
from kdrag.contrib.cbmc.proof import block_dispatch, reachable_invariant
from kdrag.datatype import datatype_replace

from tests.cbmc_memcpy_statement import (
    copy_definitions,
    memcpy_int_statement,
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

    def access(ptr):
        obj = smt.Extract(63, 56, ptr)
        offset = smt.Extract(55, 0, ptr) + smt.Extract(55, 0, i)
        return smt.And(
            smt.Concat(obj, offset) == ptr + i,
            smt.UGT(obj, 1),
            program.World.live(prefix_world)[obj],
            offset >= 0,
            smt.ULE(
                smt.ZeroExt(9, offset) + 1,
                smt.ZeroExt(1, program.World.size(prefix_world)[obj]),
            ),
        )

    accesses = [
        kd.prove(
            smt.Implies(smt.And(pre, smt.ULT(i, size)), access(ptr)),
            by=[pre_def, copy_at_i],
            timeout=12000,
        )
        for ptr in (dst, src)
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
    program = reflect(goto, entries=("memcpy_int",))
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
    kd.prove(requires(live_world, base + 4, base + 1, 2), unfold=[requires])
    kd.prove(smt.Not(requires(live_world, base + 2, base + 1, 2)), unfold=[requires])
    kd.prove(requires(empty, 0, 0, 0), unfold=[requires])
    contract = prove_copy(program, requires, copied_world)
    prove_calls(program, requires, copied_world, contract, typed=False)
    prove_calls(program, requires, copied_world, contract, typed=True)


def prove_calls(program, requires, copied_world, contract, typed):
    running, resume, enter, advance = contract
    name = "memcpy_int" if typed else "memcpy"
    f = program.functions[name]
    assert f.result is not None
    active, callers, world = (
        program.State.active,
        program.State.callers,
        program.State.world,
    )
    statement = memcpy_int_statement if typed else memcpy_statement
    theorem = kd.Lemma(statement(program, requires, copied_world))
    if typed:
        dst, src, memory = theorem.fixes()
        size = smt.BitVecVal(4, 64)
    else:
        dst, src, size, memory = theorem.fixes()
    pre = theorem.intro()
    params = (dst, src, size, memory)
    initial = program.entry(
        name, *((dst, src) if typed else (dst, src, size)), world=memory
    )
    final_world = copied_world(memory, dst, src, size)
    s, t = smt.Consts("before after", program.State)
    event = smt.Int("event")
    empty_stack = smt.Empty(smt.SeqSort(program.Frame))

    if typed:
        call = next(block for block in f.blocks.values() if block.callee == "memcpy")
        (resume_pc,) = call.successor_pcs
        dst_slot, src_slot, temporary = f.locals.values()
        before_call = [
            b.pc for b in f.blocks.values() if b.pc <= call.pc or b.pc == f.entry_pc
        ]
        after_call = [b.pc for b in f.blocks.values() if b.pc not in before_call]

        def in_wrapper(state):
            frame = active(state)
            pc = f.pc(frame)
            return smt.And(
                f.recognizer(frame),
                callers(state) == empty_stack,
                dst_slot(frame) == dst,
                src_slot(frame) == src,
                smt.Or(
                    smt.And(
                        smt.Or(*(pc == b for b in before_call)),
                        world(state) == memory,
                    ),
                    smt.And(
                        smt.Or(pc == 0, *(pc == b for b in after_call)),
                        world(state) == final_world,
                        smt.If(
                            pc == resume_pc,
                            temporary(frame) == dst,
                            f.result(frame) == dst,
                        ),
                    ),
                ),
            )

        def in_copy(state):
            stack = callers(state)
            saved = stack[0]
            return smt.And(
                smt.Length(stack) == 1,
                f.recognizer(saved),
                f.pc(saved) == -call.pc - 1,
                dst_slot(saved) == dst,
                src_slot(saved) == src,
                running(*params, state),
            )
    else:

        def in_wrapper(state):
            return smt.And(
                program.returned(name, state),
                callers(state) == empty_stack,
                world(state) == final_world,
                f.result(active(state)) == dst,
            )

        def in_copy(state):
            return smt.And(callers(state) == empty_stack, running(*params, state))

    def invariant(state):
        return smt.Implies(pre, smt.Or(in_wrapper(state), in_copy(state)))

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
    s, event, t = preserve.fixes()
    terminal = kd.prove(
        smt.Implies(program.returned(name, s), smt.Not(program.step(s, event, t))),
        by=[
            program.step.defn(s, event, t),
            *(b.relation.defn(s, event, t) for b in program.blocks_by_pc.values()),
        ],
    )
    branches = [
        terminal,
        kd.prove(
            smt.Implies(smt.And(in_copy(s), program.step(s, event, t)), post(event, t)),
            by=[
                advance(*params, s, event, t),
                resume.defn(callers(s), final_world, dst, t),
            ],
        ),
    ]
    if typed:
        for block in f.blocks.values():
            by = [
                block_dispatch(program, f, block)(s, event, t),
                block.relation.defn(s, event, t),
            ]
            if block == call:
                by.append(enter(*params, callers(t)))
            branches.append(
                kd.prove(
                    smt.Implies(
                        smt.And(
                            in_wrapper(s),
                            f.pc(active(s)) == block.pc,
                            program.step(s, event, t),
                        ),
                        post(event, t),
                    ),
                    by=by,
                )
            )
    preserve.auto(by=branches)
    step = preserve.qed()
    base = kd.prove(
        invariant(initial), by=[] if typed else [enter(*params, empty_stack)]
    )
    reach = reachable_invariant(program, initial, invariant, base, step)
    theorem.split()
    for prop in (program.no_bad, program.within_capacity):
        theorem.unfold(prop)
        theorem.intro()
        witnesses, _ = theorem.obtain(-1)
        before, *label, after = cast(list[smt.ExprRef], witnesses)
        theorem.auto(by=[reach(before), step(before, label[0] if label else -1, after)])
    final = theorem.fix()
    by = [reach(final)]
    if typed:
        by.append(copied_world.defn(memory, dst, src, size))
    else:
        by.append(running.defn(*params, final))
    theorem.auto(by=by)
    return theorem.qed()
