"""Prove the AutoCorres byte-copy loop once and use it in both wrappers."""

import kdrag as kd
from kdrag.smt import (
    And,
    BitVec,
    BitVecVal,
    BitVecs,
    BoolRef,
    Const,
    Consts,
    DatatypeRef,
    Empty,
    Ext,
    ForAll,
    FuncDeclRef,
    If,
    Implies,
    Int,
    IntVal,
    Length,
    Not,
    Or,
    SeqSort,
    Store,
    ULE,
    ULT,
    simplify,
)
from kdrag.contrib.cbmc import Program
from kdrag.contrib.cbmc.memory import indexed_byte_access, valid_byte_range
from kdrag.contrib.cbmc.proof import (
    block_dispatch,
    discharge_call_safety,
    reachable_invariant,
    suspended_caller,
)
from kdrag.datatype import datatype_replace


def prove_copy(program: Program, valid_copy: FuncDeclRef, copied_world: FuncDeclRef):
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
    dst, src, size = BitVecs("dst src size", 64)
    initial_world = Const("initial_world", program.World)
    stack = Const("stack", SeqSort(program.Frame))
    s, t = Consts("before after", program.State)
    event = Int("event")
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
    before_loop = Or(pc == f.entry_pc, pc == decl)
    in_loop = Or(pc == head.pc, pc == leave, *(pc == b for b in body))

    running = kd.kernel.define_simple(
        f"{program.State}.copy_running",
        [dst, src, size, initial_world, s],
        And(
            valid_copy(initial_world, dst, src, size),
            f.recognizer(frame),
            dst_slot(frame) == dst,
            src_slot(frame) == src,
            size_slot(frame) == size,
            Or(before_loop, in_loop, pc == ret),
            Implies(before_loop, world(s) == initial_world),
            Implies(
                in_loop,
                And(
                    ULE(i, size),
                    d_slot(frame) == dst,
                    s_slot(frame) == src,
                    world(s) == copied_world(initial_world, dst, src, i),
                ),
            ),
            Implies(Or(*(pc == b for b in body[:-1])), ULT(i, size)),
            Implies(pc == leave, i == size),
            Implies(
                pc == ret,
                And(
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
        ForAll(
            [dst, src, size, initial_world, stack],
            Implies(
                valid_copy(initial_world, dst, src, size),
                running(dst, src, size, initial_world, start),
            ),
        ),
        unfold=[running],
    )
    byte_count = BitVec("byte_count", 64)
    previous = copied_world(initial_world, dst, src, byte_count)
    following = copied_world(initial_world, dst, src, byte_count + 1)
    copy_zero = kd.prove(
        ForAll(
            [initial_world, dst, src],
            copied_world(initial_world, dst, src, 0) == initial_world,
        ),
        unfold=[copied_world],
    )
    offset = BitVec("offset", 64)
    range_step = kd.prove(
        ForAll(
            [byte_count, offset],
            Implies(
                byte_count != -1,
                ULT(offset, byte_count + 1)
                == Or(offset == byte_count, ULT(offset, byte_count)),
            ),
        ),
    )

    def store_next(before, dst, src, count):
        previous_image = bytes_at(copied_world(before, dst, src, count))
        return Store(previous_image, dst + count, bytes_at(before)[src + count])

    copy_at = kd.Lemma(
        ForAll(
            [initial_world, dst, src, byte_count, offset],
            Implies(
                byte_count != -1,
                bytes_at(following)[dst + offset]
                == store_next(initial_world, dst, src, byte_count)[dst + offset],
            ),
        )
    )
    w, d, r, count, j = copy_at.fixes()
    copy_at.auto(
        by=[
            copied_world.defn(w, d, r, count),
            copied_world.defn(w, d, r, count + 1),
            range_step(count, j),
        ],
        timeout=5000,
    )
    copy_step_goal = kd.Lemma(
        ForAll(
            [initial_world, dst, src, byte_count],
            Implies(
                byte_count != -1,
                following
                == previous.update_field(
                    bytes_at, store_next(initial_world, dst, src, byte_count)
                ),
            ),
        )
    )
    w, d, r, count = copy_step_goal.fixes()
    witness = Ext(
        bytes_at(copied_world(w, d, r, count + 1)), store_next(w, d, r, count)
    )
    copy_step_goal.auto(
        by=[
            copied_world.defn(w, d, r, count),
            copied_world.defn(w, d, r, count + 1),
            copy_at.qed()(w, d, r, count, witness - d),
        ],
        timeout=5000,
    )
    copy_step = copy_step_goal.qed()
    read_original = kd.prove(
        ForAll(
            [initial_world, dst, src, size, byte_count],
            Implies(
                And(valid_copy(initial_world, dst, src, size), ULT(byte_count, size)),
                bytes_at(previous)[src + byte_count]
                == bytes_at(initial_world)[src + byte_count],
            ),
        ),
        unfold=[valid_copy, copied_world],
        timeout=15000,
    )

    value = BitVec("value", 64)
    finished = Const("copied_world", program.World)
    exit_state = program.State.mk(
        f.constructor(ret, 0, 0, 0, 0, 0, 0, value), stack, finished
    )
    exit_block = program.blocks_by_pc[ret]
    resume = kd.kernel.define_simple(
        f"{program.State}.copy_resume",
        [stack, finished, value, t],
        If(
            Length(stack) == 0,
            And(
                program.returned(f.name, t),
                Length(callers(t)) == 0,
                result(active(t)) == value,
                world(t) == finished,
            ),
            simplify(kd.rewrite.unfold(exit_block.relation(exit_state, 0, t))),
        ),
    )

    def progress(s, e, t):
        return And(
            e == 0,
            Or(
                And(
                    callers(t) == callers(s), running(dst, src, size, initial_world, t)
                ),
                resume(callers(s), copied_world(initial_world, dst, src, size), dst, t),
            ),
        )

    proof = kd.Lemma(
        ForAll(
            [dst, src, size, initial_world, s, event, t],
            Implies(
                And(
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
    pre_def = valid_copy.defn(initial_world, dst, src, size)
    pre = valid_copy(initial_world, dst, src, size)
    prefix_world = copied_world(initial_world, dst, src, i)

    access = indexed_byte_access(program)
    accesses = [
        proof
        for ptr in (dst, src)
        for proof in (
            kd.prove(
                Implies(
                    And(pre, ULT(i, size)),
                    valid_byte_range(program, prefix_world, ptr, size),
                ),
                by=[pre_def, copy_at_i],
            ),
            access(prefix_world, ptr, size, i),
        )
    ]
    branches = []
    for block in f.blocks.values():
        guard = And(f.recognizer(frame), pc == block.pc)
        equation = block.relation.defn(s, event, t)
        by = [
            inv_def,
            block_dispatch(program, f, block)(s, event, t),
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
            by.extend([copy_at_i, pre_def, *accesses])
        if block.pc == write:
            # Resolve the raw load and store guards before proving the prefix update.
            write_effect = kd.prove(
                Implies(
                    And(inv, block.relation(s, event, t)),
                    And(
                        event == 0,
                        callers(t) == callers(s),
                        active(t)
                        == frame.update_field(f.pc, IntVal(body[-1])).update_field(
                            index, i + 1
                        ),
                        world(t)
                        == prefix_world.update_field(
                            bytes_at,
                            Store(
                                bytes_at(prefix_world),
                                dst + i,
                                bytes_at(prefix_world)[src + i],
                            ),
                        ),
                    ),
                ),
                by=[inv_def, equation, *accesses],
                timeout=5000,
            )
            by.extend(
                [
                    write_effect,
                    copy_step(initial_world, dst, src, i),
                    read_original(initial_world, dst, src, size, i),
                ]
            )
        else:
            by.append(equation)
        try:
            branches.append(
                kd.prove(
                    Implies(
                        And(inv, guard, program.step(s, event, t)),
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


def prove_memcpy(
    program: Program,
    specs: dict[str, BoolRef],
    valid_copy: FuncDeclRef,
    copied_world: FuncDeclRef,
) -> dict[str, kd.Proof]:
    # Check that the premises admit disjoint interior slices of one object.
    empty = program.empty_world
    assert isinstance(empty, DatatypeRef)
    live_world = datatype_replace(
        empty,
        next_object=IntVal(3),
        live=Store(program.World.live(empty), 2, True),
        size=Store(program.World.size(empty), 2, 6),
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
    contract = prove_copy(program, valid_copy, copied_world)
    return {
        name: prove_calls(program, name, statement, valid_copy, copied_world, contract)
        for name, statement in specs.items()
    }


def prove_calls(program, name, statement, valid_copy, copied_world, contract):
    running, resume, enter, advance = contract
    f = program.functions[name]
    result = f.result
    assert result is not None
    active, callers, world = (
        program.State.active,
        program.State.callers,
        program.State.world,
    )
    theorem = kd.Lemma(statement)
    *arguments, initial_world = theorem.fixes()
    dst = arguments[0]
    pre = theorem.intro()
    initial = program.entry(name, *arguments, world=initial_world)
    s, t = Consts("before after", program.State)
    event = Int("event")
    empty_stack = Empty(SeqSort(program.Frame))

    match name:
        case "memcpy_seq":
            _, scratch, src, size = arguments
            middle = copied_world(initial_world, scratch, src, size)
            copies = [(scratch, src, size, initial_world), (dst, scratch, size, middle)]
        case "memcpy_int":
            _, src = arguments
            size = BitVecVal(4, 64)
            copies = [(dst, src, size, initial_world)]
        case _:
            _, src, size = arguments
            copies = [(dst, src, size, initial_world)]

    def effect(copy):
        dest, source, count, before = copy
        return copied_world(before, dest, source, count)

    final_world = effect(copies[-1])
    direct = name == "memcpy"
    calls = {}
    if direct:

        def in_caller(state):
            return And(
                program.returned(name, state),
                callers(state) == empty_stack,
                world(state) == final_world,
                result(active(state)) == dst,
            )

        def in_copy(call, copy, state):
            return And(callers(state) == empty_stack, running(*copy, state))

        calls[None] = copies[0]
    else:
        # The wrappers are straight-line. Walk their CFG to collect the world
        # expected at each block and to associate each call with its contract.
        at_pc = {}
        pending = iter(copies)
        pc, expected_world = f.entry_pc, initial_world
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
            return And(
                *(
                    slot(frame) == arg
                    for slot, arg in zip(parameter_slots, arguments, strict=True)
                )
            )

        def in_caller(state):
            frame = active(state)
            pc = f.pc(frame)
            return And(
                f.recognizer(frame),
                callers(state) == empty_stack,
                parameters(frame),
                Or(pc == 0, *(pc == loc for loc in at_pc)),
                *(
                    Implies(pc == loc, world(state) == fact)
                    for loc, fact in at_pc.items()
                ),
                Implies(pc == 0, world(state) == final_world),
                Implies(pc == last_resume, temporary(frame) == dst),
                Implies(
                    Or(pc == 0, *(pc == loc for loc in past_return)),
                    result(frame) == dst,
                ),
            )

        def in_copy(call, copy, state):
            saved, suspended = suspended_caller(program, f, call, state)
            return And(
                Length(callers(state)) == 1,
                suspended,
                parameters(saved),
                running(*copy, state),
            )

    def invariant(state):
        return Implies(
            pre,
            Or(
                in_caller(state),
                *(in_copy(site, copy, state) for site, copy in calls.items()),
            ),
        )

    def post(event, state):
        return And(Implies(pre, event == 0), invariant(state))

    preserve = kd.Lemma(
        ForAll(
            [s, event, t],
            Implies(And(invariant(s), program.step(s, event, t)), post(event, t)),
        )
    )
    s0, event, t = preserve.fixes()
    terminal = kd.prove(
        Implies(program.returned(name, s0), Not(program.step(s0, event, t))),
        by=[
            program.step.defn(s0, event, t),
            *(b.relation.defn(s0, event, t) for b in program.blocks_by_pc.values()),
        ],
    )
    branches = [terminal]
    for site, copy in calls.items():
        branches.append(
            kd.prove(
                Implies(
                    And(in_copy(site, copy, s0), program.step(s0, event, t)),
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
                            Implies(pre, valid_copy(middle, dst, scratch, size)),
                            unfold=[valid_copy, copied_world],
                        )
                    )
            branches.append(
                kd.prove(
                    Implies(
                        And(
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
        by.append(copied_world.defn(initial_world, dst, src, size))
    else:
        i = BitVec("offset", 64)
        image = program.World.bytes
        by.append(
            kd.prove(
                ForAll(
                    [i],
                    Implies(
                        ULT(i, size),
                        image(final_world)[dst + i] == image(initial_world)[src + i],
                    ),
                ),
                by=[
                    copied_world.defn(initial_world, scratch, src, size),
                    copied_world.defn(middle, dst, scratch, size),
                ],
            )
        )
    theorem.auto(by=by, timeout=5000)
    return theorem.qed()
