"""Reuse one symbolic callee proof at two real reflected C call sites."""

from dataclasses import dataclass

import kdrag as kd
from kdrag.contrib.cbmc import Program
from kdrag.contrib.cbmc.memory import indexed_byte_access
from kdrag.smt import (
    And,
    BitVec,
    BoolRef,
    BoolVal,
    Const,
    Consts,
    ForAll,
    FuncDeclRef,
    If,
    Implies,
    Int,
    Length,
    Not,
    Or,
    SeqSort,
    ULE,
    ULT,
    ZeroExt,
    simplify,
)
from kdrag.contrib.cbmc.proof import (
    block_dispatch,
    discharge_call_safety,
    reachable_invariant,
    suspended_caller,
)


@dataclass(frozen=True)
class SumContract:
    running: FuncDeclRef
    resume: FuncDeclRef
    enter: kd.Proof
    advance: kd.Proof


def prove_sum_bytes(
    program: Program, byte_sum: FuncDeclRef, valid_bytes: FuncDeclRef
) -> SumContract:
    f = program.functions["sum_bytes"]
    result = f.result
    assert result is not None
    ptr, length = BitVec("ptr", 64), BitVec("length", 32)
    world = Const("world", program.World)
    s, t = Consts("s t", program.State)
    stack = Const("stack", SeqSort(program.Frame))
    e = Int("event")
    value = BitVec("value", 32)
    active, callers, world_of = (
        program.State.active,
        program.State.callers,
        program.State.world,
    )

    pre = valid_bytes
    j = BitVec("j", 32)
    sum_zero = kd.prove(
        ForAll([world, ptr], byte_sum(world, ptr, 0) == 0), unfold=[byte_sum]
    )
    next_sum = kd.Lemma(
        ForAll(
            [world, ptr, j],
            Implies(
                j != -1,
                byte_sum(world, ptr, j + 1)
                == byte_sum(world, ptr, j)
                + ZeroExt(24, program.World.bytes(world)[ptr + ZeroExt(32, j)]),
            ),
        )
    )
    w_j, ptr_j, i_j = next_sum.fixes()
    next_sum.auto(by=[byte_sum.defn(w_j, ptr_j, i_j + 1)])
    sum_next = next_sum.qed()

    (head_location,) = f.loop_heads
    head = f.blocks[head_location]
    leave, body = head.successor_pcs
    back = next(
        b.pc for b in f.blocks.values() if b.name.startswith("sum_bytes.loop_back_")
    )
    (ret,) = program.blocks_by_pc[leave].successor_pcs
    (decl,) = program.blocks_by_pc[f.entry_pc].successor_pcs
    loop_body = []
    while body != back:
        loop_body.append(body)
        (body,) = program.blocks_by_pc[body].successor_pcs

    ptr_slot, n_slot, sum_slot, i_slot = f.locals.values()

    allowed = [f.entry_pc, decl, head.pc, *loop_body, back, leave, ret]
    frame = active(s)
    pc = f.pc(frame)
    i = i_slot(frame)
    body_condition = Or(*(pc == b for b in loop_body))
    loop_condition = Or(pc == head.pc, pc == back, body_condition, pc == leave)
    running = kd.define(
        f"{program.State}.sum_bytes.running",
        [ptr, length, s],
        And(
            pre(world_of(s), ptr, length),
            f.recognizer(frame),
            ptr_slot(frame) == ptr,
            n_slot(frame) == length,
            Or(*(pc == b for b in allowed)),
            Implies(
                loop_condition,
                And(ULE(i, length), sum_slot(frame) == byte_sum(world_of(s), ptr, i)),
            ),
            Implies(body_condition, ULT(i, length)),
            Implies(pc == leave, i == length),
            Implies(pc == ret, result(frame) == byte_sum(world_of(s), ptr, length)),
        ),
    )
    start = program.State.mk(active(program.entry(f.name, ptr, length)), stack, world)
    enter = kd.prove(
        ForAll(
            [ptr, length, stack, world],
            Implies(pre(world, ptr, length), running(ptr, length, start)),
        ),
        unfold=[running],
    )
    # Specialize the actual return edge to its externally visible inputs.
    # The proof of advance below checks that the other locals are irrelevant.
    exit_frame = f.constructor(ret, 0, 0, 0, 0, value)
    exit_state = program.State.mk(exit_frame, stack, world)
    exit_block = program.blocks_by_pc[ret]
    exit_body = kd.rewrite.unfold(exit_block.relation(exit_state, 0, t))
    resume = kd.define(
        f"{program.State}.sum_bytes.resume",
        [stack, world, value, t],
        If(
            Length(stack) == 0,
            And(program.returned(f.name, t), result(active(t)) == value),
            simplify(exit_body),
        ),
    )

    def preservation(s, e, t):
        return And(
            e == 0,
            world_of(t) == world_of(s),
            Or(
                And(callers(t) == callers(s), running(ptr, length, t)),
                resume(callers(s), world_of(s), byte_sum(world_of(s), ptr, length), t),
            ),
        )

    advance = kd.Lemma(
        ForAll(
            [ptr, length, s, e, t],
            Implies(
                And(running(ptr, length, s), program.step(s, e, t)),
                preservation(s, e, t),
            ),
        )
    )
    ptr, length, s, e, t = advance.fixes()
    inv = running(ptr, length, s)
    frame = active(s)
    pc = f.pc(frame)
    access = indexed_byte_access(program)(
        world_of(s), ptr, ZeroExt(32, length), ZeroExt(32, i_slot(frame))
    )
    by = []
    for b in f.blocks.values():
        guard = And(f.recognizer(frame), pc == b.pc)
        reasons = [
            running.defn(ptr, length, s),
            block_dispatch(program, f, b)(s, e, t),
            b.relation.defn(s, e, t),
        ]
        if b.pc == ret:
            reasons.append(
                resume.defn(
                    callers(s), world_of(s), byte_sum(world_of(s), ptr, length), t
                )
            )
        else:
            reasons.append(running.defn(ptr, length, t))
        if b.pc in (decl, loop_body[-1]) or any(
            site.kind == "ASSERT" for site in b.sites
        ):
            reasons.extend([pre.defn(world_of(s), ptr, length), access])
        if b.pc == decl:
            reasons.append(sum_zero(world_of(s), ptr))
        if b.pc == loop_body[-1]:
            reasons.append(sum_next(world_of(s), ptr, i_slot(frame)))
        by.append(
            kd.prove(
                Implies(And(inv, guard, program.step(s, e, t)), preservation(s, e, t)),
                by=reasons,
                timeout=5000,
            )
        )
    advance.auto(by=[running.defn(ptr, length, s), *by])
    return SumContract(running, resume, enter, advance.qed())


def prove_sum_two(
    program: Program,
    statement: BoolRef,
    byte_sum: FuncDeclRef,
    valid_bytes: FuncDeclRef,
) -> kd.Proof:
    contract = prove_sum_bytes(program, byte_sum, valid_bytes)
    f = program.functions["sum_two"]
    result = f.result
    assert result is not None
    active, callers, world = (
        program.State.active,
        program.State.callers,
        program.State.world,
    )
    p_slot, n_slot, q_slot, m_slot, first, tmp1, _, tmp2 = f.locals.values()
    s, t = Consts("before after", program.State)
    e = Int("event")
    theorem = kd.Lemma(statement)
    ptr1, n1, ptr2, n2, initial_world = theorem.fixes()
    pre = theorem.intro()
    args1, args2 = (ptr1, n1), (ptr2, n2)
    sum1, sum2 = byte_sum(initial_world, *args1), byte_sum(initial_world, *args2)
    start = program.entry(f.name, ptr1, n1, ptr2, n2, world=initial_world)

    pc = f.entry_pc
    pcs = []
    while pc:
        pcs.append(pc)
        successors = program.blocks_by_pc[pc].successor_pcs
        pc = successors[0] if successors else 0
    _, _, call1, after1, call2, after2, jump, end = pcs

    def arguments(frame):
        return And(
            p_slot(frame) == ptr1,
            n_slot(frame) == n1,
            q_slot(frame) == ptr2,
            m_slot(frame) == n2,
        )

    def in_caller(state):
        frame = active(state)
        pc = f.pc(frame)
        return And(
            f.recognizer(frame),
            Length(callers(state)) == 0,
            Or(*(pc == loc for loc in (*pcs, 0))),
            arguments(frame),
            Implies(pc == after1, tmp1(frame) == sum1),
            Implies(Or(pc == call2, pc == after2), first(frame) == sum1),
            Implies(pc == after2, tmp2(frame) == sum2),
            Implies(Or(pc == jump, pc == end, pc == 0), result(frame) == sum1 + sum2),
        )

    calls = [(call1, args1), (call2, args2)]

    def in_call(site, args, state):
        saved, suspended = suspended_caller(
            program, f, program.blocks_by_pc[site], state
        )
        return And(
            contract.running(*args, state),
            Length(callers(state)) == 1,
            suspended,
            arguments(saved),
            BoolVal(True) if site == call1 else first(saved) == sum1,
        )

    def invariant(state):
        return Implies(
            pre,
            And(
                world(state) == initial_world,
                Or(
                    in_caller(state),
                    *(in_call(site, args, state) for site, args in calls),
                ),
            ),
        )

    def post(e, t):
        return And(Implies(pre, e == 0), invariant(t))

    preserve = kd.Lemma(
        ForAll(
            [s, e, t],
            Implies(And(invariant(s), program.step(s, e, t)), post(e, t)),
        )
    )
    s0, e0, t0 = preserve.fixes()
    by = []
    for b in f.blocks.values():
        reasons = [
            block_dispatch(program, f, b)(s0, e0, t0),
            b.relation.defn(s0, e0, t0),
        ]
        for site, args in calls:
            if b.pc == site:
                reasons.append(contract.enter(*args, callers(t0), world(t0)))
        by.append(
            kd.prove(
                Implies(
                    And(
                        invariant(s0),
                        in_caller(s0),
                        f.pc(active(s0)) == b.pc,
                        program.step(s0, e0, t0),
                    ),
                    post(e0, t0),
                ),
                by=reasons,
                timeout=5000,
            )
        )
    for site, args in calls:
        by.append(
            kd.prove(
                Implies(
                    And(
                        invariant(s0), in_call(site, args, s0), program.step(s0, e0, t0)
                    ),
                    post(e0, t0),
                ),
                by=[
                    contract.advance(*args, s0, e0, t0),
                    contract.resume.defn(
                        callers(s0), world(s0), byte_sum(world(s0), *args), t0
                    ),
                ],
            )
        )
    by.append(no_terminal_step(program, f, s0, e0, t0))
    preserve.auto(by=by)
    step = preserve.qed()
    reachable = reachable_invariant(
        program, start, invariant, kd.prove(invariant(start)), step
    )

    discharge_call_safety(program, theorem, reachable, step)

    final = theorem.fix()
    theorem.auto(by=[reachable(final)])
    return theorem.qed()


def no_terminal_step(program, f, s, e, t):
    return kd.prove(
        Implies(program.returned(f.name, s), Not(program.step(s, e, t))),
        by=[
            program.step.defn(s, e, t),
            *(b.relation.defn(s, e, t) for b in program.blocks_by_pc.values()),
        ],
    )
