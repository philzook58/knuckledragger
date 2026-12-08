"""Reuse one symbolic callee proof at two real reflected C call sites."""

from dataclasses import dataclass

import kdrag as kd
from kdrag.contrib.cbmc import RETURNED_PC, Program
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
    Implies,
    Int,
    Length,
    Or,
    SeqSort,
    ULE,
    ULT,
    ZeroExt,
)
from kdrag.contrib.cbmc.proof import (
    block_cases,
    discharge_call_safety,
    pc_assertions,
    reachable_invariant,
    return_summary,
    saved_caller,
    step_at,
)


@dataclass(frozen=True)
class SumContract:
    running: FuncDeclRef
    resume: FuncDeclRef
    enter: kd.Proof
    advance: kd.Proof


def prove_sum_bytes(program: Program, byte_sum: FuncDeclRef) -> SumContract:
    f = program.functions["sum_bytes"]
    result = f.return_value
    assert result is not None
    ptr, length = BitVec("ptr", 64), BitVec("length", 32)
    world = Const("world", program.World)
    s, t = Consts("s t", program.State)
    stack = Const("stack", SeqSort(program.Frame))
    e = Int("event")
    active, callers, world_of = (
        program.State.frame,
        program.State.call_stack,
        program.State.world,
    )

    pre = f.requires
    assert pre is not None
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
                + ZeroExt(24, program.World.heap(world)[ptr + ZeroExt(32, j)]),
            ),
        )
    )
    w_j, ptr_j, i_j = next_sum.fixes()
    next_sum.auto(by=[byte_sum.defn(w_j, ptr_j, i_j + 1)])
    sum_next = next_sum.qed()

    # Name the CFG positions: setup, loop head, body, back edge, exit, return.
    (head_pc,) = f.loop_heads
    head = f.blocks[head_pc]
    leave, body = head.successors
    back = next(
        b.pc for b in f.blocks.values() if b.name.startswith("sum_bytes.loop_back_")
    )
    (ret,) = f.blocks[leave].successors
    (decl,) = f.blocks[f.entry_pc].successors
    loop_body = []
    while body != back:
        loop_body.append(body)
        (body,) = f.blocks[body].successors

    ptr_slot, n_slot, sum_slot, i_slot = (
        f.locals[n]
        for n in (
            "sum_bytes::p",
            "sum_bytes::n",
            "sum_bytes::1::sum",
            "sum_bytes::1::1::i",
        )
    )

    # The loop invariant, written at each PC of sum_bytes.
    frame = active(s)
    i = i_slot(frame)
    partial = And(ULE(i, length), sum_slot(frame) == byte_sum(world_of(s), ptr, i))
    assertions = {
        f.entry_pc: True,
        decl: True,
        head.pc: partial,
        **{b: And(partial, ULT(i, length)) for b in loop_body},
        back: partial,
        leave: And(partial, i == length),
        ret: result(frame) == byte_sum(world_of(s), ptr, length),
    }
    running = kd.define(
        f"{program.State}.sum_bytes.running",
        [ptr, length, s],
        And(
            pre(ptr, length, world_of(s)),
            ptr_slot(frame) == ptr,
            n_slot(frame) == length,
            pc_assertions(program, f, s, assertions),
        ),
    )
    start = program.State.mk(active(program.entry(f.name, ptr, length)), stack, world)
    enter = kd.prove(
        ForAll(
            [ptr, length, stack, world],
            Implies(pre(ptr, length, world), running(ptr, length, start)),
        ),
        unfold=[running],
    )
    resume = return_summary(program, f, f.blocks[ret])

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
    i = i_slot(active(s))
    access = indexed_byte_access(program)(
        world_of(s), ptr, ZeroExt(32, length), ZeroExt(32, i)
    )
    total = byte_sum(world_of(s), ptr, length)

    def hints(b):
        by = [running.defn(ptr, length, s), b.step.defn(s, e, t)]
        if b.pc == ret:
            by.append(resume.defn(callers(s), world_of(s), total, t))
        else:
            by.append(running.defn(ptr, length, t))
        # Blocks that read the buffer or check its bounds.
        if b.pc in (decl, loop_body[-1]) or any(
            i.type == "ASSERT" for i in b.instructions
        ):
            by += [pre.defn(ptr, length, world_of(s)), access]
        if b.pc == decl:
            by.append(sum_zero(world_of(s), ptr))
        if b.pc == loop_body[-1]:
            by.append(sum_next(world_of(s), ptr, i))
        return by

    claim = Implies(
        And(running(ptr, length, s), program.step(s, e, t)), preservation(s, e, t)
    )
    cases = block_cases(program, f, claim, s, e, t, hints)
    advance.auto(by=[running.defn(ptr, length, s), *cases])
    return SumContract(running, resume, enter, advance.qed())


def prove_sum_two(
    program: Program,
    statement: BoolRef,
    byte_sum: FuncDeclRef,
) -> kd.Proof:
    contract = prove_sum_bytes(program, byte_sum)
    f, callee = program.functions["sum_two"], program.functions["sum_bytes"]
    assert f.requires is not None and callee.requires is not None
    result = f.return_value
    assert result is not None
    active, callers, world = (
        program.State.frame,
        program.State.call_stack,
        program.State.world,
    )
    p_slot, n_slot, q_slot, m_slot, first, tmp1, tmp2 = (
        f.locals[f"sum_two::{n}"]
        for n in (
            "p",
            "n",
            "q",
            "m",
            "1::first",
            "$tmp::return_value_sum_bytes",
            "$tmp::return_value_sum_bytes$0",
        )
    )
    s, t = Consts("before after", program.State)
    e = Int("event")
    theorem = kd.Lemma(statement)
    ptr1, n1, ptr2, n2, initial_world = theorem.fixes()
    pre = theorem.intro()
    args1, args2 = (ptr1, n1), (ptr2, n2)
    sum1, sum2 = byte_sum(initial_world, *args1), byte_sum(initial_world, *args2)
    start = program.entry(f.name, ptr1, n1, ptr2, n2, world=initial_world)

    # sum_two is straight-line: list its blocks in execution order.
    pc = f.entry_pc
    pcs = []
    while pc != RETURNED_PC:
        pcs.append(pc)
        successors = f.blocks[pc].successors
        pc = successors[0] if successors else RETURNED_PC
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
        total = result(frame) == sum1 + sum2
        assertions = {pc: True for pc in pcs} | {
            after1: tmp1(frame) == sum1,
            call2: first(frame) == sum1,
            after2: And(first(frame) == sum1, tmp2(frame) == sum2),
            jump: total,
            end: total,
            RETURNED_PC: total,
        }
        return And(
            Length(callers(state)) == 0,
            arguments(frame),
            pc_assertions(program, f, state, assertions),
        )

    calls = [(call1, args1), (call2, args2)]

    def in_call(site, args, state):
        saved, suspended = saved_caller(program, f, f.blocks[site], state)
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

    # Steps of sum_two itself; a call enters sum_bytes's contract.
    def hints(b):
        by = [b.step.defn(s0, e0, t0)]
        for site, args in calls:
            if b.pc == site:
                # sum_two's C precondition gives this call's precondition.
                by += [
                    contract.enter(*args, callers(t0), world(t0)),
                    f.requires.defn(ptr1, n1, ptr2, n2, initial_world),
                    callee.requires.defn(*args, initial_world),
                ]
        return by

    claim = Implies(
        And(invariant(s0), in_caller(s0), program.step(s0, e0, t0)), post(e0, t0)
    )
    by = block_cases(program, f, claim, s0, e0, t0, hints)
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
    preserve.auto(by=by)
    step = preserve.qed()
    reachable = reachable_invariant(
        program, start, invariant, kd.prove(invariant(start)), step
    )

    discharge_call_safety(program, theorem, reachable, step)

    final = theorem.fix()
    theorem.auto(by=[reachable(final)])
    return theorem.qed()
