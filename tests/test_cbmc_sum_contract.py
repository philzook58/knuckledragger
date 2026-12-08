"""Reuse one symbolic callee proof at two real reflected C call sites."""

from dataclasses import dataclass
from pathlib import Path
from typing import cast

import pytest
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import Program, reflect
from kdrag.contrib.cbmc.proof import block_dispatch, reachable_invariant

from tests.cbmc_sum_statement import (
    prefix_step,
    sum_bytes_precondition,
    sum_two_entry,
    sum_two_normal_return,
    sum_two_statement,
)

cp = pytest.importorskip("cbmcpy")


@dataclass(frozen=True)
class SumContract:
    pre: smt.FuncDeclRef
    running: smt.FuncDeclRef
    resume: smt.FuncDeclRef
    enter: kd.Proof
    advance: kd.Proof


def prove_sum_bytes(p: Program) -> SumContract:
    f = p.functions["sum_bytes"]
    result = f.result
    assert result is not None
    ptr, length = smt.BitVec("ptr", 64), smt.BitVec("length", 32)
    world = smt.Const("world", p.World)
    prefix = smt.Array("prefix", smt.BitVecSort(32), smt.BitVecSort(32))
    s, t = smt.Consts("s t", p.State)
    stack = smt.Const("stack", smt.SeqSort(p.Frame))
    e = smt.Int("event")
    value = smt.BitVec("value", 32)
    active, callers, memory = p.State.active, p.State.callers, p.State.world

    pre = sum_bytes_precondition(p)

    (head_location,) = f.loop_heads
    head = f.blocks[head_location]
    leave, body = head.successor_pcs
    back = next(
        b.pc for b in f.blocks.values() if b.name.startswith("sum_bytes.loop_back_")
    )
    (ret,) = p.blocks_by_pc[leave].successor_pcs
    (decl,) = p.blocks_by_pc[f.entry_pc].successor_pcs
    loop_body = []
    while body != back:
        loop_body.append(body)
        (body,) = p.blocks_by_pc[body].successor_pcs

    ptr_slot, n_slot, sum_slot, i_slot = f.locals.values()

    allowed = [f.entry_pc, decl, head.pc, *loop_body, back, leave, ret]
    frame = active(s)
    pc = f.pc(frame)
    i = i_slot(frame)
    body_condition = smt.Or(*(pc == b for b in loop_body))
    loop_condition = smt.Or(pc == head.pc, pc == back, body_condition, pc == leave)
    running = kd.define(
        f"{p.State}.sum_bytes.running",
        [ptr, length, prefix, s],
        smt.And(
            pre(ptr, length, prefix, memory(s)),
            f.recognizer(frame),
            ptr_slot(frame) == ptr,
            n_slot(frame) == length,
            smt.Or(*(pc == b for b in allowed)),
            smt.Implies(
                loop_condition,
                smt.And(smt.ULE(i, length), sum_slot(frame) == prefix[i]),
            ),
            smt.Implies(body_condition, smt.ULT(i, length)),
            smt.Implies(pc == leave, i == length),
            smt.Implies(pc == ret, result(frame) == prefix[length]),
        ),
    )
    start = p.State.mk(active(p.entry(f.name, ptr, length)), stack, world)
    enter = kd.prove(
        smt.ForAll(
            [ptr, length, prefix, stack, world],
            smt.Implies(
                pre(ptr, length, prefix, world), running(ptr, length, prefix, start)
            ),
        ),
        unfold=[running],
    )
    # Specialize the actual return edge to its externally visible inputs.
    # The proof of advance below checks that the other locals are irrelevant.
    exit_frame = f.constructor(ret, 0, 0, 0, 0, value)
    exit_state = p.State.mk(exit_frame, stack, world)
    exit_block = p.blocks_by_pc[ret]
    exit_body = kd.rewrite.unfold(exit_block.relation(exit_state, 0, t))
    resume = kd.define(
        f"{p.State}.sum_bytes.resume",
        [stack, world, value, t],
        smt.If(
            smt.Length(stack) == 0,
            smt.And(p.returned(f.name, t), result(active(t)) == value),
            smt.simplify(exit_body),
        ),
    )

    def preservation(s, e, t):
        return smt.And(
            e == 0,
            memory(t) == memory(s),
            smt.Or(
                smt.And(callers(t) == callers(s), running(ptr, length, prefix, t)),
                resume(callers(s), memory(s), prefix[length], t),
            ),
        )

    advance = kd.Lemma(
        smt.ForAll(
            [ptr, length, prefix, s, e, t],
            smt.Implies(
                smt.And(running(ptr, length, prefix, s), p.step(s, e, t)),
                preservation(s, e, t),
            ),
        )
    )
    ptr, length, ghost, s, e, t = advance.fixes()
    assert isinstance(ghost, smt.ArrayRef)
    prefix = ghost
    inv = running(ptr, length, prefix, s)
    frame = active(s)
    pc = f.pc(frame)
    by = []
    for b in f.blocks.values():
        guard = smt.And(f.recognizer(frame), pc == b.pc)
        reasons = [
            running.defn(ptr, length, prefix, s),
            block_dispatch(p, f, b)(s, e, t),
            b.relation.defn(s, e, t),
        ]
        if b.pc == ret:
            reasons.append(resume.defn(callers(s), memory(s), prefix[length], t))
        else:
            reasons.append(running.defn(ptr, length, prefix, t))
        if b.pc in (decl, loop_body[-1]) or any(
            site.kind == "ASSERT" for site in b.sites
        ):
            reasons.append(pre.defn(ptr, length, prefix, memory(s)))
        if b.pc == loop_body[-1]:
            at_j = kd.prove(
                smt.Implies(
                    pre(ptr, length, prefix, memory(s)),
                    prefix_step(p, ptr, length, prefix, memory(s), i_slot(frame)),
                ),
                unfold=[pre],
            )
            reasons.append(at_j)
        by.append(
            kd.prove(
                smt.Implies(
                    smt.And(inv, guard, p.step(s, e, t)), preservation(s, e, t)
                ),
                by=reasons,
                timeout=5000,
            )
        )
    advance.auto(by=[running.defn(ptr, length, prefix, s), *by])
    return SumContract(pre, running, resume, enter, advance.qed())


def test_sum_bytes_contract():
    source = Path(__file__).parent / "fixtures/cbmc_sum.c"
    m = cp.initialize_goto_model([str(source)], {"function": "example"})
    cp.goto_check_c({"pointer-check": True, "bounds-check": True}, m)
    p = reflect(m, entries=("sum_two",))
    prove_sum_two(p, prove_sum_bytes(p))


def prove_sum_two(p: Program, contract: SumContract) -> kd.Proof:
    f = p.functions["sum_two"]
    result = f.result
    assert result is not None
    active, callers, world = p.State.active, p.State.callers, p.State.world
    p_slot, n_slot, q_slot, m_slot, first, tmp1, _, tmp2 = f.locals.values()
    s, t = smt.Consts("before after", p.State)
    e = smt.Int("event")
    entry = sum_two_entry(p)
    normal_return = sum_two_normal_return(p)
    theorem = kd.Lemma(sum_two_statement(p, contract.pre, entry, normal_return))
    ptr1, n1, ptr2, n2, initial_world, sum_table1, sum_table2 = theorem.fixes()
    pre = theorem.intro()
    assert isinstance(sum_table1, smt.ArrayRef) and isinstance(sum_table2, smt.ArrayRef)
    args1, args2 = (ptr1, n1, sum_table1), (ptr2, n2, sum_table2)
    sum1, sum2 = sum_table1[n1], sum_table2[n2]
    start = entry(ptr1, n1, ptr2, n2, initial_world)

    pc = f.entry_pc
    pcs = []
    while pc:
        pcs.append(pc)
        successors = p.blocks_by_pc[pc].successor_pcs
        pc = successors[0] if successors else 0
    _, _, call1, after1, call2, after2, jump, end = pcs

    def arguments(frame):
        return smt.And(
            p_slot(frame) == ptr1,
            n_slot(frame) == n1,
            q_slot(frame) == ptr2,
            m_slot(frame) == n2,
        )

    def in_caller(state):
        frame = active(state)
        pc = f.pc(frame)
        return smt.And(
            f.recognizer(frame),
            smt.Length(callers(state)) == 0,
            smt.Or(*(pc == loc for loc in (*pcs, 0))),
            arguments(frame),
            smt.Implies(pc == after1, tmp1(frame) == sum1),
            smt.Implies(smt.Or(pc == call2, pc == after2), first(frame) == sum1),
            smt.Implies(pc == after2, tmp2(frame) == sum2),
            smt.Implies(
                smt.Or(pc == jump, pc == end, pc == 0), result(frame) == sum1 + sum2
            ),
        )

    calls = [(call1, args1), (call2, args2)]

    def in_call(site, args, state):
        saved = callers(state)[0]
        return smt.And(
            contract.running(*args, state),
            smt.Length(callers(state)) == 1,
            f.recognizer(saved),
            f.pc(saved)
            == -site - 1,  # Suspended call-site token in the reflected frame.
            arguments(saved),
            smt.BoolVal(True) if site == call1 else first(saved) == sum1,
        )

    def invariant(state):
        return smt.Implies(
            pre,
            smt.And(
                world(state) == initial_world,
                smt.Or(
                    in_caller(state),
                    *(in_call(site, args, state) for site, args in calls),
                ),
            ),
        )

    def post(e, t):
        return smt.And(smt.Implies(pre, e == 0), invariant(t))

    preserve = kd.Lemma(
        smt.ForAll(
            [s, e, t], smt.Implies(smt.And(invariant(s), p.step(s, e, t)), post(e, t))
        )
    )
    s0, e0, t0 = preserve.fixes()
    by = []
    for b in f.blocks.values():
        reasons = [block_dispatch(p, f, b)(s0, e0, t0), b.relation.defn(s0, e0, t0)]
        for site, args in calls:
            if b.pc == site:
                reasons.append(contract.enter(*args, callers(t0), world(t0)))
        by.append(
            kd.prove(
                smt.Implies(
                    smt.And(
                        invariant(s0),
                        in_caller(s0),
                        f.pc(active(s0)) == b.pc,
                        p.step(s0, e0, t0),
                    ),
                    post(e0, t0),
                ),
                by=reasons,
                timeout=5000,
            )
        )
    for site, args in calls:
        _, length, sums = args
        by.append(
            kd.prove(
                smt.Implies(
                    smt.And(invariant(s0), in_call(site, args, s0), p.step(s0, e0, t0)),
                    post(e0, t0),
                ),
                by=[
                    contract.advance(*args, s0, e0, t0),
                    contract.resume.defn(callers(s0), world(s0), sums[length], t0),
                ],
            )
        )
    by.append(no_terminal_step(p, f, s0, e0, t0))
    preserve.auto(by=by)
    step = preserve.qed()
    reachable = reachable_invariant(
        p, start, invariant, kd.prove(invariant(start), unfold=[entry]), step
    )

    theorem.split()
    for prop in (p.no_bad, p.within_capacity):
        theorem.unfold(prop)
        theorem.intro()
        witnesses, _ = theorem.obtain(-1)
        before, *event, after = cast(list[smt.ExprRef], witnesses)
        label = event[0] if event else smt.IntVal(-1)
        theorem.auto(by=[reachable(before), step(before, label, after)])

    theorem.fixes()
    theorem.unfold(normal_return)
    theorem.intro()
    final, _ = theorem.obtain(-1)
    assert isinstance(final, smt.ExprRef)
    theorem.auto(by=[reachable(final)])
    return theorem.qed()


def no_terminal_step(p, f, s, e, t):
    return kd.prove(
        smt.Implies(p.returned(f.name, s), smt.Not(p.step(s, e, t))),
        by=[
            p.step.defn(s, e, t),
            *(b.relation.defn(s, e, t) for b in p.blocks_by_pc.values()),
        ],
    )
