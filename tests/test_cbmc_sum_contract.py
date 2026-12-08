from pathlib import Path
from typing import cast

import pytest
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import reflect
from kdrag.contrib.cbmc.proof import block_dispatch, reachable_invariant
from kdrag.datatype import datatype_replace

cp = pytest.importorskip("cbmcpy")


def test_sum_bytes_contract():
    source = Path(__file__).parent / "fixtures/cbmc_sum.c"
    m = cp.initialize_goto_model([str(source)], {"function": "example"})
    cp.goto_check_c({"pointer-check": True, "bounds-check": True}, m)
    p = reflect(m, entries=("sum_bytes",))
    f = p.functions["sum_bytes"]
    result = f.result
    assert result is not None
    ptr, length = smt.BitVec("ptr", 64), smt.BitVec("length", 32)
    world = smt.Const("initial_world", p.World)
    prefix = smt.Array("prefix", smt.BitVecSort(32), smt.BitVecSort(32))
    idx = smt.BitVec("j", 32)
    s, t = smt.Consts("s t", p.State)
    e = smt.Int("event")

    def valid_buffer():
        # The pointer designates the base of a known live object. CBMC's
        # tracked dead and deallocated pointers refer to other objects.
        obj = smt.Extract(63, 56, ptr)
        return smt.And(
            smt.Extract(55, 0, ptr) == 0,
            smt.UGT(obj, 1),
            smt.BV2Int(obj) < p.World.next_object(world),
            p.World.live(world)[obj],
            smt.ULE(smt.ZeroExt(32, length), p.World.size(world)[obj]),
            *(
                smt.Extract(63, 56, p.globals[name](world)) != obj
                for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            ),
        )

    def recurrence(j):
        byte = p.World.bytes(world)[ptr + smt.ZeroExt(32, j)]
        return smt.Implies(
            smt.ULT(j, length), prefix[j + 1] == prefix[j] + smt.ZeroExt(24, byte)
        )

    def prefix_spec():
        return smt.And(prefix[0] == 0, smt.ForAll([idx], recurrence(idx)))

    def returned_sum(initial, precondition):
        return smt.ForAll(
            [s],
            smt.Implies(
                smt.And(precondition, p.reach(initial, s), p.returned(f.name, s)),
                result(p.State.active(s)) == prefix[length],
            ),
        )

    initial = p.entry(f.name, ptr, length, world=world)
    pre = smt.And(valid_buffer(), prefix_spec())
    contract = kd.Lemma(
        smt.ForAll(
            [ptr, length, world, prefix],
            smt.And(
                smt.Implies(pre, p.no_bad(initial)),
                smt.Implies(pre, p.within_capacity(initial)),
                returned_sum(initial, pre),
            ),
        )
    )
    ptr, length, world, ghost = contract.fixes()
    assert isinstance(ghost, smt.ArrayRef)
    prefix = ghost
    start = p.entry(f.name, ptr, length, world=world)
    spec = prefix_spec()
    pre = smt.And(valid_buffer(), spec)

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

    def invariant(state):
        frame = p.State.active(state)
        pc = f.pc(frame)
        i = i_slot(frame)
        allowed = [f.entry_pc, decl, head.pc, *loop_body, back, leave, ret, 0]
        body_condition = smt.Or(*(pc == b for b in loop_body))
        loop_condition = smt.Or(pc == head.pc, pc == back, body_condition, pc == leave)
        return smt.Implies(
            pre,
            smt.And(
                f.recognizer(frame),
                p.State.world(state) == world,
                smt.Length(p.State.callers(state)) == 0,
                ptr_slot(frame) == ptr,
                n_slot(frame) == length,
                smt.Or(*(pc == b for b in allowed)),
                smt.Implies(
                    loop_condition,
                    smt.And(smt.ULE(i, length), sum_slot(frame) == prefix[i]),
                ),
                smt.Implies(body_condition, smt.ULT(i, length)),
                smt.Implies(pc == leave, i == length),
                smt.Implies(
                    smt.Or(pc == ret, pc == 0), result(frame) == prefix[length]
                ),
            ),
        )

    def preserves(relation, s, e, t):
        return smt.Implies(
            smt.And(invariant(s), relation(s, e, t)),
            smt.And(invariant(t), smt.Implies(pre, e == 0)),
        )

    step = kd.Lemma(smt.ForAll([s, e, t], preserves(p.step, s, e, t)))
    s0, e0, t0 = step.fixes()
    by = []
    # With pre, only the selected function and its listed PCs are possible.
    for b in f.blocks.values():
        guard = f.pc(p.State.active(s0)) == b.pc
        pstep = block_dispatch(p, f, b)(s0, e0, t0)
        reasons = [pstep, b.relation.defn(s0, e0, t0)]
        if b.pc == loop_body[-1]:
            i = i_slot(p.State.active(s0))
            reasons.append(kd.prove(smt.Implies(spec, recurrence(i))))
        by.append(
            kd.prove(
                smt.Implies(
                    smt.And(
                        pre, invariant(s0), f.recognizer(p.State.active(s0)), guard
                    ),
                    preserves(p.step, s0, e0, t0),
                ),
                by=reasons,
                timeout=4000,
            )
        )
    # Terminal PC has no outgoing relation.
    defs = [
        p.step.defn(s0, e0, t0),
        *(b.relation.defn(s0, e0, t0) for b in p.blocks_by_pc.values()),
    ]
    terminal = kd.prove(
        smt.Implies(
            smt.And(f.recognizer(p.State.active(s0)), f.pc(p.State.active(s0)) == 0),
            smt.Not(p.step(s0, e0, t0)),
        ),
        by=defs,
    )
    step.auto(by=[*by, terminal], timeout=5000)
    preservation = step.qed()
    reachable = reachable_invariant(
        p, start, invariant, kd.prove(invariant(start)), preservation
    )

    def exclude(property):
        goal = kd.Lemma(smt.Implies(pre, property(start)))
        goal.intro()
        goal.unfold(property)
        goal.intro()
        witnesses, _ = goal.obtain(-1)
        witnesses = cast(list[smt.ExprRef], witnesses)
        if property.eq(p.no_bad):
            before, event, after = witnesses
        else:
            before, after = witnesses
            event = -1
        goal.auto(by=[reachable(before), preservation(before, event, after)])
        return goal.qed()

    ret_goal = kd.Lemma(returned_sum(start, pre))
    state = ret_goal.fix()
    ret_goal.auto(by=[reachable(state)])
    contract.auto(by=[exclude(p.no_bad), exclude(p.within_capacity), ret_goal.qed()])
    theorem = contract.qed()
    assert smt.is_quantifier(theorem.thm)

    # Specialize the same theorem to a caller-owned object holding {2, 5, 7}.
    start_addr = smt.BitVecVal(2 << 56, 64)
    obj = smt.BitVecVal(2, 8)
    count = smt.BitVecVal(3, 32)
    memory = p.World.bytes(p.empty_world)
    sums = smt.K(smt.BitVecSort(32), smt.BitVecVal(0, 32))
    for i, (byte, subtotal) in enumerate(((2, 2), (5, 7), (7, 14))):
        memory = smt.Store(memory, start_addr + i, byte)
        sums = smt.Store(sums, i + 1, subtotal)
    assert isinstance(p.empty_world, smt.DatatypeRef)
    buffer = datatype_replace(
        p.empty_world,
        bytes=memory,
        size=smt.Store(p.World.size(p.empty_world), obj, 3),
        live=smt.Store(p.World.live(p.empty_world), obj, True),
        next_object=smt.IntVal(3),
    )
    sample = theorem(start_addr, count, buffer, sums)
    concrete_entry = p.entry(f.name, start_addr, count, world=buffer)
    kd.prove(
        smt.And(p.no_bad(concrete_entry), p.within_capacity(concrete_entry)), by=sample
    )
    concrete_return = kd.Lemma(
        smt.ForAll(
            [s],
            smt.Implies(
                smt.And(p.reach(concrete_entry, s), p.returned(f.name, s)),
                result(p.State.active(s)) == 14,
            ),
        )
    )
    final = concrete_return.fix()
    result_clause = kd.prove(sample.thm.arg(2), by=sample)
    concrete_return.auto(by=[result_clause(final)])
    concrete_return.qed()
