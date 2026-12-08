"""Reuse one symbolic callee proof at two real reflected C call sites."""

from dataclasses import dataclass
from pathlib import Path
from typing import cast

import pytest
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import Program, reflect
from kdrag.contrib.cbmc.proof import block_dispatch, reachable_invariant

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
    idx = smt.BitVec("j", 32)
    s, t = smt.Consts("s t", p.State)
    stack = smt.Const("stack", smt.SeqSort(p.Frame))
    e = smt.Int("event")
    value = smt.BitVec("value", 32)
    active, callers, memory = p.State.active, p.State.callers, p.State.world

    def recurrence(ptr, length, prefix, world, j):
        # The precondition fixes the pointer offset at zero.
        address = smt.Concat(smt.Extract(63, 56, ptr), smt.ZeroExt(24, j))
        byte = p.World.bytes(world)[address]
        return smt.Implies(
            smt.ULT(j, length), prefix[j + 1] == prefix[j] + smt.ZeroExt(24, byte)
        )

    # This is a read-only borrow of a caller-owned live object.
    obj = smt.Extract(63, 56, ptr)
    pre = kd.define(
        f"{p.State}.sum_bytes.pre",
        [ptr, length, prefix, world],
        smt.And(
            smt.Extract(55, 0, ptr) == 0,
            smt.UGT(obj, 1),
            smt.BV2Int(obj) < p.World.next_object(world),
            p.World.live(world)[obj],
            smt.ULE(smt.ZeroExt(32, length), p.World.size(world)[obj]),
            *(
                smt.Extract(63, 56, p.globals[name](world)) != obj
                for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            ),
            prefix[0] == 0,
            smt.ForAll([idx], recurrence(ptr, length, prefix, world, idx)),
        ),
    )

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
                    recurrence(ptr, length, prefix, memory(s), i_slot(frame)),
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
    p = reflect(m, entries=("example",))
    prove_example(p, prove_sum_bytes(p))


def prove_example(p: Program, contract: SumContract):
    f = p.functions["example"]
    result = f.result
    assert result is not None
    active, callers, world = p.State.active, p.State.callers, p.State.world
    data, more, first, tmp1, _, tmp2, total = f.locals.values()
    s, t = smt.Consts("before after", p.State)
    e = smt.Int("event")
    current_world = smt.Const("wrapper_world", p.World)
    pc = f.entry_pc
    pcs = []
    while pc:
        pcs.append(pc)
        successors = p.blocks_by_pc[pc].successor_pcs
        pc = successors[0] if successors else 0
    setup, allocate, call1, after1, call2, after2, check, set_result, end = pcs

    # Expected contents of the two allocations and concrete ghost sums.
    def buffer(obj, contents):
        addr = smt.BitVecVal(obj << 56, 64)
        length = smt.BitVecVal(len(contents), 32)
        sums = smt.K(smt.BitVecSort(32), smt.BitVecVal(0, 32))
        subtotal = 0
        for i, byte in enumerate(contents, 1):
            subtotal += byte
            sums = smt.Store(sums, i, subtotal)

        def allocated(w):
            return smt.And(
                p.World.live(w)[obj],
                p.World.size(w)[obj] == len(contents),
                *(
                    p.World.bytes(w)[addr + i] == byte
                    for i, byte in enumerate(contents)
                ),
            )

        return (addr, length, sums), allocated

    args1, allocated1 = buffer(2, (2, 5, 7))
    args2, allocated2 = buffer(3, (11, 13))

    def buffers(w):
        return smt.And(
            p.World.next_object(w) == 4,
            *(
                p.globals[name](w) == 0
                for name in ("__CPROVER_deallocated", "__CPROVER_dead_object")
            ),
            allocated1(w),
            allocated2(w),
        )

    ready = [
        kd.prove(
            smt.ForAll(
                [current_world],
                smt.Implies(buffers(current_world), contract.pre(*args, current_world)),
            ),
            unfold=[contract.pre],
        )
        for args in (args1, args2)
    ]

    def has_addresses(frame):
        return smt.And(data(frame) == args1[0], more(frame) == args2[0])

    def in_caller(state):
        frame = active(state)
        pc = f.pc(frame)
        return smt.And(
            f.recognizer(frame),
            smt.Length(callers(state)) == 0,
            smt.Or(*(pc == loc for loc in (*pcs, 0))),
            smt.Implies(
                smt.Or(pc == setup, pc == allocate), world(state) == p.empty_world
            ),
            smt.Implies(
                smt.Or(pc == call1, pc == after1, pc == call2, pc == after2),
                smt.And(buffers(world(state)), has_addresses(frame)),
            ),
            smt.Implies(pc == after1, tmp1(frame) == 14),
            smt.Implies(smt.Or(pc == call2, pc == after2), first(frame) == 14),
            smt.Implies(pc == after2, tmp2(frame) == 24),
            smt.Implies(smt.Or(pc == check, pc == set_result), total(frame) == 38),
            smt.Implies(smt.Or(pc == end, pc == 0), result(frame) == 38),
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
            has_addresses(saved),
            smt.BoolVal(True) if site == call1 else first(saved) == 14,
            buffers(world(state)),
        )

    def invariant(state):
        return smt.Or(
            in_caller(state), *(in_call(site, args, state) for site, args in calls)
        )

    def post(e, t):
        return smt.And(e == 0, invariant(t))

    preserve = kd.Lemma(
        smt.ForAll(
            [s, e, t], smt.Implies(smt.And(invariant(s), p.step(s, e, t)), post(e, t))
        )
    )
    s0, e0, t0 = preserve.fixes()
    by = []
    for b in f.blocks.values():
        reasons = [block_dispatch(p, f, b)(s0, e0, t0), b.relation.defn(s0, e0, t0)]
        for (site, args), prepared in zip(calls, ready, strict=True):
            if b.pc == site:
                reasons.extend(
                    [prepared(world(t0)), contract.enter(*args, callers(t0), world(t0))]
                )
        by.append(
            kd.prove(
                smt.Implies(
                    smt.And(
                        in_caller(s0), f.pc(active(s0)) == b.pc, p.step(s0, e0, t0)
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
                    smt.And(in_call(site, args, s0), p.step(s0, e0, t0)), post(e0, t0)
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
    start = p.entry(f.name)
    reachable = reachable_invariant(
        p, start, invariant, kd.prove(invariant(start)), step
    )

    for prop in (p.no_bad, p.within_capacity):
        goal = kd.Lemma(prop(start))
        goal.unfold(prop)
        goal.intro()
        witnesses, _ = goal.obtain(-1)
        before, *event, after = cast(list[smt.ExprRef], witnesses)
        label = event[0] if event else smt.IntVal(-1)
        goal.auto(by=[reachable(before), step(before, label, after)])
        goal.qed()

    returned = kd.Lemma(
        smt.ForAll(
            [s],
            smt.Implies(
                smt.And(
                    p.reach(start, s),
                    p.returned(f.name, s),
                    smt.Length(callers(s)) == 0,
                ),
                result(active(s)) == 38,
            ),
        )
    )
    final = returned.fix()
    returned.auto(by=[reachable(final)])
    returned.qed()


def no_terminal_step(p, f, s, e, t):
    return kd.prove(
        smt.Implies(p.returned(f.name, s), smt.Not(p.step(s, e, t))),
        by=[
            p.step.defn(s, e, t),
            *(b.relation.defn(s, e, t) for b in p.blocks_by_pc.values()),
        ],
    )
