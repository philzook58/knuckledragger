"""Prove sum_two by a per-PC invariant over sum_two and both sum_bytes calls."""

import kdrag as kd
from kdrag.contrib.cbmc import RETURNED_PC, Block, FrameRef, Function, Program, StateRef
from kdrag.contrib.cbmc.memory import indexed_byte_access
from kdrag.contrib.cbmc.proof import (
    PCInvariant,
    discharge_no_fail,
    prove_invariant,
    saved_caller,
)
from kdrag.smt import (
    And,
    BitVec,
    BoolRef,
    Const,
    ExprRef,
    ForAll,
    FuncDeclRef,
    If,
    Implies,
    Length,
    Or,
    SeqRef,
    ULE,
    ULT,
    ZeroExt,
)


def prove_sum_two(
    program: Program,
    statement: BoolRef,
    byte_sum: FuncDeclRef,
    valid_bytes: FuncDeclRef,
) -> kd.Proof:
    """Prove ``statement``, sum_two's spec, from facts at each PC of both functions."""
    caller, callee = program.functions["sum_two"], program.functions["sum_bytes"]
    frame_of, world_of = program.State.frame, program.State.world
    p_, n_, q_, m_, first, tmp1, tmp2 = (
        caller.locals[f"sum_two::{n}"]
        for n in ("p", "n", "q", "m", "1::first", "$tmp::return_value_sum_bytes")
        + ("$tmp::return_value_sum_bytes$0",)
    )
    ptr_, len_, sum_, i_ = (
        callee.locals[f"sum_bytes::{n}"] for n in ("p", "n", "1::sum", "1::1::i")
    )

    # byte_sum at zero, and one step further.
    world, ptr, j = Const("world", program.World), BitVec("ptr", 64), BitVec("j", 32)
    sum_zero = kd.prove(
        ForAll([world, ptr], byte_sum(world, ptr, 0) == 0), unfold=[byte_sum]
    )
    byte = ZeroExt(24, program.World.heap(world)[ptr + ZeroExt(32, j)])
    sum_next = kd.prove(
        ForAll(
            [world, ptr, j],
            Implies(
                j != -1, byte_sum(world, ptr, j + 1) == byte_sum(world, ptr, j) + byte
            ),
        ),
        by=[byte_sum.defn],
    )

    theorem = kd.Lemma(statement)
    p, n, q, m, initial_world = theorem.fixes()
    requires = theorem.intro()
    sum1, sum2 = byte_sum(initial_world, p, n), byte_sum(initial_world, q, m)
    total = sum1 + sum2

    # sum_two is straight-line: entry, decl, call 1, after, call 2, after, ...
    _, _, call1, after1, call2, after2, jump, end = sorted(caller.blocks)

    def caller_facts(state: StateRef) -> dict[int, BoolRef]:
        """The facts at each PC of sum_two."""
        frame = frame_of(state)
        common = And(
            world_of(state) == initial_world,
            p_(frame) == p,
            n_(frame) == n,
            q_(frame) == q,
            m_(frame) == m,
        )
        return {
            caller.entry_pc: common,
            **{pc: common for pc in sorted(caller.blocks)[1:3]},
            after1: And(common, tmp1(frame) == sum1),
            call2: And(common, first(frame) == sum1),
            after2: And(common, first(frame) == sum1, tmp2(frame) == sum2),
            jump: And(common, caller.return_value(frame) == total),
            end: And(common, caller.return_value(frame) == total),
            RETURNED_PC: And(common, caller.return_value(frame) == total),
        }

    def saved(stack: SeqRef) -> tuple[FrameRef, BoolRef, BoolRef]:
        """sum_two's frame, the only one on the stack, and its call site."""
        frame = stack[0]
        at1 = And(caller.recognizer(frame), caller.pc(frame) == call1)
        at2 = And(caller.recognizer(frame), caller.pc(frame) == call2)
        return frame, at1, at2

    def calling(stack: SeqRef) -> BoolRef:
        """sum_two is suspended at one of its calls, with its arguments."""
        frame, at1, at2 = saved(stack)
        return And(
            Length(stack) == 1,
            Or(at1, And(at2, first(frame) == sum1)),
            p_(frame) == p,
            n_(frame) == n,
            q_(frame) == q,
            m_(frame) == m,
        )

    def arguments(state: StateRef) -> tuple[ExprRef, ExprRef]:
        """The current call's buffer: (p, n) from call 1, else (q, m)."""
        _, at1, _ = saved(program.State.call_stack(state))
        return If(at1, p, q), If(at1, n, m)

    decl = sorted(callee.blocks)[1]
    head = callee.loop_heads[0]
    leave, body = callee.blocks[head].successors
    (back,) = callee.blocks[body].successors

    def callee_facts(state: StateRef) -> dict[int, BoolRef]:
        """The facts at each PC of sum_bytes.

        The loop is stated over sum_bytes's own arguments, which are the
        current call's buffer and length.
        """
        frame = frame_of(state)
        buf, length, i = ptr_(frame), len_(frame), i_(frame)
        which, count = arguments(state)
        common = And(
            world_of(state) == initial_world,
            buf == which,
            length == count,
            valid_bytes(initial_world, buf, length),
        )
        partial = And(
            common, ULE(i, length), sum_(frame) == byte_sum(initial_world, buf, i)
        )
        done = byte_sum(initial_world, buf, length)
        return {
            callee.entry_pc: common,
            decl: common,
            head: partial,
            body: And(partial, ULT(i, length)),
            back: partial,
            leave: And(common, sum_(frame) == done),
            sorted(callee.blocks)[-1]: And(common, callee.return_value(frame) == done),
        }

    def hints(
        fn: Function, block: Block, before: StateRef, event: ExprRef, after: StateRef
    ) -> list[kd.Proof]:
        """The loop's lemmas, at the blocks that need them."""
        frame = frame_of(before)
        buf, length, i = ptr_(frame), len_(frame), i_(frame)
        if fn is callee and block.pc == decl:
            return [sum_zero(initial_world, buf)]
        if fn is callee and block.pc == body:
            return [
                sum_next(initial_world, buf, i),
                valid_bytes.defn(initial_world, buf, length),
                indexed_byte_access(program)(
                    initial_world, buf, ZeroExt(32, length), ZeroExt(32, i)
                ),
            ]
        return []

    start = program.entry("sum_two", p, n, q, m, world=initial_world)
    invariant: PCInvariant = prove_invariant(
        program,
        start,
        requires,
        {caller.name: caller_facts, callee.name: callee_facts},
        {caller.name: lambda stack: Length(stack) == 0, callee.name: calling},
        hints,
    )
    discharge_no_fail(program, theorem, invariant)
    final = theorem.fix()
    theorem.auto(
        by=[
            invariant.reachable(final),
            invariant.at[caller.name, RETURNED_PC].defn(final),
        ]
    )
    return theorem.qed()
