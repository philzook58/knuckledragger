"""Prove sum_two by a per-PC invariant over sum_two and both sum_bytes calls."""

import kdrag as kd
from kdrag.contrib.cbmc import RETURNED_PC, Block, FrameRef, Function, Program, StateRef
from kdrag.contrib.cbmc.memory import indexed_byte_access
from kdrag.contrib.cbmc.proof import (
    discharge_call_safety,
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
    frame, world = program.State.frame, program.State.world
    p_, n_, q_, m_, first, tmp1, tmp2 = (
        caller.locals[f"sum_two::{n}"]
        for n in ("p", "n", "q", "m", "1::first", "$tmp::return_value_sum_bytes")
        + ("$tmp::return_value_sum_bytes$0",)
    )
    ptr_, len_, sum_, i_ = (
        callee.locals[f"sum_bytes::{n}"] for n in ("p", "n", "1::sum", "1::1::i")
    )

    # byte_sum at zero, and one step further.
    w, ptr, j = Const("world", program.World), BitVec("ptr", 64), BitVec("j", 32)
    sum_zero = kd.prove(ForAll([w, ptr], byte_sum(w, ptr, 0) == 0), unfold=[byte_sum])
    byte = ZeroExt(24, program.World.heap(w)[ptr + ZeroExt(32, j)])
    sum_next = kd.prove(
        ForAll(
            [w, ptr, j],
            Implies(j != -1, byte_sum(w, ptr, j + 1) == byte_sum(w, ptr, j) + byte),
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
        f = frame(state)
        common = And(
            world(state) == initial_world,
            p_(f) == p,
            n_(f) == n,
            q_(f) == q,
            m_(f) == m,
        )
        return {
            caller.entry_pc: common,
            **{pc: common for pc in sorted(caller.blocks)[1:3]},
            after1: And(common, tmp1(f) == sum1),
            call2: And(common, first(f) == sum1),
            after2: And(common, first(f) == sum1, tmp2(f) == sum2),
            jump: And(common, caller.return_value(f) == total),
            end: And(common, caller.return_value(f) == total),
            RETURNED_PC: And(common, caller.return_value(f) == total),
        }

    def saved(stack: SeqRef) -> tuple[FrameRef, BoolRef, BoolRef]:
        """sum_two's frame, the only one on the stack, and its call site."""
        f = stack[0]
        at1 = And(caller.recognizer(f), caller.pc(f) == call1)
        at2 = And(caller.recognizer(f), caller.pc(f) == call2)
        return f, at1, at2

    def calling(stack: SeqRef) -> BoolRef:
        """sum_two is suspended at one of its calls, with its arguments."""
        f, at1, at2 = saved(stack)
        return And(
            Length(stack) == 1,
            Or(at1, And(at2, first(f) == sum1)),
            p_(f) == p,
            n_(f) == n,
            q_(f) == q,
            m_(f) == m,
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
        f = frame(state)
        buf, length, i = ptr_(f), len_(f), i_(f)
        which, count = arguments(state)
        common = And(
            world(state) == initial_world,
            buf == which,
            length == count,
            valid_bytes(initial_world, buf, length),
        )
        partial = And(
            common, ULE(i, length), sum_(f) == byte_sum(initial_world, buf, i)
        )
        done = byte_sum(initial_world, buf, length)
        return {
            callee.entry_pc: common,
            decl: common,
            head: partial,
            body: And(partial, ULT(i, length)),
            back: partial,
            leave: And(common, sum_(f) == done),
            sorted(callee.blocks)[-1]: And(common, callee.return_value(f) == done),
        }

    def hints(
        fn: Function, block: Block, before: StateRef, event: ExprRef, after: StateRef
    ) -> list[kd.Proof]:
        """The loop's lemmas, at the blocks that need them."""
        f = frame(before)
        buf, length, i = ptr_(f), len_(f), i_(f)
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
    proof = prove_invariant(
        program,
        start,
        requires,
        {caller.name: caller_facts, callee.name: callee_facts},
        {caller.name: lambda stack: Length(stack) == 0, callee.name: calling},
        hints,
    )
    discharge_call_safety(program, theorem, proof.reachable, proof.step)
    final = theorem.fix()
    theorem.auto(
        by=[proof.reachable(final), proof.at[caller.name, RETURNED_PC].defn(final)]
    )
    return theorem.qed()
