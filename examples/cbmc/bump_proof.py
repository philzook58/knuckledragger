"""Prove bump's enforced C contract by a per-PC invariant."""

import kdrag as kd
from kdrag.contrib.cbmc import FrameRef, Function, Program, StateRef, WorldRef
from kdrag.contrib.cbmc.memory import load_bytes
from kdrag.contrib.cbmc.proof import (
    discharge_call_safety,
    prove_invariant,
    saved_caller,
)
from kdrag.smt import (
    UGE,
    ULE,
    ULT,
    And,
    BitVecVal,
    BoolRef,
    ExprRef,
    Implies,
    Length,
    SeqRef,
    ZeroExt,
)


def prove_bump(program: Program, statement: BoolRef) -> kd.Proof:
    """Prove ``statement``, bump's contract, from facts at each PC."""
    wrapper = program.functions["bump"]
    original = program.functions["__CPROVER_contracts_original_bump"]
    frame, world = program.State.frame, program.State.world
    size, next_object = program.World.object_size, program.World.next_object
    dead, freed = (
        program.globals[n] for n in ("__CPROVER_dead_object", "__CPROVER_deallocated")
    )
    tmp, tmp_old = (wrapper.locals[n] for n in ("bump::tmp_cc", "bump::tmp_cc$0"))

    theorem = kd.Lemma(statement)
    p, initial_world = theorem.fixes()
    requires = theorem.intro()
    obj = program.pointer_object(p)
    old = load_bytes(program, initial_world, p, 4)
    # The contract's *p < INT_MAX, which the wrapper assumes.
    no_overflow = old < BitVecVal(2**31 - 1, 32)

    # p's object keeps its size and (until the write) its bytes, CBMC's
    # dead/freed trackers are unchanged, and p's object is older than every
    # object allocated so far.
    def unchanged(w: WorldRef, value: ExprRef) -> BoolRef:
        """``w`` agrees with the initial world on p's object, and *p is ``value``."""
        return And(
            size(w)[obj] == size(initial_world)[obj],
            dead(w) == dead(initial_world),
            freed(w) == freed(initial_world),
            Implies(UGE(next_object(w), 2), ULT(obj, next_object(w))),
            load_bytes(program, w, p, 4) == value,
        )

    # What __CPROVER_rw_ok(p, 4) means after rewrite_rw_ok.
    def rw_ok(w: WorldRef) -> BoolRef:
        """``__CPROVER_rw_ok(p, 4)`` in ``w``."""
        return And(
            obj != 0,
            obj != 1,
            obj != program.pointer_object(dead(w)),
            obj != program.pointer_object(freed(w)),
            ULE(ZeroExt(9, program.pointer_offset(p)) + 4, ZeroExt(1, size(w)[obj])),
        )

    # Each function's own copy of p, which CBMC took the address of.
    def stored_p(w: WorldRef, f: FrameRef, fn: Function) -> BoolRef:
        """``fn``'s in-memory copy of p holds p, in an object other than p's."""
        address = fn.addresses["bump::p"](f)
        return And(
            program.pointer_object(address) != obj,
            load_bytes(program, w, address, 8) == p,
        )

    # The wrapper: assume rw_ok, save *p, call the original, check ensures.
    pcs = sorted(pc for pc in wrapper.blocks if pc >= 0)
    (assume,) = [
        pc for pc in pcs if wrapper.blocks[pc].instructions[0].type == "ASSUME"
    ]
    (call,) = [pc for pc in pcs if wrapper.blocks[pc].callee is not None]

    def wrapper_facts(state: StateRef) -> dict[int, BoolRef]:
        """The facts at each PC of the wrapper."""
        f, w = frame(state), world(state)
        checked = And(unchanged(w, old), tmp(f) == p, rw_ok(w), no_overflow)
        returned = And(
            unchanged(w, old + 1), tmp(f) == p, tmp_old(f) == old, rw_ok(w), no_overflow
        )
        return {
            wrapper.entry_pc: And(
                w == initial_world, wrapper.locals["bump::p"](f) == p
            ),
            pcs[0]: And(unchanged(w, old), stored_p(w, f, wrapper)),
            assume: And(unchanged(w, old), tmp(f) == p),
            **{pc: checked for pc in pcs if assume < pc < call},
            call: And(checked, tmp_old(f) == old),
            **{pc: returned for pc in pcs if pc > call},
        }

    # The original body writes *p = *p + 1.
    body = sorted(pc for pc in original.blocks if pc >= 0)

    def original_facts(state: StateRef) -> dict[int, BoolRef]:
        """The facts at each PC of the original body."""
        f, w = frame(state), world(state)
        running = And(
            unchanged(w, old), rw_ok(w), no_overflow, stored_p(w, f, original)
        )
        return {
            original.entry_pc: And(
                unchanged(w, old),
                rw_ok(w),
                no_overflow,
                original.locals["bump::p"](f) == p,
            ),
            **{pc: running for pc in body[:-1]},
            body[-1]: And(unchanged(w, old + 1), rw_ok(w)),
        }

    def called(stack: SeqRef) -> BoolRef:
        """The suspended wrapper, waiting at its call block."""
        top = program.State.mk(frame(program.entry("bump", p)), stack, initial_world)
        saved, suspended = saved_caller(program, wrapper, wrapper.blocks[call], top)
        return And(
            Length(stack) == 1,
            suspended,
            tmp(saved) == p,
            tmp_old(saved) == old,
            no_overflow,
        )

    proof = prove_invariant(
        program,
        program.entry("bump", p, world=initial_world),
        requires,
        {wrapper.name: wrapper_facts, original.name: original_facts},
        {wrapper.name: lambda stack: Length(stack) == 0, original.name: called},
    )
    discharge_call_safety(program, theorem, proof.reachable, proof.step)
    theorem.auto()
    return theorem.qed()
