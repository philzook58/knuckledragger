"""Prove bump's enforced C contract by a per-PC invariant."""

import kdrag as kd
from kdrag.contrib.cbmc import FrameRef, Function, Program, StateRef, WorldRef
from kdrag.contrib.cbmc.memory import load_bytes
from kdrag.contrib.cbmc.proof import (
    PCInvariant,
    finish_meets_spec,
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
    """Prove ``statement``, bump's contract, from an invariant at each PC."""
    wrapper = program.functions["bump"]
    original = program.functions["__CPROVER_contracts_original_bump"]
    frame_of, world_of = program.State.frame, program.State.world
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

    # p's object keeps its size and (until the write) its bytes, p's object
    # stays alive and unfreed, and p's object is older than every object
    # allocated so far.
    def unchanged(world: WorldRef, value: ExprRef) -> BoolRef:
        """``w`` agrees with the initial world on p's object, and *p is ``value``."""
        return And(
            size(world)[obj] == size(initial_world)[obj],
            Implies(
                obj != program.pointer_object(dead(initial_world)),
                obj != program.pointer_object(dead(world)),
            ),
            freed(world) == freed(initial_world),
            Implies(UGE(next_object(world), 2), ULT(obj, next_object(world))),
            load_bytes(program, world, p, 4) == value,
        )

    # What __CPROVER_rw_ok(p, 4) means after rewrite_rw_ok.
    def rw_ok(world: WorldRef) -> BoolRef:
        """``__CPROVER_rw_ok(p, 4)`` in ``w``."""
        return And(
            obj != 0,
            obj != 1,
            obj != program.pointer_object(dead(world)),
            obj != program.pointer_object(freed(world)),
            ULE(
                ZeroExt(9, program.pointer_offset(p)) + 4, ZeroExt(1, size(world)[obj])
            ),
        )

    # Each function's own copy of p, which CBMC took the address of.
    def stored_p(world: WorldRef, frame: FrameRef, fn: Function) -> BoolRef:
        """``fn``'s in-memory copy of p holds p, in an object other than p's."""
        address = fn.addresses["bump::p"](frame)
        return And(
            program.pointer_object(address) != obj,
            load_bytes(program, world, address, 8) == p,
        )

    # The wrapper: assume rw_ok, save *p, call the original, check ensures.
    pcs = sorted(pc for pc in wrapper.blocks if pc >= 0)
    (assume,) = [
        pc for pc in pcs if wrapper.blocks[pc].instructions[0].type == "ASSUME"
    ]
    (call,) = [pc for pc in pcs if wrapper.blocks[pc].callee is not None]

    def wrapper_invariants(state: StateRef) -> dict[int, BoolRef]:
        """The invariant at each PC of the wrapper."""
        frame, world = frame_of(state), world_of(state)
        checked = And(unchanged(world, old), tmp(frame) == p, rw_ok(world), no_overflow)
        returned = And(
            unchanged(world, old + 1),
            tmp(frame) == p,
            tmp_old(frame) == old,
            rw_ok(world),
            no_overflow,
        )
        return {
            wrapper.entry_pc: And(
                world == initial_world, wrapper.locals["bump::p"](frame) == p
            ),
            pcs[0]: And(unchanged(world, old), stored_p(world, frame, wrapper)),
            assume: And(unchanged(world, old), tmp(frame) == p),
            **{pc: checked for pc in pcs if assume < pc < call},
            call: And(checked, tmp_old(frame) == old),
            **{pc: returned for pc in pcs if pc > call},
        }

    # The original body writes *p = *p + 1.
    body = sorted(pc for pc in original.blocks if pc >= 0)

    def original_invariants(state: StateRef) -> dict[int, BoolRef]:
        """The invariant at each PC of the original body."""
        frame, world = frame_of(state), world_of(state)
        running = And(
            unchanged(world, old),
            rw_ok(world),
            no_overflow,
            stored_p(world, frame, original),
        )
        return {
            original.entry_pc: And(
                unchanged(world, old),
                rw_ok(world),
                no_overflow,
                original.locals["bump::p"](frame) == p,
            ),
            **{pc: running for pc in body[:-1]},
            body[-1]: And(
                unchanged(world, old + 1),
                rw_ok(world),
                program.pointer_object(original.addresses["bump::p"](frame)) != obj,
            ),
        }

    def called(stack: SeqRef) -> BoolRef:
        """The suspended wrapper, waiting at its call block."""
        top = program.State.mk(frame_of(program.entry("bump", p)), stack, initial_world)
        saved, suspended = saved_caller(program, wrapper, wrapper.blocks[call], top)
        return And(
            Length(stack) == 1,
            suspended,
            tmp(saved) == p,
            tmp_old(saved) == old,
            no_overflow,
        )

    invariant: PCInvariant = prove_invariant(
        program,
        program.entry("bump", p, world=initial_world),
        requires,
        invariants={
            wrapper.name: wrapper_invariants,
            original.name: original_invariants,
        },
        call_stacks={
            wrapper.name: lambda stack: Length(stack) == 0,
            original.name: called,
        },
    )
    finish_meets_spec(program, theorem, invariant, "bump")
    return theorem.qed()
