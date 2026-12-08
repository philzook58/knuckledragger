"""Prove bump's enforced C contract by a per-PC invariant."""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import RETURNED_PC, STOPPED_PC, Program
from kdrag.contrib.cbmc.memory import load_bytes, memory_lemmas
from kdrag.contrib.cbmc.proof import (
    block_cases,
    discharge_call_safety,
    pc_assertions,
    reachable_invariant,
    saved_caller,
)
from kdrag.smt import (
    And,
    BoolRef,
    Consts,
    Implies,
    Int,
    Length,
    Not,
    UGE,
    ULE,
    ULT,
    ZeroExt,
)


def prove_bump(program: Program, statement: BoolRef) -> kd.Proof:
    wrapper = program.functions["bump"]
    original = program.functions["__CPROVER_contracts_original_bump"]
    frame, stack, world = (
        program.State.frame,
        program.State.call_stack,
        program.State.world,
    )
    heap_size, next_object = program.World.object_size, program.World.next_object
    dead, freed = (
        program.globals[n] for n in ("__CPROVER_dead_object", "__CPROVER_deallocated")
    )

    theorem = kd.Lemma(statement)
    p, initial_world = theorem.fixes()
    requires = theorem.intro()
    obj = program.pointer_object(p)
    old = load_bytes(program, initial_world, p, 4)

    # Facts about memory that hold throughout: p's object keeps its size and
    # bytes (until the write), CBMC's dead/freed trackers are unchanged, and
    # p's object is older than every object allocated so far.
    def unchanged(w, value):
        return And(
            heap_size(w)[obj] == heap_size(initial_world)[obj],
            dead(w) == dead(initial_world),
            freed(w) == freed(initial_world),
            Implies(UGE(next_object(w), 2), ULT(obj, next_object(w))),
            load_bytes(program, w, p, 4) == value,
        )

    # What __CPROVER_rw_ok(p, 4) means after rewrite_rw_ok. CBMC zero-extends
    # the offset, so its "offset < 0" check never fires.
    def rw_ok(w):
        offset = program.pointer_offset(p)
        return And(
            obj != 0,
            obj != 1,
            obj != program.pointer_object(dead(w)),
            obj != program.pointer_object(freed(w)),
            ULE(ZeroExt(9, offset) + 4, ZeroExt(1, heap_size(w)[obj])),
        )

    def stored_p(w, f, fn):
        """The function's own copy of p, which CBMC took the address of."""
        address = fn.addresses["bump::p"](f)
        return And(
            program.pointer_object(address) != obj,
            load_bytes(program, w, address, 8) == p,
        )

    # The wrapper's blocks, in execution order.
    pcs = sorted(pc for pc in wrapper.blocks if pc >= 0)
    (assume,) = [
        pc for pc in pcs if wrapper.blocks[pc].instructions[0].type == "ASSUME"
    ]
    (call,) = [pc for pc in pcs if wrapper.blocks[pc].callee is not None]
    tmp, tmp_old = (wrapper.locals[n] for n in ("bump::tmp_cc", "bump::tmp_cc$0"))

    def wrapper_facts(s):
        f, w = frame(s), world(s)
        checked = And(unchanged(w, old), tmp(f) == p, rw_ok(w))
        returned = And(unchanged(w, old + 1), tmp(f) == p, tmp_old(f) == old, rw_ok(w))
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

    # The original body, called from the wrapper's call block.
    body_pcs = sorted(pc for pc in original.blocks if pc >= 0)

    def original_facts(s):
        f, w = frame(s), world(s)
        running = And(unchanged(w, old), rw_ok(w), stored_p(w, f, original))
        return {
            original.entry_pc: And(
                unchanged(w, old), rw_ok(w), original.locals["bump::p"](f) == p
            ),
            **{pc: running for pc in body_pcs[:-1]},
            body_pcs[-1]: And(unchanged(w, old + 1), rw_ok(w)),
        }

    # One opaque definition per PC, so that each block case only unfolds the
    # facts at its own PC and its successors.
    state = smt.Const("state", program.State)
    at = {
        (fn.name, pc): kd.define(f"{program.State}.{fn.name}.at{pc}", [state], fact)
        for fn, facts in ((wrapper, wrapper_facts), (original, original_facts))
        for pc, fact in facts(state).items()
    }

    def assertions(fn, s):
        return {
            **{pc: d(s) for (name, pc), d in at.items() if name == fn.name},
            RETURNED_PC: True,
            STOPPED_PC: True,
        }

    def in_wrapper(s):
        return And(
            Length(stack(s)) == 0,
            pc_assertions(program, wrapper, s, assertions(wrapper, s)),
        )

    start = program.entry("bump", p, world=initial_world)
    start_frame = frame(start)

    # The suspended wrapper, as a fact about the call stack alone.
    calls = smt.Const("call_stack", smt.SeqSort(program.Frame))
    saved, suspended = saved_caller(
        program,
        wrapper,
        wrapper.blocks[call],
        program.State.mk(start_frame, calls, initial_world),
    )
    called = kd.define(
        f"{program.State}.bump.called",
        [calls],
        And(Length(calls) == 1, suspended, tmp(saved) == p, tmp_old(saved) == old),
    )

    def in_original(s):
        return And(
            called(stack(s)),
            pc_assertions(program, original, s, assertions(original, s)),
        )

    def invariant(s):
        return Implies(requires, in_wrapper(s) | in_original(s))

    s, t = Consts("before after", program.State)
    e = Int("event")
    preserve = kd.Lemma(
        smt.ForAll(
            [s, e, t],
            Implies(
                And(invariant(s), program.step(s, e, t)),
                And(Implies(requires, Not(e > 0)), invariant(t)),
            ),
        )
    )
    s, e, t = preserve.fixes()

    memory = memory_lemmas(program)

    def unfold_at(fn, block):
        """The block's equation, its own facts, and the facts where it can go."""
        by = [block.step.defn(s, e, t), at[fn.name, block.pc].defn(s), *memory]
        if block.callee is not None:
            by.append(called.defn(stack(t)))
        if fn is original and block.pc == body_pcs[-1]:
            by.append(called.defn(stack(s)))
        targets = [(fn, pc) for pc in block.successors]
        if block.callee is not None:
            targets = [(original, original.entry_pc)]
        if fn is original and block.pc == body_pcs[-1]:
            targets = [(wrapper, pc) for pc in wrapper.blocks[call].successors]
        targets = [(g, pc) for g, pc in targets if (g.name, pc) in at]
        return by + [at[g.name, pc].defn(t) for g, pc in targets]

    # Prove each block safe, and that it keeps the invariant, assuming only
    # the facts at its own PC. With the whole invariant as the hypothesis,
    # z3 took seconds per block to find them.
    def facts(fn, block):
        here = at[fn.name, block.pc](s)
        if fn is original:
            return And(here, called(stack(s)))
        return And(here, Length(stack(s)) == 0)

    def safe(fn):
        return lambda b: Implies(
            And(facts(fn, b), requires, program.step(s, e, t)), Not(e > 0)
        )

    def keeps(fn):
        return lambda b: Implies(And(facts(fn, b), program.step(s, e, t)), invariant(t))

    cases = []
    for fn in (wrapper, original):
        # Safety needs the block's equation and its own facts; keeping the
        # invariant also needs the facts where the block can go.
        own = lambda b, fn=fn: unfold_at(fn, b)[: 2 + len(memory)]  # noqa: E731
        cases += block_cases(program, fn, safe(fn), s, e, t, own)
        cases += block_cases(
            program, fn, keeps(fn), s, e, t, lambda b, fn=fn: unfold_at(fn, b)
        )
    preserve.auto(by=cases)
    step = preserve.qed()

    initial = kd.prove(
        invariant(start), by=[at[wrapper.name, wrapper.entry_pc].defn(start)]
    )
    reachable = reachable_invariant(program, start, invariant, initial, step)
    discharge_call_safety(program, theorem, reachable, step)
    theorem.auto()
    return theorem.qed()
