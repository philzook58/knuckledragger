"""Proof lemmas for the reflected block and finite-trace definitions."""

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import cache
from itertools import count
from typing import cast

import kdrag as kd
from kdrag import smt
from kdrag.tactics import ProofState

from . import (
    RETURNED_PC,
    STOPPED_PC,
    Block,
    FrameRef,
    Function,
    Program,
    StateRef,
    failed,
)

# hints(function, block, before, event, after): lemma instances for a block's case.
type Hints = Callable[
    [Function, Block, StateRef, smt.ExprRef, StateRef], list[kd.Proof]
]


def saved_caller(
    program: Program, caller: Function, call: Block, state: StateRef
) -> tuple[FrameRef, smt.BoolRef]:
    """Return the top saved frame and the guard that it is suspended at ``call``."""
    stack = program.State.call_stack(state)
    depth = smt.Length(stack)
    frame = stack[depth - 1]
    return frame, smt.And(
        depth > 0, caller.recognizer(frame), caller.pc(frame) == call.pc
    )


def _step_at(
    program: Program, function: Function, block: Block | None, pc: int = RETURNED_PC
) -> kd.Proof:
    """At ``block``'s frame and PC, ``program.step`` is ``block.step``.

    With ``None``, there is no step at ``pc`` (by default ``RETURNED_PC``).
    Instantiate with before, event, and after. Block effects stay folded.
    """
    before, after = smt.Consts("before after", program.State)
    event = smt.Int("event")
    frame = program.State.frame(before)
    pc = pc if block is None else block.pc
    relation = smt.BoolVal(False) if block is None else block.step(before, event, after)
    goal = kd.Lemma(
        smt.ForAll(
            [before, event, after],
            smt.Implies(
                smt.And(function.recognizer(frame), function.pc(frame) == pc),
                program.step(before, event, after) == relation,
            ),
        )
    )
    before, event, after = goal.fixes()
    goal.auto(
        by=[
            program.step.defn(before, event, after),
            *(
                _block_guard(program.State.frame, fn.recognizer, fn.pc, candidate)(
                    before, event, after
                )
                for fn in program.functions.values()
                for candidate in fn.blocks.values()
            ),
        ],
    )
    return goal.qed()


def _pc_assertions(
    program: Program,
    function: Function,
    state: StateRef,
    assertions: dict[int, smt.BoolRef | bool],
) -> smt.BoolRef:
    """The active frame is ``function`` at an annotated PC, whose assertion holds.

    ``assertions`` is an inductive assertion map in Floyd's style: one
    formula per PC, like annotations written on the listing.
    """
    frame = program.State.frame(state)
    pc = function.pc(frame)
    return smt.And(
        function.recognizer(frame),
        smt.Or(*(pc == k for k in assertions)),
        *(smt.Implies(pc == k, a) for k, a in assertions.items() if a is not True),
    )


def _block_cases(
    program: Program,
    function: Function,
    claim: smt.BoolRef | Callable[[Block], smt.BoolRef],
    before: StateRef,
    event: smt.ExprRef,
    after: StateRef,
    by: Callable[[Block], list[kd.Proof]],
    timeout: int = 5000,
) -> list[kd.Proof]:
    """Prove ``claim`` separately at each block of ``function``.

    Each case assumes the active frame is at that block and uses ``_step_at``
    together with ``by(block)``. ``claim`` may depend on the block, so that
    a case assumes only the facts at its own PC; small call-stack facts are much
    faster. Two more cases cover ``RETURNED_PC`` and ``STOPPED_PC``, which
    have no step. Pass the results to ``auto``, together with the facts that
    restrict which PCs are possible.
    """
    frame = program.State.frame(before)
    cases = [
        _step_at(program, function, None, pc)(before, event, after)
        for pc in (RETURNED_PC, STOPPED_PC)
    ]
    for block in function.blocks.values():
        guard = smt.And(function.recognizer(frame), function.pc(frame) == block.pc)
        try:
            cases.append(
                kd.prove(
                    smt.Implies(
                        guard, claim if isinstance(claim, smt.BoolRef) else claim(block)
                    ),
                    by=[_step_at(program, function, block)(before, event, after)]
                    + by(block),
                    timeout=timeout,
                )
            )
        except (kd.kernel.LemmaError, TimeoutError) as exc:
            exc.add_note(f"in the case for block {block.name} (PC {block.pc})")
            raise
    return cases


@cache
def _block_guard(
    frame: smt.FuncDeclRef,
    recognizer: smt.FuncDeclRef,
    pc: smt.FuncDeclRef,
    block: Block,
) -> kd.Proof:
    """A block's step only fires at its own frame constructor and PC."""
    before, after = smt.Consts("before after", frame.domain(0))
    event = smt.Int("event")
    return kd.prove(
        smt.ForAll(
            [before, event, after],
            smt.Implies(
                block.step(before, event, after),
                smt.And(recognizer(frame(before)), pc(frame(before)) == block.pc),
            ),
        ),
        unfold=[block.step],
    )


@dataclass(frozen=True)
class PCInvariant:
    """A proved per-PC invariant, from :func:`prove_invariant`.

    ``reachable`` proves ``forall s, reach(start, s) -> invariant(s)``;
    ``step`` proves ``forall s e t, invariant(s) /\\ step(s, e, t) ->
    (requires -> not e > 0) /\\ invariant(t)``; :func:`finish_never_fails`
    uses both. ``facts[name, pc]`` is the opaque
    definition of the facts at that PC.
    """

    reachable: kd.Proof
    step: kd.Proof
    facts: dict[tuple[str, int], smt.FuncDeclRef]


def finish_never_fails(
    program: Program,
    goal: ProofState,
    invariant: PCInvariant,
    function: str,
    *,
    by: Sequence[kd.Proof] = (),
    timeout: int = 1000,
) -> None:
    """Close a ``never_fails(function, ...)`` goal from ``invariant``.

    Open the input quantifiers and introduce the precondition first. No
    step fails, since every reachable state satisfies the invariant and
    its steps have no failing event. A returned state has the facts at
    ``RETURNED_PC``, which, with ``by``, must give ``ensures``.
    """
    goal.split()
    goal.unfold(program.no_fail)
    goal.intro()
    witnesses, _ = goal.obtain(-1)
    before, event, after = cast(list[smt.ExprRef], witnesses)
    goal.auto(by=[invariant.reachable(before), invariant.step(before, event, after)])
    final = goal.fix()
    returned = invariant.facts.get((function, RETURNED_PC))
    facts = [] if returned is None else [returned.defn(final)]
    goal.auto(by=[invariant.reachable(final), *facts, *by], timeout=timeout)


def prove_invariant(
    program: Program,
    start: StateRef,
    requires: smt.BoolRef,
    *,
    facts: dict[str, Callable[[StateRef], dict[int, smt.BoolRef]]],
    call_stacks: dict[str, Callable[[smt.SeqRef], smt.BoolRef]],
    hints: Hints = lambda fn, block, before, event, after: [],
    timeout: int = 5000,
    safety_hints: Hints | None = None,
) -> PCInvariant:
    """Prove that every state reachable from ``start`` satisfies per-PC facts.

    ``facts[name](state)`` gives the facts at each PC of that function; a PC
    it leaves out cannot be reached, except ``RETURNED_PC`` and
    ``STOPPED_PC``, which default to ``True``. ``call_stacks[name](call_stack)``
    describes the call stack while that function is active. Under
    ``requires``, every block is proved not to fail and to keep the
    invariant, each in its own small z3 call that assumes only the facts at
    its PC. The facts and call stacks are opaque definitions, unfolded only at
    their block and its targets: successors, a callee's entry, or the
    caller's return site. ``hints(function, block, before, event, after)``
    adds lemma instances for a block's cases; ``safety_hints``, if given,
    replaces it for the safety cases, which often need much less.
    """
    from .memory import memory_lemmas

    State, frame, stack = program.State, program.State.frame, program.State.call_stack
    names = list(facts)
    state = smt.Const("state", State)
    calls = smt.Const("call_stack", smt.SeqSort(program.Frame))
    n = next(_invariants)
    facts_at = {
        (name, pc): kd.define(f"{State}.{name}.at{pc}.{n}", [state], fact)
        for name in names
        for pc, fact in facts[name](state).items()
    }
    stack_facts = {
        name: kd.define(
            f"{State}.{name}.context.{n}", [calls], call_stacks[name](calls)
        )
        for name in names
    }

    def holds(name: str, state: StateRef) -> smt.BoolRef:
        """``name`` is the active function, at a PC whose facts hold."""
        fn = program.functions[name]
        assertions: dict[int, smt.BoolRef | bool] = {
            RETURNED_PC: True,
            STOPPED_PC: True,
        }
        assertions |= {
            pc: d(state) for (fn_name, pc), d in facts_at.items() if fn_name == name
        }
        return smt.And(
            stack_facts[name](stack(state)),
            _pc_assertions(program, fn, state, assertions),
        )

    def invariant(state: StateRef) -> smt.BoolRef:
        """Under ``requires``, some function's facts hold."""
        return smt.Implies(requires, smt.Or(*(holds(name, state) for name in names)))

    def targets(fn: Function, block: Block) -> list[tuple[str, int]]:
        """Where the block can go: (function name, PC) pairs."""
        if block.callee is not None:
            return [(block.callee, program.functions[block.callee].entry_pc)]
        out = [(fn.name, pc) for pc in block.successors]
        if block.instructions and block.instructions[-1].type == "END_FUNCTION":
            out.append((fn.name, RETURNED_PC))
            out += [
                (caller.name, pc)
                for caller in program.functions.values()
                if caller.name in facts
                for call in caller.blocks.values()
                if call.callee == fn.name
                for pc in call.successors
            ]
        return out

    before, after = smt.Consts("before after", State)
    event = smt.Int("event")
    preserve = kd.Lemma(
        smt.ForAll(
            [before, event, after],
            smt.Implies(
                smt.And(invariant(before), program.step(before, event, after)),
                smt.And(
                    smt.Implies(requires, smt.Not(failed(event))), invariant(after)
                ),
            ),
        )
    )
    before, event, after = preserve.fixes()
    memory = list(memory_lemmas(program))
    if "alloc" in program.memory_ops:
        memory.append(program.memory_ops["alloc"].defn)
    cases = []
    for name in names:
        fn = program.functions[name]

        def here(block: Block, fn: Function = fn) -> smt.BoolRef:
            """The facts and context at ``block``, before its step."""
            return smt.And(
                facts_at[fn.name, block.pc](before), stack_facts[fn.name](stack(before))
            )

        def own(
            block: Block, fn: Function = fn, extra: Hints = hints
        ) -> list[kd.Proof]:
            """The block's step, its own facts unfolded, and the hints."""
            facts_here = [
                facts_at[fn.name, block.pc].defn(before),
                stack_facts[fn.name].defn(stack(before)),
            ]
            return [
                block.step.defn(before, event, after),
                *facts_here,
                *memory,
                *extra(fn, block, before, event, after),
            ]

        def own_safe(block: Block, fn: Function = fn) -> list[kd.Proof]:
            """Like ``own``, with the safety hints."""
            return own(block, fn, hints if safety_hints is None else safety_hints)

        def where(block: Block, fn: Function = fn) -> list[kd.Proof]:
            """Like ``own``, plus the facts at every place the block can go."""
            out = []
            for target, pc in targets(fn, block):
                out.append(stack_facts[target].defn(stack(after)))
                if (target, pc) in facts_at:
                    out.append(facts_at[target, pc].defn(after))
            return own(block) + out

        def safe(
            block: Block, here: Callable[[Block], smt.BoolRef] = here
        ) -> smt.BoolRef:
            """A step from ``block`` does not fail."""
            return smt.Implies(
                smt.And(here(block), requires, program.step(before, event, after)),
                smt.Not(failed(event)),
            )

        def keeps(
            block: Block, here: Callable[[Block], smt.BoolRef] = here
        ) -> smt.BoolRef:
            """A step from ``block`` keeps the invariant."""
            return smt.Implies(
                smt.And(here(block), program.step(before, event, after)),
                invariant(after),
            )

        cases += _block_cases(
            program, fn, safe, before, event, after, own_safe, timeout
        )
        cases += _block_cases(program, fn, keeps, before, event, after, where, timeout)
    preserve.auto(by=cases, timeout=timeout)
    step = preserve.qed()
    # The start state is some function's entry.
    (first,) = [
        fn
        for fn in program.functions.values()
        if fn.name in facts
        if smt.simplify(frame(start)).decl() == fn.constructor
    ]
    initial = kd.prove(
        invariant(start),
        by=[
            facts_at[first.name, first.entry_pc].defn(start),
            stack_facts[first.name].defn(stack(start)),
        ],
        timeout=timeout,
    )
    reachable = _reachable_invariant(program, start, invariant, initial, step)
    return PCInvariant(reachable, step, facts_at)


_invariants = count()


def _reachable_invariant(
    program: Program,
    start: StateRef,
    invariant: Callable[[StateRef], smt.BoolRef],
    initial: kd.Proof,
    preserves: kd.Proof,
) -> kd.Proof:
    """Lift an inductive invariant to every state reachable from ``start``.

    Supply proofs of ``invariant(start)`` and of preservation, quantified as
    ``forall before, event, after``. Preservation can include a stronger
    postcondition, such as a constraint on the event.
    """
    from kdrag.int import induct_nat

    # Induct on an opaque copy of the invariant, so that the cost of the
    # induction does not grow with the invariant.
    state, after = smt.Consts("state after", program.State)
    event = smt.Int("event")
    full = invariant
    opaque = kd.define(
        f"{program.State}.invariant{next(_invariants)}", [state], full(state)
    )
    initial = kd.prove(opaque(start), by=[initial, opaque.defn(start)])
    preserves = kd.prove(
        smt.ForAll(
            [state, event, after],
            smt.Implies(
                smt.And(opaque(state), program.step(state, event, after)), opaque(after)
            ),
        ),
        by=[preserves, opaque.defn],
    )
    invariant = opaque

    trace = smt.Const("trace", smt.SeqSort(program.State))
    assert isinstance(trace, smt.SeqRef)
    last = kd.Lemma(
        smt.ForAll(
            [trace],
            smt.Implies(
                smt.And(program._trace(trace), trace[0] == start),
                invariant(trace[smt.Length(trace) - 1]),
            ),
        )
    )
    trace = last.fix()
    assert isinstance(trace, smt.SeqRef)
    length = smt.Length(trace)
    prefix = smt.And(program._trace(trace), trace[0] == start)

    def at(i: smt.ExprRef) -> smt.BoolRef:
        """If the trace reaches index ``i``, the invariant holds there."""
        return smt.Implies(smt.And(prefix, i < length), invariant(trace[i]))

    # Induct on the index into the trace.
    base = kd.prove(at(smt.IntVal(0)), by=initial)
    induction = induct_nat(length - 1, at)
    advance = kd.Lemma(induction.thm.arg(0).arg(1))
    i = advance.fix()
    exists_edge = smt.Exists([event], program.step(trace[i], event, trace[i + 1]))
    adjacent = kd.prove(
        smt.Implies(
            smt.And(program._trace(trace), i >= 0, i + 1 < length), exists_edge
        ),
        unfold=[program._trace],
    )
    advance.intros()
    event, _ = advance.obtain(exists_edge, by=[adjacent])
    assert isinstance(event, smt.ExprRef)
    advance.auto(by=[preserves(trace[i], event, trace[i + 1])])
    nonempty = kd.prove(
        smt.Implies(program._trace(trace), length > 0), unfold=[program._trace]
    )
    last.auto(by=[induction, base, advance.qed(), nonempty])
    last_pf = last.qed()

    # reach(start, state) gives a trace ending at state.
    conclusion = kd.Lemma(
        smt.ForAll([state], smt.Implies(program.reach(start, state), full(state)))
    )
    final = conclusion.fix()
    conclusion.intro()
    conclusion.unfold(program.reach, at=0)
    witness, _ = conclusion.obtain(0)
    assert isinstance(witness, smt.SeqRef)
    conclusion.auto(by=[last_pf(witness), opaque.defn(final)])
    return conclusion.qed()
