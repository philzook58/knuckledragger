"""Proof lemmas for the reflected block and finite-trace definitions."""

from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from itertools import count
from typing import cast

import kdrag as kd
from kdrag import smt
from kdrag.tactics import ProofState

from . import RETURNED_PC, STOPPED_PC, Block, Function, Program


def saved_caller(
    program: Program, caller: Function, call: Block, state: smt.ExprRef
) -> tuple[smt.ExprRef, smt.BoolRef]:
    """Return the top saved frame and the guard that it is suspended at ``call``."""
    stack = program.State.call_stack(state)
    depth = smt.Length(stack)
    frame = stack[depth - 1]
    return frame, smt.And(
        depth > 0, caller.recognizer(frame), caller.pc(frame) == call.pc
    )


def discharge_call_safety(
    program: Program, goal: ProofState, reachable: kd.Proof, preserves: kd.Proof
) -> None:
    """Discharge the ``no_fail`` clause of a ``valid_nf`` goal.

    Open the input quantifiers and introduce the precondition first.
    ``preserves`` must exclude nonzero events under that precondition and
    the invariant proved by ``reachable``. Leaves the return goal open.
    """
    goal.split()
    goal.unfold(program.no_fail)
    goal.intro()
    witnesses, _ = goal.obtain(-1)
    before, event, after = cast(list[smt.ExprRef], witnesses)
    goal.auto(by=[reachable(before), preserves(before, event, after)])


def step_at(
    program: Program, function: Function, block: Block | None, pc: int = RETURNED_PC
) -> kd.Proof:
    """At ``block``'s frame and PC, ``program.step`` is ``block.step``.

    With ``None``, there is no step at ``pc`` (by default ``RETURNED_PC``).
    Instantiate with before, event, and after. Block effects stay folded.
    """
    s, t = smt.Consts("before after", program.State)
    e = smt.Int("event")
    frame = program.State.frame(s)
    pc = pc if block is None else block.pc
    relation = smt.BoolVal(False) if block is None else block.step(s, e, t)
    goal = kd.Lemma(
        smt.ForAll(
            [s, e, t],
            smt.Implies(
                smt.And(function.recognizer(frame), function.pc(frame) == pc),
                program.step(s, e, t) == relation,
            ),
        )
    )
    s, e, t = goal.fixes()
    goal.auto(
        by=[
            program.step.defn(s, e, t),
            *(
                _block_guard(program.State.frame, f.recognizer, f.pc, b)(s, e, t)
                for f in program.functions.values()
                for b in f.blocks.values()
            ),
        ],
    )
    return goal.qed()


def pc_assertions(
    program: Program,
    function: Function,
    state: smt.ExprRef,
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


def block_cases(
    program: Program,
    function: Function,
    claim: smt.BoolRef | Callable[[Block], smt.BoolRef],
    before: smt.ExprRef,
    event: smt.ExprRef,
    after: smt.ExprRef,
    by: Callable[[Block], list[kd.Proof]],
    timeout: int = 5000,
) -> list[kd.Proof]:
    """Prove ``claim`` separately at each block of ``function``.

    Each case assumes the active frame is at that block and uses ``step_at``
    together with ``by(block)``. ``claim`` may depend on the block, so that
    a case assumes only the facts at its own PC; small contexts are much
    faster. Two more cases cover ``RETURNED_PC`` and ``STOPPED_PC``, which
    have no step. Pass the results to ``auto``, together with the facts that
    restrict which PCs are possible.
    """
    frame = program.State.frame(before)
    cases = [
        step_at(program, function, None, pc)(before, event, after)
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
                    by=[step_at(program, function, block)(before, event, after)]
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
    s, t = smt.Consts("before after", frame.domain(0))
    e = smt.Int("event")
    return kd.prove(
        smt.ForAll(
            [s, e, t],
            smt.Implies(
                block.step(s, e, t),
                smt.And(recognizer(frame(s)), pc(frame(s)) == block.pc),
            ),
        ),
        unfold=[block.step],
    )


@dataclass(frozen=True)
class PCInvariant:
    """A proved per-PC invariant, from :func:`prove_invariant`.

    ``reachable`` proves ``forall s, reach(start, s) -> invariant(s)``;
    ``step`` proves ``forall s e t, invariant(s) /\\ step(s, e, t) ->
    (requires -> not e > 0) /\\ invariant(t)``, the shape
    ``discharge_call_safety`` takes. ``at[name, pc]`` is the opaque
    definition of the facts at that PC.
    """

    invariant: Callable[[smt.ExprRef], smt.BoolRef]
    reachable: kd.Proof
    step: kd.Proof
    at: dict[tuple[str, int], smt.FuncDeclRef]


def prove_invariant(
    program: Program,
    start: smt.ExprRef,
    requires: smt.BoolRef,
    facts: dict[str, Callable[[smt.ExprRef], dict[int, smt.BoolRef]]],
    contexts: dict[str, Callable[[smt.ExprRef], smt.BoolRef]],
    hints: Callable[..., list[kd.Proof]] = lambda f, b, s, e, t: [],
    timeout: int = 5000,
    safety_hints: Callable[..., list[kd.Proof]] | None = None,
) -> PCInvariant:
    """Prove that every state reachable from ``start`` satisfies per-PC facts.

    ``facts[name](state)`` gives the facts at each PC of that function; a PC
    it leaves out cannot be reached, except ``RETURNED_PC`` and
    ``STOPPED_PC``, which default to ``True``. ``contexts[name](call_stack)``
    describes the call stack while that function is active. Under
    ``requires``, every block is proved not to fail and to keep the
    invariant, each in its own small z3 call that assumes only the facts at
    its PC. The facts and contexts are opaque definitions, unfolded only at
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
    at = {
        (name, pc): kd.define(f"{State}.{name}.at{pc}.{n}", [state], fact)
        for name in names
        for pc, fact in facts[name](state).items()
    }
    context = {
        name: kd.define(f"{State}.{name}.context.{n}", [calls], contexts[name](calls))
        for name in names
    }

    def holds(name, s):
        f = program.functions[name]
        assertions: dict[int, smt.BoolRef | bool] = {
            RETURNED_PC: True,
            STOPPED_PC: True,
        }
        assertions |= {pc: d(s) for (g, pc), d in at.items() if g == name}
        return smt.And(
            context[name](stack(s)), pc_assertions(program, f, s, assertions)
        )

    def invariant(s):
        return smt.Implies(requires, smt.Or(*(holds(name, s) for name in names)))

    def targets(f, block):
        """Where the block can go: (function name, PC) pairs."""
        if block.callee is not None:
            return [(block.callee, program.functions[block.callee].entry_pc)]
        out = [(f.name, pc) for pc in block.successors]
        if block.instructions and block.instructions[-1].type == "END_FUNCTION":
            out.append((f.name, RETURNED_PC))
            out += [
                (g.name, pc)
                for g in program.functions.values()
                if g.name in facts
                for call in g.blocks.values()
                if call.callee == f.name
                for pc in call.successors
            ]
        return out

    s, t = smt.Consts("before after", State)
    e = smt.Int("event")
    preserve = kd.Lemma(
        smt.ForAll(
            [s, e, t],
            smt.Implies(
                smt.And(invariant(s), program.step(s, e, t)),
                smt.And(smt.Implies(requires, smt.Not(e > 0)), invariant(t)),
            ),
        )
    )
    s, e, t = preserve.fixes()
    memory = memory_lemmas(program)
    cases = []
    for name in names:
        f = program.functions[name]

        def here(b, f=f):
            return smt.And(at[f.name, b.pc](s), context[f.name](stack(s)))

        def own(b, f=f, extra=hints):
            facts_here = [at[f.name, b.pc].defn(s), context[f.name].defn(stack(s))]
            return [b.step.defn(s, e, t), *facts_here, *memory, *extra(f, b, s, e, t)]

        def own_safe(b, f=f):
            return own(b, f, hints if safety_hints is None else safety_hints)

        def where(b, f=f):
            out = []
            for g, pc in targets(f, b):
                out.append(context[g].defn(stack(t)))
                if (g, pc) in at:
                    out.append(at[g, pc].defn(t))
            return own(b) + out

        safe = lambda b, here=here: smt.Implies(  # noqa: E731
            smt.And(here(b), requires, program.step(s, e, t)), smt.Not(e > 0)
        )
        keeps = lambda b, here=here: smt.Implies(  # noqa: E731
            smt.And(here(b), program.step(s, e, t)), invariant(t)
        )
        cases += block_cases(program, f, safe, s, e, t, own_safe, timeout)
        cases += block_cases(program, f, keeps, s, e, t, where, timeout)
    preserve.auto(by=cases, timeout=timeout)
    step = preserve.qed()
    # The start state is some function's entry.
    (first,) = [
        f
        for f in program.functions.values()
        if f.name in facts
        if smt.simplify(frame(start)).decl() == f.constructor
    ]
    initial = kd.prove(
        invariant(start),
        by=[
            at[first.name, first.entry_pc].defn(start),
            context[first.name].defn(stack(start)),
        ],
        timeout=timeout,
    )
    reachable = reachable_invariant(program, start, invariant, initial, step)
    return PCInvariant(invariant, reachable, step, at)


_invariants = count()


def reachable_invariant(
    program: Program,
    start: smt.ExprRef,
    invariant: Callable[[smt.ExprRef], smt.BoolRef],
    initial: kd.Proof,
    preserves: kd.Proof,
) -> kd.Proof:
    """Lift an inductive invariant to every state reachable from ``start``.

    Supply proofs of ``invariant(start)`` and of preservation, quantified as
    ``forall before, event, after``. Preservation can include a stronger
    postcondition, such as a constraint on the event.
    """
    from kdrag.theories.int import induct_nat

    # Induct on an opaque copy of the invariant, so that the cost of the
    # induction does not grow with the invariant.
    state, after = smt.Consts("state after", program.State)
    e = smt.Int("event")
    full = invariant
    opaque = kd.define(
        f"{program.State}.invariant{next(_invariants)}", [state], full(state)
    )
    initial = kd.prove(opaque(start), by=[initial, opaque.defn(start)])
    preserves = kd.prove(
        smt.ForAll(
            [state, e, after],
            smt.Implies(
                smt.And(opaque(state), program.step(state, e, after)), opaque(after)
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
                smt.And(program.trace(trace), trace[0] == start),
                invariant(trace[smt.Length(trace) - 1]),
            ),
        )
    )
    trace = last.fix()
    assert isinstance(trace, smt.SeqRef)
    length = smt.Length(trace)
    prefix = smt.And(program.trace(trace), trace[0] == start)

    def at(i):
        return smt.Implies(smt.And(prefix, i < length), invariant(trace[i]))

    # Induct on the index into the trace.
    base = kd.prove(at(smt.IntVal(0)), by=initial)
    induction = induct_nat(length - 1, at)
    advance = kd.Lemma(induction.thm.arg(0).arg(1))
    i = advance.fix()
    exists_edge = smt.Exists([e], program.step(trace[i], e, trace[i + 1]))
    adjacent = kd.prove(
        smt.Implies(smt.And(program.trace(trace), i >= 0, i + 1 < length), exists_edge),
        unfold=[program.trace],
    )
    advance.intros()
    event, _ = advance.obtain(exists_edge, by=[adjacent])
    assert isinstance(event, smt.ExprRef)
    advance.auto(by=[preserves(trace[i], event, trace[i + 1])])
    nonempty = kd.prove(
        smt.Implies(program.trace(trace), length > 0), unfold=[program.trace]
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
