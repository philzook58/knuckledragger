"""Proof lemmas for the reflected block and finite-trace definitions."""

from collections.abc import Callable
from typing import cast

import kdrag as kd
from kdrag import smt
from kdrag.tactics import ProofState

from . import Block, CFunction, Program, _suspended_pc


def suspended_caller(
    program: Program, caller: CFunction, call: Block, state: smt.ExprRef
) -> tuple[smt.ExprRef, smt.BoolRef]:
    """Return the top saved frame and the guard identifying its call site."""
    stack = program.State.callers(state)
    depth = smt.Length(stack)
    frame = stack[depth - 1]
    return frame, smt.And(
        depth > 0, caller.recognizer(frame), caller.pc(frame) == _suspended_pc(call.pc)
    )


def discharge_call_safety(
    program: Program, goal: ProofState, reachable: kd.Proof, preserves: kd.Proof
) -> None:
    """Discharge the safety clauses of an opened ``safe_call`` goal.

    Open the input quantifiers and introduce the precondition first.
    The preservation proof must exclude nonzero events under that
    precondition and the reachable invariant. Leaves the return goal open.
    """
    goal.split()
    for prop in (program.no_bad, program.within_capacity):
        goal.unfold(prop)
        goal.intro()
        witnesses, _ = goal.obtain(-1)
        before, *event, after = cast(list[smt.ExprRef], witnesses)
        label = event[0] if event else -1
        goal.auto(by=[reachable(before), preserves(before, label, after)])


def block_dispatch(program: Program, function: CFunction, block: Block) -> kd.Proof:
    """Under the frame and PC guard, ``step`` is this block's relation.

    Instantiate the returned proof with before, event, and after.
    """
    s, t = smt.Consts("before after", program.State)
    e = smt.Int("event")
    frame = program.State.active(s)
    goal = kd.Lemma(
        smt.ForAll(
            [s, e, t],
            smt.Implies(
                smt.And(function.recognizer(frame), function.pc(frame) == block.pc),
                program.step(s, e, t) == block.relation(s, e, t),
            ),
        )
    )
    s, e, t = goal.fixes()
    goal.auto(
        by=[
            program.step.defn(s, e, t),
            *(b.relation.defn(s, e, t) for b in program.blocks_by_pc.values()),
        ],
        timeout=5000,
    )
    return goal.qed()


def reachable_invariant(
    program: Program,
    start: smt.ExprRef,
    invariant: Callable[[smt.ExprRef], smt.BoolRef],
    initial: kd.Proof,
    preserves: kd.Proof,
) -> kd.Proof:
    """Lift a checked invariant to every state reachable from ``start``.

    Supply proofs of ``invariant(start)`` and of preservation, quantified as
    ``forall before, event, after``. Preservation can include a stronger
    postcondition, such as a constraint on the event.
    """
    from kdrag.theories.int import induct_nat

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

    base = kd.prove(at(smt.IntVal(0)), by=initial)
    induction = induct_nat(length - 1, at)
    advance = kd.Lemma(induction.thm.arg(0).arg(1))
    i = advance.fix()
    e = smt.Int("event")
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

    state = smt.Const("state", program.State)
    conclusion = kd.Lemma(
        smt.ForAll([state], smt.Implies(program.reach(start, state), invariant(state)))
    )
    conclusion.fix()
    conclusion.intro()
    conclusion.unfold(program.reach, at=0)
    witness, _ = conclusion.obtain(0)
    assert isinstance(witness, smt.SeqRef)
    conclusion.auto(by=[last_pf(witness)])
    return conclusion.qed()
