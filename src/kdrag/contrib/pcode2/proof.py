"""Prove ``Program.valid_nf`` from facts at each block (Floyd's inductive assertions).

``prove_valid_nf`` takes one fact per block, relating the initial state
``s0`` to the current state ``s``, as one writes assertions on a listing.
Every block gets small z3 calls that assume only its own fact: it does not
fault, and the state after it satisfies the fact at the next block, or the
postcondition at the exit. A generic induction over traces then gives
``valid_nf``.
"""

from collections.abc import Callable, Mapping
from itertools import count
from typing import cast

import kdrag as kd
from kdrag import smt
from kdrag.tactics import Fun

from . import Block, Program

type Fact = Callable[[smt.ExprRef, smt.ExprRef], smt.BoolRef]

_specs = count()


def unfolding(block: Block, s: smt.ExprRef) -> list[kd.Proof]:
    """Instances of the definitions that ``block.exec(s)`` and ``block.fault(s)`` unfold to."""
    pfs, state = [], s
    if len(block.instructions) > 1:
        pfs.append(block.exec.defn(s))
        if block.fault is not None:
            pfs.append(block.fault.defn(s))
    for insn in block.instructions:
        pfs.append(insn.exec.defn(state))
        if insn.fault is not None:
            pfs.append(insn.fault.defn(state))
        state = insn.exec(state)
    return pfs


def reach_invariant(
    program: Program,
    pre: smt.FuncDeclRef,
    inv: smt.FuncDeclRef,
    initial: kd.Proof,
    preserves: kd.Proof,
) -> kd.Proof:
    """``∀ s0 t, pre(s0) → reach(s0, t) → inv(s0, t)``, by induction along the trace.

    ``initial`` is ``∀ s0, pre(s0) → inv(s0, s0)``, and ``preserves`` is
    ``∀ s0 s t, pre(s0) → inv(s0, s) → step(s, t) → inv(s0, t)``.
    """
    s0, t = smt.Consts("s0 t", program.State)
    l = kd.Lemma(smt.ForAll([s0, t], pre(s0), program.reach(s0, t), inv(s0, t)))
    s0, t = l.fixes()
    l.intros()
    l.unfold(program.reach, at=-1)
    witness, _ = l.obtain(-1)
    states = cast(smt.SeqRef, witness)
    length = smt.Length(states)

    def along(i):
        return smt.Implies(
            smt.And(
                pre(s0),
                program.trace(states),
                states[0] == s0,
                0 <= i,
                i < length,
            ),
            inv(s0, states[i]),
        )

    # Induct on the index into the trace. Negative indices are vacuous.
    n = smt.Int("n")
    adjacent = smt.ForAll(
        [n],
        smt.Implies(
            smt.And(program.trace(states), n >= 0, n + 1 < length),
            program.step(states[n], states[n + 1]),
        ),
    ).by(program.trace.defn(states))
    up = smt.ForAll([n], n >= 0, along(n), along(n + 1)).fun(
        lambda n, goal: goal.by(adjacent(n), preserves(s0, states[n], states[n + 1]))
    )
    down = smt.ForAll([n], n <= 0, along(n), along(n - 1)).by()
    base = along(smt.IntVal(0)).by(initial(s0))
    last = length - 1
    nonempty = smt.Implies(program.trace(states), length > 0).by(
        program.trace.defn(states)
    )
    l.auto(by=[kd.notation.induct_int(last, along), up, down, base, nonempty])
    return l.qed()


def prove_valid_nf(
    program: Program,
    requires: Callable[[smt.ExprRef], smt.BoolRef],
    ensures: Fact,
    exit: Callable[[smt.ExprRef], smt.ExprRef],
    facts: Mapping[int, Fact],
    hints: Callable[[Block, smt.ExprRef, smt.ExprRef], list[kd.Proof]] = (
        lambda block, s0, s: []
    ),
    timeout: int = 5000,
) -> kd.Proof:
    """Prove ``program.valid_nf(requires, ensures, exit)`` from a fact at every block.

    ``facts[addr](s0, s)`` holds whenever execution from ``s0`` is at the
    block at ``addr`` in state ``s``. Each fact becomes an opaque
    definition. For each block, z3 proves, assuming only that block's fact,
    that the block does not fault and that the state after it satisfies
    the fact at its successor, or ``ensures`` at ``exit(s0)``.
    ``hints(block, s0, s)`` supplies lemma instances for the block at ``s``.
    """
    missing = set(program.blocks) - set(facts)
    if missing:
        raise KeyError(f"no fact for the blocks at {sorted(map(hex, missing))}")
    k = next(_specs)
    name = f"{program.name}.spec{k}"
    State, pc = program.State, program.pc
    s0, s, t = smt.Consts("s0 s t", State)

    fact = {
        a: kd.define(f"{name}.fact_{a:x}", [s0, s], facts[a](s0, s))
        for a in program.blocks
    }
    pre = kd.define(
        f"{name}.pre",
        [s0],
        smt.And(requires(s0), smt.Not(program.at_block(exit(s0)))),
    )
    inv = kd.define(
        f"{name}.inv",
        [s0, s],
        smt.And(
            *(smt.Implies(pc(s) == a, fact[a](s0, s)) for a in program.blocks),
            smt.Implies(
                smt.Not(program.at_block(pc(s))),
                smt.And(pc(s) == exit(s0), ensures(s0, s)),
            ),
        ),
    )

    def no_fault(block):
        return lambda s0, s, goal: goal.by(
            pre.defn(s0),
            fact[block.address].defn(s0, s),
            *unfolding(block, s),
            *hints(block, s0, s),
            timeout=timeout,
        )

    def keeps_invariant(block):
        return lambda s0, s, goal: goal.by(
            pre.defn(s0),
            fact[block.address].defn(s0, s),
            inv.defn(s0, block.exec(s)),
            *(f.defn(s0, block.exec(s)) for f in fact.values()),
            *unfolding(block, s),
            *hints(block, s0, s),
            timeout=timeout,
        )

    # Two small z3 calls per block, each assuming only that block's fact.
    safe, keeps = {}, {}
    for a, block in program.blocks.items():
        here = smt.And(pre(s0), pc(s) == a, fact[a](s0, s))
        if block.fault is None:
            runs = here
        else:
            safe[a] = smt.ForAll(
                [s0, s], smt.Implies(here, smt.Not(block.fault(s)))
            ).fun(no_fault(block))
            runs = smt.And(here, smt.Not(block.fault(s)))
        keeps[a] = smt.ForAll([s0, s], smt.Implies(runs, inv(s0, block.exec(s)))).fun(
            keeps_invariant(block)
        )

    initial = smt.ForAll([s0], pre(s0), inv(s0, s0)).fun(
        lambda s0, goal: goal.by(
            pre.defn(s0),
            inv.defn(s0, s0),
            *(f.defn(s0, s0) for f in fact.values()),
            timeout=timeout,
        )
    )
    preserves = smt.ForAll(
        [s0, s, t], pre(s0), inv(s0, s), program.step(s, t), inv(s0, t)
    ).fun(
        lambda s0, s, t, goal: goal.by(
            program.step.defn(s, t),
            inv.defn(s0, s),
            *(pf(s0, s) for pf in keeps.values()),
            timeout=timeout,
        )
    )
    reached = reach_invariant(program, pre, inv, initial, preserves)

    # A halted state is outside the blocks: the facts there rule out faults.
    def halted_states(s0, goal):
        done = smt.ForAll(
            [t],
            pre(s0),
            program.reach(s0, t),
            program.halted(t),
            smt.And(pc(t) == exit(s0), ensures(s0, t)),
        ).fun(
            lambda t, goal: goal.by(
                reached(s0, t),
                inv.defn(s0, t),
                program.halted.defn(t),
                *(pf(s0, t) for pf in safe.values()),
                timeout=timeout,
            )
        )
        return goal.by(done, pre.defn(s0), timeout=timeout)

    return Fun(program.valid_nf(requires, ensures, exit), halted_states)
