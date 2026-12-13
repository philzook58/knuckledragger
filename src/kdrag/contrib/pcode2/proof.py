"""Prove ``Program.never_fails`` from facts at each block (Floyd's inductive assertions).

``prove_never_fails`` takes one fact per block, relating the initial state
``initial`` to the current ``state``, as one writes assertions on a listing.
Every block gets small z3 calls that assume only its own fact: it does not
fault, and the state after it satisfies the fact at the next block, or the
postcondition at the exit. Induction on the number of steps then gives
``never_fails``.
"""

from collections.abc import Callable, Mapping
from itertools import count
import re
from typing import NamedTuple

import kdrag as kd
from kdrag import smt
from kdrag.tactics import Fun

from . import Block, Ensures, Exit, Fact, Program, Requires, StateRef, memory

type Hints = Callable[[Block, StateRef, StateRef], list[kd.Proof]]
"""``hints(block, initial, state)``: lemma instances for ``block`` at ``state``."""

_specs = count()


def _by(goal: smt.BoolRef, *pfs: kd.Proof, timeout: int) -> kd.Proof:
    """``goal.by(*pfs)``; if that fails, again with read-over-write lemmas.

    The quantified memory lemmas are what stack and buffer reasoning needs,
    but they slow down queries that do not.
    """
    try:  # the kernel's prove: no diagnostics on this expected failure
        return kd.kernel.prove(goal, by=list(pfs), timeout=min(timeout, 300))
    except Exception:  # a countermodel or a timeout: retry with the lemmas
        extra = memory.lemmas(goal, *(pf.thm for pf in pfs))
        if not extra:
            raise
        return kd.prove(goal, by=[*pfs, *extra], timeout=timeout)


def _unfolding(block: Block, state: StateRef) -> list[kd.Proof]:
    """Instances of the definitions that ``block.exec(s)`` and ``block.fault(s)`` unfold to."""
    pfs, current = [], state
    if len(block.instructions) > 1:
        pfs.append(block.exec.defn(state))
        if block.fault is not None:
            pfs.append(block.fault.defn(state))
    for insn in block.instructions:
        pfs.append(insn.exec.defn(current))
        if insn.fault is not None:
            pfs.append(insn.fault.defn(current))
        current = insn.exec(current)
    return pfs


class Counterexample(NamedTuple):
    """A violation ``bmc`` found: the number of blocks run and both states' registers."""

    steps: int
    initial: dict[str, int]
    final: dict[str, int]


def bmc(
    program: Program,
    requires: Requires,
    ensures: Ensures,
    exit: Exit,
    steps: int,
    facts: Mapping[int | str, Fact] = {},
) -> Counterexample | None:
    """Look for a violation of ``never_fails``, or of a fact, within ``steps`` blocks.

    Bounded model checking first is cheap, and catches wrong specifications
    and invariants before a proof attempt: pass the cut facts in ``facts``.
    Paths are split on the block they reach, as in a symbolic executor, so
    each query is small.
    """
    pc = program.pc
    initial = smt.Const("s0", program.State)
    cuts = {program.address(addr): f for addr, f in facts.items()}
    axioms = {}  # definitions that are not the program's, like a recursive spec

    def ground(expr):
        """Unfold the reflected definitions, and simplify."""
        while True:
            decls = kd.utils.defined_decls(expr)
            ours = [decl for decl in decls if _reflected(program, decl)]
            axioms.update(
                (decl, kd.kernel.defns[decl].ax.thm)
                for decl in decls
                if decl not in ours
            )
            if not ours:
                return smt.simplify(expr)
            expr = kd.rewrite.unfold(expr, ours)

    def sat(*constraints):
        # A fresh solver per query: incremental z3 is much slower on bit vectors.
        solver = smt.Solver()
        solver.add(*(ground(c) for c in constraints), *axioms.values())
        return solver.model() if solver.check() == smt.sat else None

    def halts_badly(path, state):
        bad = smt.Not(smt.And(pc(state) == exit(initial), ensures(initial, state)))
        return sat(path, smt.Not(program.at_block(pc(state))), bad)

    pre = smt.And(requires(initial), smt.Not(program.at_block(exit(initial))))
    todo = [
        (0, smt.And(pre, pc(initial) == addr), addr, initial) for addr in program.blocks
    ]
    found = [(0, m, initial) for m in [halts_badly(pre, initial)] if m is not None]
    while todo and not found:
        i, path, addr, state = todo.pop()
        if sat(path) is None:
            continue
        block = program.blocks[addr]
        checks = [smt.Not(cuts[addr](initial, state))] if addr in cuts else []
        if block.fault is not None:  # a fault halts at a block, never at the exit
            checks.append(block.fault(state))
        model = sat(path, smt.Or(*checks)) if checks else None
        if model is None and i < steps:
            if block.fault is not None:
                path = smt.And(path, smt.Not(block.fault(state)))
            after = ground(block.exec(state))
            model = halts_badly(path, after)
            heads = program.blocks if block.indirect else block.successors
            todo += [
                (i + 1, smt.And(path, pc(after) == head), head, after)
                for head in heads
                if head in program.blocks
            ]
            state = after
            i += 1
        if model is not None:
            found.append((i, model, state))
    if not found:
        return None
    i, model, state = found[0]
    return Counterexample(
        i, _registers(program, model, initial), _registers(program, model, state)
    )


_MEMORY = re.compile(r"(load|store)\d+(be)?|popcount|lzcount")


def _reflected(program: Program, decl: smt.FuncDeclRef) -> bool:
    name = decl.name()
    return name.startswith(program.name + ".") or bool(_MEMORY.fullmatch(name))


def _registers(program: Program, model, state) -> dict[str, int]:
    values = {
        n: model.eval(f(state), model_completion=True)
        for n, f in program.registers.items()
    }
    return {n: v.as_long() for n, v in values.items()}


def _after_state(block: Block, state: StateRef) -> tuple[StateRef, kd.Proof]:
    """The state after ``block`` at ``state``, simplified, and ``|= block.exec(state) == it``.

    Later queries then mention a short term instead of nested block
    applications that each have to be unfolded again.
    """
    ours = {block.exec.get_id(), *(i.exec.get_id() for i in block.instructions)}
    expr = block.exec(state)
    pf = kd.prove(smt.Eq(expr, expr))
    while True:  # unfold by kernel rules, no solver
        decls = [decl for decl in kd.utils.defined_decls(expr) if decl.get_id() in ours]
        if not decls:
            break
        trace: list[kd.Proof] = []
        expr = kd.rewrite.unfold(expr, decls, trace=trace)
        pf = kd.kernel.trans(pf, trace[0])
    simplified = smt.simplify(expr)
    return simplified, kd.kernel.trans(pf, kd.prove(smt.Eq(expr, simplified)))


def run_invariant(
    program: Program,
    precondition: smt.FuncDeclRef,
    invariant: smt.FuncDeclRef,
    base_case: kd.Proof,
    step_case: kd.Proof,
) -> kd.Proof:
    """``∀ initial n, pre(initial) → inv(initial, run(n, initial))``, by induction on ``n``.

    ``base_case`` is ``∀ initial, pre(initial) → inv(initial, initial)``, and
    ``step_case`` is ``∀ initial state, pre(initial) → inv(initial, state) →
    inv(initial, next(state))``.
    """
    run = program.run
    initial, n, m = smt.Const("s0", program.State), smt.Int("n"), smt.Int("m")

    def induction(initial, n, goal):
        def holds(m):
            return smt.Implies(
                precondition(initial), invariant(initial, run(m, initial))
            )

        # run(m, initial) is initial for m ≤ 0, and next(run(m - 1, initial)) above.
        base = holds(smt.IntVal(0)).by(run.defn(0, initial), base_case(initial))
        down = smt.ForAll([m], m <= 0, holds(m), holds(m - 1)).fun(
            lambda m, goal: goal.by(run.defn(m - 1, initial), base_case(initial))
        )
        up = smt.ForAll([m], m >= 0, holds(m), holds(m + 1)).fun(
            lambda m, goal: goal.by(
                run.defn(m + 1, initial), step_case(initial, run(m, initial))
            )
        )
        return goal.by(kd.notation.induct_int(n, holds), base, down, up)

    return smt.ForAll(
        [initial, n], precondition(initial), invariant(initial, run(n, initial))
    ).fun(induction)


def _unwritten_fields_equal(
    program: Program, initial: StateRef, state: StateRef
) -> smt.BoolRef:
    """The fields no reflected instruction writes are as in ``initial``."""
    written = set().union(*(i.writes for i in program.instructions.values()))
    fields = {**program.registers, "mem": program.mem}
    return smt.And(
        *(f(state) == f(initial) for n, f in fields.items() if n not in written)
    )


def _conjuncts(e: smt.BoolRef | bool) -> list[smt.BoolRef]:
    """The conjuncts of nested ``And``s."""
    if isinstance(e, bool):
        return [smt.BoolVal(e)]
    return [c for x in e.children() for c in _conjuncts(x)] if smt.is_and(e) else [e]


def _successors_first(program: Program, cuts, next_heads) -> list[int]:
    """Blocks without a cut, each after its successors. Every loop must be cut."""
    order, state = [], {}  # state: 1 on the DFS stack, 2 finished

    def visit(addr, path):
        if addr in cuts or state.get(addr) == 2:
            return
        if state.get(addr) == 1:
            loop = path[path.index(addr) :]
            raise ValueError(
                f"the loop through {[hex(x) for x in loop]} has no cut; "
                "give a fact for one of these blocks"
            )
        state[addr] = 1
        for head in next_heads(program.blocks[addr]):
            visit(head, path + [head])
        state[addr] = 2
        order.append(addr)

    for addr in program.blocks:
        visit(addr, [addr])
    return order


def prove_never_fails(
    program: Program,
    requires: Requires,
    ensures: Ensures,
    exit: Exit,
    facts: Mapping[int | str, Fact],
    hints: Hints = lambda block, initial, state: [],
    timeout: int = 5000,
) -> kd.Proof:
    """Prove ``program.never_fails(requires, ensures, exit)`` from facts at cut blocks.

    ``facts[addr](initial, state)`` holds whenever execution from ``initial``
    is at the block at ``addr`` (an address or a label). The facts are
    cuts, like asm_verify's ``kd_cut``: every loop needs one on at least one
    of its blocks. Each other block gets its weakest precondition, the
    definition ``wp_<addr>``, computed over the acyclic graph between cuts.

    Each block then gets small z3 calls: it does not fault, and the state
    after it satisfies the fact or precondition at its successor, or
    ``ensures`` at ``exit(initial)``. At a cut, this unfolds the preconditions
    down to the next cuts, one call per trace fragment bundle.
    ``hints(block, initial, state)`` supplies lemma instances for ``block``.
    """
    cuts = {program.address(addr): f for addr, f in facts.items()}
    unknown = set(cuts) - set(program.blocks)
    if unknown:
        raise KeyError(f"no block at {sorted(map(hex, unknown))}")
    serial = next(_specs)
    calls = any(i.call for i in program.instructions.values())
    name = f"{program.name}.spec{serial}"
    State, pc = program.State, program.pc
    initial, state, after = smt.Consts("s0 s t", State)

    def outside(initial, after):
        return smt.Implies(
            smt.Not(program.at_block(pc(after))),
            smt.And(pc(after) == exit(initial), ensures(initial, after)),
        )

    def next_heads(block):
        """Blocks that can follow ``block``. A computed jump may reach any cut."""
        heads = [addr for addr in block.successors if addr in program.blocks]
        if block.indirect:
            heads += [c for c in cuts if c not in heads]
        return list(dict.fromkeys(heads))

    # A fact also says that the fields no instruction writes are unchanged.
    def full(addr, initial, state):
        return smt.And(
            _unwritten_fields_equal(program, initial, state), cuts[addr](initial, state)
        )

    fact = {
        addr: kd.define(
            f"{name}.fact_{addr:x}", [initial, state], full(addr, initial, state)
        )
        for addr in cuts
    }
    for addr in _successors_first(program, cuts, next_heads):
        block = program.blocks[addr]
        next_state = block.exec(state)
        heads = next_heads(block)
        others = [head for head in program.blocks if head not in heads]
        body = smt.And(
            *([smt.Not(block.fault(state))] if block.fault is not None else []),
            *(
                smt.Implies(pc(next_state) == head, fact[head](initial, next_state))
                for head in heads
            ),
            *(
                [smt.Not(smt.Or(*(pc(next_state) == head for head in others)))]
                if block.indirect and others
                else []
            ),
            outside(initial, next_state),
        )
        fact[addr] = kd.define(f"{name}.wp_{addr:x}", [initial, state], body)

    precondition = kd.define(
        f"{name}.pre",
        [initial],
        smt.And(requires(initial), smt.Not(program.at_block(exit(initial)))),
    )
    invariant = kd.define(
        f"{name}.inv",
        [initial, state],
        smt.And(
            *(
                smt.Implies(pc(state) == addr, fact[addr](initial, state))
                for addr in program.blocks
            ),
            outside(initial, state),
        ),
    )

    def establish(addr, initial, state, hyps, pfs):
        """``|= hyps → fact[addr](initial, state)``, one small z3 call per trace fragment.

        ``pfs`` unfold the blocks on the path so far. At a cut this is the
        fragment's query; elsewhere the precondition is proved part by part.
        """
        goal = smt.Implies(smt.And(*hyps), fact[addr](initial, state))
        if addr in cuts:  # one query per conjunct of the fact
            conjuncts = [
                _unwritten_fields_equal(program, initial, state),
                *_conjuncts(cuts[addr](initial, state)),
            ]
            parts = [
                _by(smt.Implies(smt.And(*hyps), c), *pfs, timeout=timeout)
                for c in conjuncts
            ]
            return kd.prove(
                goal, by=[fact[addr].defn(initial, state), *parts], timeout=timeout
            )
        block = program.blocks[addr]
        pfs = pfs + hints(block, initial, state)
        return kd.prove(
            goal,
            by=[
                fact[addr].defn(initial, state),
                *after_block(block, initial, state, hyps, pfs),
            ],
            timeout=timeout,
        )

    def after_block(block, initial, state, hyps, pfs):
        """What holds after ``block`` under ``hyps``: no fault, then each successor."""
        parts, runs = [], list(hyps)
        if block.fault is not None:
            fault = smt.Implies(smt.And(*hyps), smt.Not(block.fault(state)))
            parts.append(_by(fault, *pfs, *_unfolding(block, state), timeout=timeout))
            runs.append(smt.Not(block.fault(state)))
        after, eq = _after_state(block, state)
        parts.append(eq)
        pfs = pfs + [eq]
        if block.indirect and not calls:  # a return: prove where it goes once
            returns = smt.Implies(smt.And(*runs), pc(after) == exit(initial))
            lemmas = memory.lemmas(returns, *(pf.thm for pf in pfs))
            try:
                pfs.append(kd.kernel.prove(returns, by=pfs + lemmas, timeout=1000))
            except Exception:
                pass  # a computed jump inside the code; check each target
        heads = next_heads(block)
        for head in heads:
            parts.append(
                establish(head, initial, after, runs + [pc(after) == head], pfs)
            )
        left = smt.Not(program.at_block(pc(after)))
        if not block.indirect and set(block.successors) <= set(program.blocks):
            goals = [smt.Not(left)]  # a direct jump stays in the code
        else:  # leaving the code: one query per conjunct of the postcondition
            others = [head for head in program.blocks if head not in heads]
            done = _conjuncts(
                smt.And(pc(after) == exit(initial), ensures(initial, after))
            )
            goals = [pc(after) != head for head in others] + [
                smt.Implies(left, c) for c in done
            ]
        parts += [
            _by(smt.Implies(smt.And(*runs), g), *pfs, timeout=timeout) for g in goals
        ]
        return parts

    def no_fault(block):
        return lambda initial, state, goal: _by(
            goal,
            precondition.defn(initial),
            fact[block.address].defn(initial, state),
            *_unfolding(block, state),
            *hints(block, initial, state),
            timeout=timeout,
        )

    def keeps_invariant(block):
        def proof(initial, state, goal):
            addr, next_state = block.address, block.exec(state)
            here = [
                precondition(initial),
                pc(state) == addr,
                fact[addr](initial, state),
            ]
            pfs = [
                precondition.defn(initial),
                fact[addr].defn(initial, state),
                *hints(block, initial, state),
            ]
            if addr in cuts:  # one query per fragment to the next cuts
                parts = after_block(block, initial, state, here, pfs)
                return kd.prove(
                    goal,
                    by=[invariant.defn(initial, next_state), *parts],
                    timeout=timeout,
                )
            # the precondition already states it, folded
            return _by(
                goal,
                invariant.defn(initial, next_state),
                *pfs,
                *_unfolding(block, state),
                timeout=timeout,
            )

        return proof

    # Small z3 calls per block, each assuming only that block's fact.
    safe, keeps = {}, {}
    for addr, block in program.blocks.items():
        here = smt.And(
            precondition(initial), pc(state) == addr, fact[addr](initial, state)
        )
        if block.fault is None:
            runs = here
        else:
            safe[addr] = smt.ForAll(
                [initial, state], smt.Implies(here, smt.Not(block.fault(state)))
            ).fun(no_fault(block))
            runs = smt.And(here, smt.Not(block.fault(state)))
        keeps[addr] = smt.ForAll(
            [initial, state], smt.Implies(runs, invariant(initial, block.exec(state)))
        ).fun(keeps_invariant(block))

    # The initial state is at some block: establish its fact or precondition.
    def starts_at(addr):
        return lambda initial, goal: establish(
            addr,
            initial,
            initial,
            [precondition(initial), pc(initial) == addr],
            [precondition.defn(initial)],
        )

    starts = [
        smt.ForAll(
            [initial],
            smt.Implies(
                smt.And(precondition(initial), pc(initial) == addr),
                fact[addr](initial, initial),
            ),
        ).fun(starts_at(addr))
        for addr in program.blocks
    ]
    base = smt.ForAll(
        [initial], precondition(initial), invariant(initial, initial)
    ).fun(
        lambda initial, goal: goal.by(
            precondition.defn(initial),
            invariant.defn(initial, initial),
            *(pf(initial) for pf in starts),
            timeout=timeout,
        )
    )
    step = smt.ForAll(
        [initial, state],
        precondition(initial),
        invariant(initial, state),
        invariant(initial, program.next(state)),
    ).fun(
        lambda initial, state, goal: goal.by(
            program.next.defn(state),
            invariant.defn(initial, state),
            *(pf(initial, state) for pf in keeps.values()),
            timeout=timeout,
        )
    )
    reached = run_invariant(program, precondition, invariant, base, step)

    # A halted state is outside the blocks: the facts there rule out faults.
    def halted_states(initial, goal):
        n, after = smt.Int("n"), smt.Const("t", State)
        done = smt.ForAll(
            [n, after],
            precondition(initial),
            after == program.run(n, initial),
            program.halted(after),
            smt.And(pc(after) == exit(initial), ensures(initial, after)),
        ).fun(
            lambda n, after, goal: goal.by(
                reached(initial, n),
                invariant.defn(initial, after),
                program.halted.defn(after),
                *(pf(initial, after) for pf in safe.values()),
                timeout=timeout,
            )
        )
        return goal.by(
            done,
            precondition.defn(initial),
            program.in_code.defn(exit(initial)),
            timeout=timeout,
        )

    return Fun(program.never_fails(requires, ensures, exit), halted_states)
