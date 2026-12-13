"""Prove ``Program.never_fails`` from facts at each block (Floyd's inductive assertions).

``prove_never_fails`` takes one fact per block, relating the initial state
``s0`` to the current state ``s``, as one writes assertions on a listing.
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


def _unfolding(block: Block, s: StateRef) -> list[kd.Proof]:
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
    s0 = smt.Const("s0", program.State)
    cuts = {program.address(a): f for a, f in facts.items()}
    axioms = {}  # definitions that are not the program's, like a recursive spec

    def ground(e):
        """Unfold the reflected definitions, and simplify."""
        while True:
            decls = kd.utils.defined_decls(e)
            ours = [d for d in decls if _reflected(program, d)]
            axioms.update(
                (d, kd.kernel.defns[d].ax.thm) for d in decls if d not in ours
            )
            if not ours:
                return smt.simplify(e)
            e = kd.rewrite.unfold(e, ours)

    def sat(*constraints):
        # A fresh solver per query: incremental z3 is much slower on bit vectors.
        solver = smt.Solver()
        solver.add(*(ground(c) for c in constraints), *axioms.values())
        return solver.model() if solver.check() == smt.sat else None

    def halts_badly(path, s):
        bad = smt.Not(smt.And(pc(s) == exit(s0), ensures(s0, s)))
        return sat(path, smt.Not(program.at_block(pc(s))), bad)

    pre = smt.And(requires(s0), smt.Not(program.at_block(exit(s0))))
    todo = [(0, smt.And(pre, pc(s0) == a), a, s0) for a in program.blocks]
    found = [(0, m, s0) for m in [halts_badly(pre, s0)] if m is not None]
    while todo and not found:
        i, path, a, s = todo.pop()
        if sat(path) is None:
            continue
        block = program.blocks[a]
        checks = [smt.Not(cuts[a](s0, s))] if a in cuts else []
        if block.fault is not None:  # a fault halts at a block, never at the exit
            checks.append(block.fault(s))
        model = sat(path, smt.Or(*checks)) if checks else None
        if model is None and i < steps:
            if block.fault is not None:
                path = smt.And(path, smt.Not(block.fault(s)))
            t = ground(block.exec(s))
            model = halts_badly(path, t)
            heads = program.blocks if block.indirect else block.successors
            todo += [
                (i + 1, smt.And(path, pc(t) == h), h, t)
                for h in heads
                if h in program.blocks
            ]
            s = t
            i += 1
        if model is not None:
            found.append((i, model, s))
    if not found:
        return None
    i, model, s = found[0]
    return Counterexample(
        i, _registers(program, model, s0), _registers(program, model, s)
    )


_MEMORY = re.compile(r"(load|store)\d+(be)?|popcount|lzcount")


def _reflected(program: Program, decl: smt.FuncDeclRef) -> bool:
    name = decl.name()
    return name.startswith(program.name + ".") or bool(_MEMORY.fullmatch(name))


def _registers(program: Program, model, s) -> dict[str, int]:
    values = {
        n: model.eval(f(s), model_completion=True) for n, f in program.registers.items()
    }
    return {n: v.as_long() for n, v in values.items()}


def _after_state(block: Block, s: StateRef) -> tuple[StateRef, kd.Proof]:
    """The state after ``block`` at ``s``, simplified, and ``|= block.exec(s) == it``.

    Later queries then mention a short term instead of nested block
    applications that each have to be unfolded again.
    """
    ours = {block.exec.get_id(), *(i.exec.get_id() for i in block.instructions)}
    e = block.exec(s)
    pf = kd.prove(smt.Eq(e, e))
    while True:  # unfold by kernel rules, no solver
        decls = [d for d in kd.utils.defined_decls(e) if d.get_id() in ours]
        if not decls:
            break
        trace: list[kd.Proof] = []
        e = kd.rewrite.unfold(e, decls, trace=trace)
        pf = kd.kernel.trans(pf, trace[0])
    t = smt.simplify(e)
    return t, kd.kernel.trans(pf, kd.prove(smt.Eq(e, t)))


def run_invariant(
    program: Program,
    pre: smt.FuncDeclRef,
    inv: smt.FuncDeclRef,
    initial: kd.Proof,
    preserves: kd.Proof,
) -> kd.Proof:
    """``∀ s0 n, pre(s0) → inv(s0, run(n, s0))``, by induction on ``n``.

    ``initial`` is ``∀ s0, pre(s0) → inv(s0, s0)``, and ``preserves`` is
    ``∀ s0 s, pre(s0) → inv(s0, s) → inv(s0, next(s))``.
    """
    run = program.run
    s0, n, m = smt.Const("s0", program.State), smt.Int("n"), smt.Int("m")

    def induction(s0, n, goal):
        def holds(m):
            return smt.Implies(pre(s0), inv(s0, run(m, s0)))

        # run(m, s0) is s0 for m ≤ 0, and next(run(m - 1, s0)) above.
        base = holds(smt.IntVal(0)).by(run.defn(0, s0), initial(s0))
        down = smt.ForAll([m], m <= 0, holds(m), holds(m - 1)).fun(
            lambda m, goal: goal.by(run.defn(m - 1, s0), initial(s0))
        )
        up = smt.ForAll([m], m >= 0, holds(m), holds(m + 1)).fun(
            lambda m, goal: goal.by(run.defn(m + 1, s0), preserves(s0, run(m, s0)))
        )
        return goal.by(kd.notation.induct_int(n, holds), base, down, up)

    return smt.ForAll([s0, n], pre(s0), inv(s0, run(n, s0))).fun(induction)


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

    def visit(a, path):
        if a in cuts or state.get(a) == 2:
            return
        if state.get(a) == 1:
            loop = path[path.index(a) :]
            raise ValueError(
                f"the loop through {[hex(x) for x in loop]} has no cut; "
                "give a fact for one of these blocks"
            )
        state[a] = 1
        for h in next_heads(program.blocks[a]):
            visit(h, path + [h])
        state[a] = 2
        order.append(a)

    for a in program.blocks:
        visit(a, [a])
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

    ``facts[addr](s0, s)`` holds whenever execution from ``s0`` is at the
    block at ``addr`` (an address or a label) in state ``s``. The facts are
    cuts, like asm_verify's ``kd_cut``: every loop needs one on at least one
    of its blocks. Each other block gets its weakest precondition, the
    definition ``wp_<addr>``, computed over the acyclic graph between cuts.

    Each block then gets small z3 calls: it does not fault, and the state
    after it satisfies the fact or precondition at its successor, or
    ``ensures`` at ``exit(s0)``. At a cut, this unfolds the preconditions
    down to the next cuts, one call per trace fragment bundle.
    ``hints(block, s0, s)`` supplies lemma instances for the block at ``s``.
    """
    cuts = {program.address(a): f for a, f in facts.items()}
    unknown = set(cuts) - set(program.blocks)
    if unknown:
        raise KeyError(f"no block at {sorted(map(hex, unknown))}")
    k = next(_specs)
    calls = any(i.call for i in program.instructions.values())
    name = f"{program.name}.spec{k}"
    State, pc = program.State, program.pc
    s0, s, t = smt.Consts("s0 s t", State)

    def outside(s0, t):
        return smt.Implies(
            smt.Not(program.at_block(pc(t))),
            smt.And(pc(t) == exit(s0), ensures(s0, t)),
        )

    def next_heads(block):
        """Blocks that can follow ``block``. A computed jump may reach any cut."""
        heads = [a for a in block.successors if a in program.blocks]
        if block.indirect:
            heads += [c for c in cuts if c not in heads]
        return list(dict.fromkeys(heads))

    # A fact also says that the fields no instruction writes are unchanged.
    def full(a, s0, s):
        return smt.And(_unwritten_fields_equal(program, s0, s), cuts[a](s0, s))

    fact = {a: kd.define(f"{name}.fact_{a:x}", [s0, s], full(a, s0, s)) for a in cuts}
    for a in _successors_first(program, cuts, next_heads):
        block = program.blocks[a]
        nxt = block.exec(s)
        heads = next_heads(block)
        others = [h for h in program.blocks if h not in heads]
        body = smt.And(
            *([smt.Not(block.fault(s))] if block.fault is not None else []),
            *(smt.Implies(pc(nxt) == h, fact[h](s0, nxt)) for h in heads),
            *(
                [smt.Not(smt.Or(*(pc(nxt) == h for h in others)))]
                if block.indirect and others
                else []
            ),
            outside(s0, nxt),
        )
        fact[a] = kd.define(f"{name}.wp_{a:x}", [s0, s], body)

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
            outside(s0, s),
        ),
    )

    def establish(a, s0, s, hyps, pfs):
        """``|= hyps → fact[a](s0, s)``, one small z3 call per trace fragment.

        ``pfs`` unfold the blocks on the path so far. At a cut this is the
        fragment's query; elsewhere the precondition is proved part by part.
        """
        goal = smt.Implies(smt.And(*hyps), fact[a](s0, s))
        if a in cuts:  # one query per conjunct of the fact
            conjuncts = [
                _unwritten_fields_equal(program, s0, s),
                *_conjuncts(cuts[a](s0, s)),
            ]
            parts = [
                _by(smt.Implies(smt.And(*hyps), c), *pfs, timeout=timeout)
                for c in conjuncts
            ]
            return kd.prove(goal, by=[fact[a].defn(s0, s), *parts], timeout=timeout)
        block = program.blocks[a]
        pfs = pfs + hints(block, s0, s)
        return kd.prove(
            goal,
            by=[fact[a].defn(s0, s), *after_block(block, s0, s, hyps, pfs)],
            timeout=timeout,
        )

    def after_block(block, s0, s, hyps, pfs):
        """What holds after ``block`` under ``hyps``: no fault, then each successor."""
        parts, runs = [], list(hyps)
        if block.fault is not None:
            fault = smt.Implies(smt.And(*hyps), smt.Not(block.fault(s)))
            parts.append(_by(fault, *pfs, *_unfolding(block, s), timeout=timeout))
            runs.append(smt.Not(block.fault(s)))
        t, eq = _after_state(block, s)
        parts.append(eq)
        pfs = pfs + [eq]
        if block.indirect and not calls:  # a return: prove where it goes once
            returns = smt.Implies(smt.And(*runs), pc(t) == exit(s0))
            lemmas = memory.lemmas(returns, *(pf.thm for pf in pfs))
            try:
                pfs.append(kd.kernel.prove(returns, by=pfs + lemmas, timeout=1000))
            except Exception:
                pass  # a computed jump inside the code; check each target
        heads = next_heads(block)
        for h in heads:
            parts.append(establish(h, s0, t, runs + [pc(t) == h], pfs))
        left = smt.Not(program.at_block(pc(t)))
        if not block.indirect and set(block.successors) <= set(program.blocks):
            goals = [smt.Not(left)]  # a direct jump stays in the code
        else:  # leaving the code: one query per conjunct of the postcondition
            others = [h for h in program.blocks if h not in heads]
            done = _conjuncts(smt.And(pc(t) == exit(s0), ensures(s0, t)))
            goals = [pc(t) != h for h in others] + [smt.Implies(left, c) for c in done]
        parts += [
            _by(smt.Implies(smt.And(*runs), g), *pfs, timeout=timeout) for g in goals
        ]
        return parts

    def no_fault(block):
        return lambda s0, s, goal: _by(
            goal,
            pre.defn(s0),
            fact[block.address].defn(s0, s),
            *_unfolding(block, s),
            *hints(block, s0, s),
            timeout=timeout,
        )

    def keeps_invariant(block):
        def proof(s0, s, goal):
            a, nxt = block.address, block.exec(s)
            here = [pre(s0), pc(s) == a, fact[a](s0, s)]
            pfs = [pre.defn(s0), fact[a].defn(s0, s), *hints(block, s0, s)]
            if a in cuts:  # one query per fragment to the next cuts
                parts = after_block(block, s0, s, here, pfs)
                return kd.prove(goal, by=[inv.defn(s0, nxt), *parts], timeout=timeout)
            # the precondition already states it, folded
            return _by(
                goal, inv.defn(s0, nxt), *pfs, *_unfolding(block, s), timeout=timeout
            )

        return proof

    # Small z3 calls per block, each assuming only that block's fact.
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

    # The initial state is at some block: establish its fact or precondition.
    def starts_at(a):
        return lambda s0, goal: establish(
            a, s0, s0, [pre(s0), pc(s0) == a], [pre.defn(s0)]
        )

    starts = [
        smt.ForAll(
            [s0], smt.Implies(smt.And(pre(s0), pc(s0) == a), fact[a](s0, s0))
        ).fun(starts_at(a))
        for a in program.blocks
    ]
    initial = smt.ForAll([s0], pre(s0), inv(s0, s0)).fun(
        lambda s0, goal: goal.by(
            pre.defn(s0),
            inv.defn(s0, s0),
            *(pf(s0) for pf in starts),
            timeout=timeout,
        )
    )
    preserves = smt.ForAll([s0, s], pre(s0), inv(s0, s), inv(s0, program.next(s))).fun(
        lambda s0, s, goal: goal.by(
            program.next.defn(s),
            inv.defn(s0, s),
            *(pf(s0, s) for pf in keeps.values()),
            timeout=timeout,
        )
    )
    reached = run_invariant(program, pre, inv, initial, preserves)

    # A halted state is outside the blocks: the facts there rule out faults.
    def halted_states(s0, goal):
        n, t = smt.Int("n"), smt.Const("t", State)
        done = smt.ForAll(
            [n, t],
            pre(s0),
            t == program.run(n, s0),
            program.halted(t),
            smt.And(pc(t) == exit(s0), ensures(s0, t)),
        ).fun(
            lambda n, t, goal: goal.by(
                reached(s0, n),
                inv.defn(s0, t),
                program.halted.defn(t),
                *(pf(s0, t) for pf in safe.values()),
                timeout=timeout,
            )
        )
        return goal.by(
            done, pre.defn(s0), program.in_code.defn(exit(s0)), timeout=timeout
        )

    return Fun(program.never_fails(requires, ensures, exit), halted_states)
