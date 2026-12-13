"""Prove ``Program.meets_spec`` from invariants at blocks (Floyd's inductive assertions).

Every block gets an assertion relating the initial state to the current
one: its invariant if one is given, otherwise its weakest precondition
``wp_<addr>`` down to the next invariants. Small z3 calls show that a block
started in its assertion does not fault and ends in the assertion of the
block it reaches, or in ``ensures`` at the exit. Induction on the number of
steps then gives ``meets_spec``. ``bmc`` looks for counterexamples instead.
"""

from collections.abc import Callable, Mapping
from itertools import count
import re
from typing import NamedTuple

import kdrag as kd
from kdrag import smt
from kdrag.tactics import Fun

from . import Block, Ensures, Exit, Invariant, Program, Requires, StateRef, memory

type Hints = Callable[[Block, StateRef, StateRef], list[kd.Proof]]
"""``hints(block, initial, state)``: lemma instances for ``block`` at ``state``."""

_specs = count()


def _by(goal: smt.BoolRef, *pfs: kd.Proof, timeout: int) -> kd.Proof:
    """``goal.by(*pfs)``; if that fails, again with read-over-write lemmas.

    The quantified memory lemmas are what stack and buffer reasoning needs,
    but they slow down queries that do not.
    """
    try:  # the kernel's prove: no diagnostics on this expected failure
        return kd.kernel.prove(goal, by=list(pfs), timeout=min(timeout, 1000))
    except Exception:  # a countermodel or a timeout: retry with the lemmas
        extra = memory.lemmas(goal, *(pf.thm for pf in pfs))
        if not extra:
            raise
        return kd.prove(goal, by=[*pfs, *extra], timeout=timeout)


def _at_block(program: Program, addr: smt.ExprRef) -> smt.BoolRef:
    """``program.in_code(addr)``, unfolded."""
    return smt.Or(*(addr == a for a in program.blocks))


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
                "give an invariant for one of these blocks"
            )
        state[addr] = 1
        for head in next_heads(program.blocks[addr]):
            visit(head, path + [head])
        state[addr] = 2
        order.append(addr)

    for addr in program.blocks:
        visit(addr, [addr])
    return order


def _run_invariant(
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

    def induction(s0, n, goal):  # s0: Fun names the z3 constant after it
        def holds(m):
            return smt.Implies(precondition(s0), invariant(s0, run(m, s0)))

        # run(m, initial) is initial for m ≤ 0, and next(run(m - 1, initial)) above.
        base = holds(smt.IntVal(0)).by(run.defn(0, s0), base_case(s0))
        down = smt.ForAll([m], m <= 0, holds(m), holds(m - 1)).fun(
            lambda m, goal: goal.by(run.defn(m - 1, s0), base_case(s0))
        )
        up = smt.ForAll([m], m >= 0, holds(m), holds(m + 1)).fun(
            lambda m, goal: goal.by(run.defn(m + 1, s0), step_case(s0, run(m, s0)))
        )
        return goal.by(kd.notation.induct_int(n, holds), base, down, up)

    return smt.ForAll(
        [initial, n], precondition(initial), invariant(initial, run(n, initial))
    ).fun(induction)


def prove_meets_spec(
    program: Program,
    requires: Requires,
    ensures: Ensures,
    exit: Exit,
    invariants: Mapping[int | str, Invariant],
    hints: Hints = lambda block, initial, state: [],
    timeout: int = 5000,
) -> kd.Proof:
    """Prove ``program.meets_spec(requires, ensures, exit)`` from invariants at blocks.

    ``invariants[addr](initial_state, state)`` holds whenever execution from
    ``initial_state`` is at the block at ``addr`` (an address or a label).
    They are cuts: every loop needs one on at least one of its blocks. They
    need not say that registers no instruction writes are unchanged.
    ``hints(block, initial_state, state)`` supplies lemma instances for the
    z3 calls about ``block``.
    """
    cuts = {program.address(addr): f for addr, f in invariants.items()}
    unknown = set(cuts) - set(program.blocks)
    if unknown:
        raise KeyError(f"no block at {sorted(map(hex, unknown))}")
    name = f"{program.name}.spec{next(_specs)}"
    pc = program.pc
    calls = any(i.call for i in program.instructions.values())
    initial, state = smt.Consts("s0 s", program.State)

    def next_heads(block: Block) -> list[int]:
        """Blocks that can follow ``block``. A computed jump may reach any cut."""
        heads = [addr for addr in block.successors if addr in program.blocks]
        if block.indirect:
            heads += [c for c in cuts if c not in heads]
        return list(dict.fromkeys(heads))

    def outside(initial: StateRef, state: StateRef) -> smt.BoolRef:
        """Outside the code, ``state`` is at the exit and satisfies ``ensures``."""
        return smt.Implies(
            smt.Not(_at_block(program, pc(state))),
            smt.And(pc(state) == exit(initial), ensures(initial, state)),
        )

    # The assertion at each block. At a cut, its invariant, and the fields no
    # instruction writes are unchanged. Elsewhere, the weakest precondition.
    assertion = {
        addr: kd.define(
            f"{name}.fact_{addr:x}",
            [initial, state],
            smt.And(
                _unwritten_fields_equal(program, initial, state), cut(initial, state)
            ),
        )
        for addr, cut in cuts.items()
    }
    for addr in _successors_first(program, cuts, next_heads):
        block = program.blocks[addr]
        next_state = block.exec(state)
        heads = next_heads(block)
        others = [head for head in program.blocks if head not in heads]
        body = smt.And(
            *([smt.Not(block.fault(state))] if block.fault is not None else []),
            *(
                smt.Implies(
                    pc(next_state) == head, assertion[head](initial, next_state)
                )
                for head in heads
            ),
            *(
                [smt.Not(smt.Or(*(pc(next_state) == head for head in others)))]
                if block.indirect and others
                else []
            ),
            outside(initial, next_state),
        )
        assertion[addr] = kd.define(f"{name}.wp_{addr:x}", [initial, state], body)

    precondition = kd.define(
        f"{name}.pre",
        [initial],
        smt.And(requires(initial), smt.Not(_at_block(program, exit(initial)))),
    )
    invariant = kd.define(
        f"{name}.inv",
        [initial, state],
        smt.And(
            *(
                smt.Implies(pc(state) == addr, assertion[addr](initial, state))
                for addr in program.blocks
            ),
            outside(initial, state),
        ),
    )

    # From a cut, proofs run through the blocks after it down to the next
    # cuts, one small z3 call per trace fragment and per conjunct, instead of
    # one call that unfolds every wp at once.
    def establish(
        addr: int, initial: StateRef, state: StateRef, hyps: list, pfs: list
    ) -> kd.Proof:
        """``|= hyps → assertion[addr](initial, state)``. ``pfs`` unfold the path so far."""
        if addr in cuts:  # one query per conjunct of the invariant
            conjuncts = [
                _unwritten_fields_equal(program, initial, state),
                *_conjuncts(cuts[addr](initial, state)),
            ]
            parts = [
                _by(smt.Implies(smt.And(*hyps), c), *pfs, timeout=timeout)
                for c in conjuncts
            ]
        else:
            block = program.blocks[addr]
            pfs = pfs + hints(block, initial, state)
            parts = after_block(block, initial, state, hyps, pfs)
        goal = smt.Implies(smt.And(*hyps), assertion[addr](initial, state))
        return kd.prove(
            goal, by=[assertion[addr].defn(initial, state), *parts], timeout=timeout
        )

    def after_block(
        block: Block, initial: StateRef, state: StateRef, hyps: list, pfs: list
    ) -> list[kd.Proof]:
        """``wp``'s body for ``block`` under ``hyps``, in parts: no fault, then each successor."""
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
        left = smt.Not(_at_block(program, pc(after)))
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

    # Each block, started in its assertion, does not fault and ends in the
    # invariant. Fun names its z3 constants after a callback's parameters,
    # and z3's search depends on names: the callbacks keep the short s0, s, t.
    safe, keeps = [], []
    for addr, block in program.blocks.items():
        here = smt.And(
            precondition(initial), pc(state) == addr, assertion[addr](initial, state)
        )
        runs = here
        if block.fault is not None:

            def no_fault(s0, s, goal):
                return _by(
                    goal,
                    precondition.defn(s0),
                    assertion[addr].defn(s0, s),
                    *_unfolding(block, s),
                    *hints(block, s0, s),
                    timeout=timeout,
                )

            safe.append(
                smt.ForAll(
                    [initial, state], smt.Implies(here, smt.Not(block.fault(state)))
                ).fun(no_fault)
            )
            runs = smt.And(here, smt.Not(block.fault(state)))

        def keeps_invariant(s0, s, goal):
            pfs = [
                precondition.defn(s0),
                assertion[addr].defn(s0, s),
                *hints(block, s0, s),
            ]
            if addr in cuts:  # one query per fragment to the next cuts
                hyps = [precondition(s0), pc(s) == addr, assertion[addr](s0, s)]
                parts = after_block(block, s0, s, hyps, pfs)
                return kd.prove(
                    goal,
                    by=[invariant.defn(s0, block.exec(s)), *parts],
                    timeout=timeout,
                )
            return _by(  # wp_<addr> states it, folded
                goal,
                invariant.defn(s0, block.exec(s)),
                *pfs,
                *_unfolding(block, s),
                timeout=timeout,
            )

        keeps.append(
            smt.ForAll(
                [initial, state],
                smt.Implies(runs, invariant(initial, block.exec(state))),
            ).fun(keeps_invariant)
        )

    # Induction on the number of steps, from the initial state at some block.
    starts = [
        smt.ForAll(
            [initial],
            smt.Implies(
                smt.And(precondition(initial), pc(initial) == addr),
                assertion[addr](initial, initial),
            ),
        ).fun(
            lambda s0, goal: establish(
                addr,
                s0,
                s0,
                [precondition(s0), pc(s0) == addr],
                [precondition.defn(s0)],
            )
        )
        for addr in program.blocks
    ]
    base = smt.ForAll(
        [initial], precondition(initial), invariant(initial, initial)
    ).fun(
        lambda s0, goal: goal.by(
            precondition.defn(s0),
            invariant.defn(s0, s0),
            *(pf(s0) for pf in starts),
            timeout=timeout,
        )
    )
    step = smt.ForAll(
        [initial, state],
        precondition(initial),
        invariant(initial, state),
        invariant(initial, program.next(state)),
    ).fun(
        lambda s0, s, goal: goal.by(
            program.next.defn(s),
            invariant.defn(s0, s),
            *(pf(s0, s) for pf in keeps),
            timeout=timeout,
        )
    )
    reached = _run_invariant(program, precondition, invariant, base, step)

    # A halted state is outside the blocks: the assertions rule out faults.
    def halted_states(s0, goal):
        n, t = smt.Int("n"), smt.Const("t", program.State)
        done = smt.ForAll(
            [n, t],
            precondition(s0),
            t == program.run(n, s0),
            program.halted(t),
            smt.And(pc(t) == exit(s0), ensures(s0, t)),
        ).fun(
            lambda n, t, goal: goal.by(
                reached(s0, n),
                invariant.defn(s0, t),
                program.halted.defn(t),
                *(pf(s0, t) for pf in safe),
                timeout=timeout,
            )
        )
        return goal.by(
            done,
            precondition.defn(s0),
            program.in_code.defn(exit(s0)),
            timeout=timeout,
        )

    return Fun(program.meets_spec(requires, ensures, exit), halted_states)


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
    invariants: Mapping[int | str, Invariant] = {},
) -> Counterexample | None:
    """Look for a violation of ``meets_spec``, or of an invariant, within ``steps`` blocks.

    Bounded model checking first is cheap, and catches wrong specifications
    and invariants before a proof attempt: pass them in ``invariants``.
    Paths are split on the block they reach, as in a symbolic executor, so
    each query is small.
    """
    pc = program.pc
    initial = smt.Const("s0", program.State)
    cuts = {program.address(addr): f for addr, f in invariants.items()}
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
        return sat(path, smt.Not(_at_block(program, pc(state))), bad)

    pre = smt.And(requires(initial), smt.Not(_at_block(program, exit(initial))))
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


_MEMORY = re.compile(r"(load|store)\d+|popcount|lzcount")


def _reflected(program: Program, decl: smt.FuncDeclRef) -> bool:
    name = decl.name()
    return name.startswith(program.name + ".") or bool(_MEMORY.fullmatch(name))


def _registers(program: Program, model, state) -> dict[str, int]:
    values = {
        n: model.eval(f(state), model_completion=True)
        for n, f in program.registers.items()
    }
    return {n: v.as_long() for n, v in values.items()}
