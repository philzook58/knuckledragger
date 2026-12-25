"""Prove ``Program.meets_spec`` from invariants at blocks (Floyd's inductive assertions).

Every block gets an assertion relating the initial state to the current
one: its invariant if one is given, otherwise its weakest precondition
``wp_<addr>`` down to the next invariants. Small z3 calls show that a block
started in its assertion does not fault and ends in the assertion of the
block it reaches, or in ``ensures`` at the exit. Induction on the number of
steps then gives ``meets_spec``. A call that fails raises ``CheckFailed``,
which names the blocks and the check and shows a countermodel's registers.
``bmc`` looks for counterexamples instead.
"""

from collections.abc import Callable, Mapping
from itertools import count
import re
from typing import NamedTuple

import kdrag as kd
from kdrag import smt
from kdrag.printers.pretty import pretty_expr
from kdrag.tactics import Fun

from . import Block, Ensures, Exit, Invariant, Program, Requires, StateRef, memory

type Hints = Callable[[Block, StateRef, StateRef], list[kd.Proof]]
"""``hints(block, initial, state)``: lemma instances for ``block`` at ``state``."""

_specs = count()


class CheckFailed(kd.kernel.LemmaError):
    """A z3 call of ``prove_meets_spec`` failed. The message names the blocks
    run and the check, and shows a countermodel's registers if z3 found one."""


def _countermodel(error: kd.kernel.SolverFailure) -> smt.ModelRef | None:
    """The model ``kd.kernel.prove`` found, or ``None`` if z3 gave up.

    The kernel raises ``(thm, "Countermodel", model)`` or ``("prove", thm, result, file)``.
    """
    return error.args[2] if len(error.args) == 3 else None


def _failure(
    program: Program,
    what: str,
    shown: smt.BoolRef | None,
    at: StateRef,
    model: smt.ModelRef | None,
    note: str,
) -> str:
    """The message of ``CheckFailed``: the check, then a table of registers."""
    if shown is not None:
        what += ":\n    " + pretty_expr(shown).replace("\n", "\n    ")
    if model is None:
        return f"{what}\nz3 gave up: hints for these blocks may help."
    # Fun names the states after its callbacks' parameters, s0 and s.
    named = {
        d.name().split("!")[0]: d()
        for d in model.decls()
        if d.arity() == 0 and d.range() == program.State
    }
    states = {n: named[n] for n in sorted(named, key=lambda n: (n != "s0", n))}
    states["s'"] = at
    values = {n: _registers(program, model, s) for n, s in states.items()}
    rows = [["", *states]]
    rows += [
        [r, *(f"{values[n][r]:#x}" for n in states)]
        for r in program.registers
        if any(values[n][r] for n in states)
    ]
    widths = [max(len(row[i]) for row in rows) for i in range(len(rows[0]))]
    table = "\n".join(
        "  " + "  ".join(c.ljust(w) for c, w in zip(row, widths)).rstrip()
        for row in rows
    )
    return (
        f"{what}\nA countermodel{note}. s0 is the initial state, s the state "
        f"entering the first block named, s' the state checked; registers not "
        f"shown are 0:\n{table}"
    )


def _may_fault(block: Block) -> str:
    return "may fault at " + ", ".join(
        f"{i.address:#x} {i.text}" for i in block.instructions if i.fault is not None
    )


def _at_block(program: Program, addr: smt.ExprRef) -> smt.BoolRef:
    """``program.in_code(addr)``, unfolded."""
    return smt.Or(*(addr == a for a in program.blocks))


def _unfolding(block: Block, state: StateRef) -> list[kd.Proof]:
    """Instances of the definitions that ``block.exec(s)`` and ``block.fault(s)`` unfold to."""
    pfs, current = [block.exec.defn(state)], state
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
    run, next_ = program.run, program.next
    initial, n = smt.Const("s0", program.State), smt.Int("n")
    s, m = smt.Const("s", program.State), smt.Int("m")

    def induction(s0, n, goal):  # s0: Fun names the z3 constant after it
        # run takes its first step first, so the induction is over every
        # state the invariant holds at, not just s0.
        def holds(k):
            return smt.ForAll(
                [s], precondition(s0), invariant(s0, s), invariant(s0, run(k, s))
            )

        # run(m, s) is s for m ≤ 0.
        base = holds(smt.IntVal(0)).fun(lambda s, goal: goal.by(run.defn(0, s)))
        down = kd.Lemma(smt.ForAll([m], m <= 0, holds(m), holds(m - 1)))
        m_ = down.fix()
        down.intros()
        s_ = down.fix()
        down.auto(by=[run.defn(m_ - 1, s_)])
        # run(m + 1, s) = run(m, next(s)), and the invariant holds at next(s).
        up = kd.Lemma(smt.ForAll([m], m >= 0, holds(m), holds(m + 1)))
        m_ = up.fix()
        _, ih = up.intros()
        s_ = up.fix()
        up.specialize(ih, next_(s_))
        up.auto(by=[run.defn(m_ + 1, s_), step_case(s0, s_)])
        all_states = holds(n).by(
            kd.notation.induct_int(n, holds), base, down.qed(), up.qed()
        )
        return goal.by(all_states(s0), base_case(s0))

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
    initial, state = smt.Consts("s0 s", program.State)
    shown = smt.Consts("s0 s'", program.State)  # the states in failure messages

    def check(
        goal: smt.BoolRef,
        *pfs: kd.Proof,
        what: str,
        at: StateRef,
        formula: smt.BoolRef | None = None,
    ) -> kd.Proof:
        """``goal.by(*pfs)``; if that fails, again with read-over-write lemmas.

        The quantified memory lemmas are what stack and buffer reasoning
        needs, but they slow down queries that do not. On failure, ``what``
        and ``formula`` (over ``shown``) describe the check at state ``at``.
        """
        try:  # the kernel's prove: no diagnostics on this expected failure
            return kd.kernel.prove(goal, by=list(pfs), timeout=min(timeout, 1000))
        except kd.kernel.SolverFailure as error:
            model, note = _countermodel(error), ""
        extra = memory.lemmas(goal, *(pf.thm for pf in pfs))
        if extra or model is None:  # the lemmas, or more time, may help
            try:
                return kd.kernel.prove(goal, by=[*pfs, *extra], timeout=timeout)
            except kd.kernel.SolverFailure as error:
                if _countermodel(error) is not None:
                    model = _countermodel(error)
                elif model is not None:
                    note = " without the memory lemmas, with which z3 gave up"
        message = _failure(program, what, formula, at, model, note)
        raise CheckFailed(message) from None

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
        addr: int,
        initial: StateRef,
        state: StateRef,
        hyps: list,
        pfs: list,
        path: tuple[int, ...],
    ) -> kd.Proof:
        """``|= hyps → assertion[addr](initial, state)``. ``pfs`` unfold ``path``, the blocks run."""
        if addr in cuts:  # one query per conjunct of the invariant
            conjuncts = [
                _unwritten_fields_equal(program, initial, state),
                *_conjuncts(cuts[addr](initial, state)),
            ]
            formulas = [
                _unwritten_fields_equal(program, *shown),
                *_conjuncts(cuts[addr](*shown)),
            ]
            if path:
                reached = " → ".join(f"{a:#x}" for a in (*path, addr))
            else:
                reached = f"starting at {addr:#x}"
            what = f"{reached}: the invariant at {addr:#x} may not hold"
            parts = [
                check(
                    smt.Implies(smt.And(*hyps), c),
                    *pfs,
                    what=what,
                    at=state,
                    formula=f,
                )
                for c, f in zip(conjuncts, formulas, strict=True)
            ]
        else:
            block = program.blocks[addr]
            pfs = pfs + hints(block, initial, state)
            parts = after_block(block, initial, state, hyps, pfs, path)
        goal = smt.Implies(smt.And(*hyps), assertion[addr](initial, state))
        return kd.prove(
            goal, by=[assertion[addr].defn(initial, state), *parts], timeout=timeout
        )

    def after_block(
        block: Block,
        initial: StateRef,
        state: StateRef,
        hyps: list,
        pfs: list,
        path: tuple[int, ...],
    ) -> list[kd.Proof]:
        """``wp``'s body for ``block`` under ``hyps``, in parts: no fault, then each successor."""
        path = (*path, block.address)
        here = " → ".join(f"{a:#x}" for a in path)
        parts, runs = [], list(hyps)
        if block.fault is not None:
            fault = smt.Implies(smt.And(*hyps), smt.Not(block.fault(state)))
            pfs_fault = [*pfs, *_unfolding(block, state)]
            what = f"{here}: the block {_may_fault(block)}"
            parts.append(check(fault, *pfs_fault, what=what, at=state))
            runs.append(smt.Not(block.fault(state)))
        after, eq = _after_state(block, state)
        parts.append(eq)
        pfs = pfs + [eq]
        heads = next_heads(block)
        for head in heads:
            parts.append(
                establish(head, initial, after, runs + [pc(after) == head], pfs, path)
            )
        left = smt.Not(_at_block(program, pc(after)))
        if not block.indirect and set(block.successors) <= set(program.blocks):
            # a direct jump stays in the code
            checks = [(smt.Not(left), f"{here}: may leave the code", None)]
        else:  # leaving the code: one query per conjunct of the postcondition
            others = [head for head in program.blocks if head not in heads]
            checks = [
                (
                    pc(after) != head,
                    f"{here} → {head:#x}: may reach a block without an invariant",
                    None,
                )
                for head in others
            ]
            done = smt.And(pc(after) == exit(initial), ensures(initial, after))
            formulas = smt.And(pc(shown[1]) == exit(shown[0]), ensures(*shown))
            checks += [
                (smt.Implies(left, c), f"{here} → out: may miss the exit or ensures", f)
                for c, f in zip(_conjuncts(done), _conjuncts(formulas), strict=True)
            ]
        parts += [
            check(smt.Implies(smt.And(*runs), g), *pfs, what=w, at=after, formula=f)
            for g, w, f in checks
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
                return check(
                    goal,
                    precondition.defn(s0),
                    assertion[addr].defn(s0, s),
                    *_unfolding(block, s),
                    *hints(block, s0, s),
                    what=f"{addr:#x}: the block {_may_fault(block)}",
                    at=s,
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
                parts = after_block(block, s0, s, hyps, pfs, ())
                return kd.prove(
                    goal,
                    by=[invariant.defn(s0, block.exec(s)), *parts],
                    timeout=timeout,
                )
            return check(  # wp_<addr> states it, folded
                goal,
                invariant.defn(s0, block.exec(s)),
                *pfs,
                *_unfolding(block, s),
                what=f"{addr:#x}: wp_{addr:x} may not give the invariant after it",
                at=block.exec(s),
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
                (),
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
                (decl, kd.definitions.defns[decl].ax.thm)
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
