"""Proof lemmas for the reflected block and finite-trace definitions."""

from collections.abc import Callable, Iterable, Sequence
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


def _block_cases(
    program: Program,
    function: Function,
    claim: Callable[[Function, Block], smt.BoolRef],
    before: StateRef,
    event: smt.ExprRef,
    after: StateRef,
    by: Callable[[Function, Block], list[kd.Proof]],
    timeout: int = 5000,
    blocks: Iterable[Block] | None = None,
) -> list[kd.Proof]:
    """Prove ``claim`` separately at each block of ``function``.

    Each case assumes the active frame is at that block and proves
    ``claim(function, block)`` with ``_step_at`` and ``by(function, block)``.
    The claim depends on the block, so a case assumes only the invariant at its
    own PC; small cases are much faster. Two more cases cover ``RETURNED_PC`` and ``STOPPED_PC``, which
    have no step. Pass the results to ``auto``, together with the invariants that
    restrict which PCs are possible.
    """
    frame = program.State.frame(before)
    cases = [
        _step_at(program, function, None, pc)(before, event, after)
        for pc in (RETURNED_PC, STOPPED_PC)
    ]
    for block in function.blocks.values() if blocks is None else blocks:
        guard = smt.And(function.recognizer(frame), function.pc(frame) == block.pc)
        try:
            cases.append(
                kd.prove(
                    smt.Implies(guard, claim(function, block)),
                    by=[_step_at(program, function, block)(before, event, after)]
                    + by(function, block),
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
    (requires -> not e > 0) /\\ invariant(t)``; :func:`finish_meets_spec`
    uses both. ``at_pc[name, pc]`` is the opaque definition of the
    invariant at that PC.
    """

    reachable: kd.Proof
    step: kd.Proof
    at_pc: dict[tuple[str, int], smt.FuncDeclRef]


def finish_meets_spec(
    program: Program,
    goal: ProofState,
    invariant: PCInvariant,
    function: str,
    *,
    by: Sequence[kd.Proof] = (),
    timeout: int = 1000,
) -> None:
    """Close a ``meets_spec(function, ...)`` goal from ``invariant``.

    Open the input quantifiers and introduce the precondition first. No
    step fails, since every reachable state satisfies the invariant and
    its steps have no failing event. A returned state has the invariant at
    ``RETURNED_PC``, which, with ``by``, must give ``ensures``.
    """
    goal.split()
    goal.unfold(program.no_fail)
    goal.intro()
    witnesses, _ = goal.obtain(-1)
    before, event, after = cast(list[smt.ExprRef], witnesses)
    goal.auto(by=[invariant.reachable(before), invariant.step(before, event, after)])
    final = goal.fix()
    returned = invariant.at_pc.get((function, RETURNED_PC))
    at_return = [] if returned is None else [returned.defn(final)]
    goal.auto(by=[invariant.reachable(final), *at_return, *by], timeout=timeout)


def prove_invariant(
    program: Program,
    start: StateRef,
    requires: smt.BoolRef,
    *,
    invariants: dict[str, Callable[[StateRef], dict[int, smt.BoolRef]]],
    call_stacks: dict[str, Callable[[smt.SeqRef], smt.BoolRef]],
    hints: Hints = lambda fn, block, before, event, after: [],
    timeout: int = 5000,
    safety_hints: Hints | None = None,
) -> PCInvariant:
    """Prove that every state reachable from ``start`` satisfies per-PC invariants.

    ``invariants[name](state)`` gives the invariant at each PC of that
    function; a PC it leaves out cannot be reached, except ``RETURNED_PC``
    and ``STOPPED_PC``, which default to ``True``.
    ``call_stacks[name](call_stack)`` describes the call stack while that
    function is active. Under ``requires``, every block is proved not to
    fail and to keep the invariant, each in its own small z3 call that
    assumes only the invariant at its PC. The invariants and call stacks
    are opaque definitions, unfolded only at their block and its targets: successors, a callee's entry, or the
    caller's return site. ``hints(function, block, before, event, after)``
    adds lemma instances for a block's cases; ``safety_hints``, if given,
    replaces it for the safety cases, which often need much less.
    """
    from .memory import memory_lemmas

    State, frame, stack = program.State, program.State.frame, program.State.call_stack
    names = list(invariants)
    state = smt.Const("state", State)
    calls = smt.Const("call_stack", smt.SeqSort(program.Frame))
    n = next(_invariants)
    at_pc: dict[tuple[str, int], smt.FuncDeclRef] = {}
    for name in names:
        fn = program.functions[name]
        for key, inv in invariants[name](state).items():
            if isinstance(key, str):
                if key not in fn.labels:
                    raise KeyError(
                        f"Unknown C label {key!r} in {name}; available labels: {sorted(fn.labels)}"
                    )
                pc = fn.labels[key]
            else:
                pc = key
            at_pc[name, pc] = kd.define(f"{State}.{name}.at{pc}.{n}", [state], inv)
    at_stack = {
        name: kd.define(
            f"{State}.{name}.call_stack.{n}", [calls], call_stacks[name](calls)
        )
        for name in names
    }

    def holds(name: str, state: StateRef) -> smt.BoolRef:
        """``name`` is the active function, at a PC whose invariant holds.

        Like Floyd's inductive assertions: one formula per PC. Returned and
        stopped frames have no invariants.
        """
        fn = program.functions[name]
        frame, pc = program.State.frame(state), fn.pc(program.State.frame(state))
        defs = {p: d for (fn_name, p), d in at_pc.items() if fn_name == name}
        return smt.And(
            at_stack[name](stack(state)),
            smt.And(
                fn.recognizer(frame),
                smt.Or(*(pc == p for p in [RETURNED_PC, STOPPED_PC, *defs])),
                *(smt.Implies(pc == p, d(state)) for p, d in defs.items()),
            ),
        )

    def invariant(state: StateRef) -> smt.BoolRef:
        """Under ``requires``, some function's invariant holds."""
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
                if caller.name in invariants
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
    if safety_hints is None:
        safety_hints = hints

    def here(fn: Function, block: Block) -> smt.BoolRef:
        """The invariants and call stack at ``block``, before its step."""
        return smt.And(
            at_pc[fn.name, block.pc](before), at_stack[fn.name](stack(before))
        )

    def own(fn: Function, block: Block, extra: Hints) -> list[kd.Proof]:
        """The block's step, its own invariant unfolded, and ``extra``'s hints."""
        return [
            block.step.defn(before, event, after),
            at_pc[fn.name, block.pc].defn(before),
            at_stack[fn.name].defn(stack(before)),
            *memory,
            *extra(fn, block, before, event, after),
        ]

    def where(fn: Function, block: Block) -> list[kd.Proof]:
        """Like ``own``, plus the invariant at every place the block can go."""
        out = own(fn, block, hints)
        for target, pc in targets(fn, block):
            if target in at_stack:
                out.append(at_stack[target].defn(stack(after)))
            if (target, pc) in at_pc:
                out.append(at_pc[target, pc].defn(after))
        return out

    def safe(fn: Function, block: Block) -> smt.BoolRef:
        """A step from ``block`` does not fail."""
        return smt.Implies(
            smt.And(here(fn, block), requires, program.step(before, event, after)),
            smt.Not(failed(event)),
        )

    def keeps(fn: Function, block: Block) -> smt.BoolRef:
        """A step from ``block`` keeps the invariant."""
        return smt.Implies(
            smt.And(here(fn, block), program.step(before, event, after)),
            invariant(after),
        )

    def own_safe(fn: Function, block: Block) -> list[kd.Proof]:
        """``own`` with the safety hints."""
        return own(fn, block, safety_hints)

    cases = []
    for name in names:
        fn = program.functions[name]
        reachable_blocks = [
            block for block in fn.blocks.values() if (name, block.pc) in at_pc
        ]
        cases += _block_cases(
            program,
            fn,
            safe,
            before,
            event,
            after,
            own_safe,
            timeout,
            blocks=reachable_blocks,
        )
        cases += _block_cases(
            program,
            fn,
            keeps,
            before,
            event,
            after,
            where,
            timeout,
            blocks=reachable_blocks,
        )
    preserve.auto(by=cases, timeout=timeout)
    step = preserve.qed()
    # The start state is some function's entry.
    (first,) = [
        fn
        for fn in program.functions.values()
        if fn.name in invariants
        if smt.simplify(frame(start)).decl() == fn.constructor
    ]
    initial_by = [at_stack[first.name].defn(stack(start))]
    if (first.name, first.entry_pc) in at_pc:
        initial_by.append(at_pc[first.name, first.entry_pc].defn(start))
    initial = kd.prove(
        invariant(start),
        by=initial_by,
        timeout=timeout,
    )
    reachable = _reachable_invariant(program, start, invariant, initial, step)
    return PCInvariant(reachable, step, at_pc)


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
    opaque = kd.define(
        f"{program.State}.invariant{next(_invariants)}", [state], invariant(state)
    )
    opaque_start = kd.prove(opaque(start), by=[initial, opaque.defn(start)])
    opaque_step = kd.prove(
        smt.ForAll(
            [state, event, after],
            smt.Implies(
                smt.And(opaque(state), program.step(state, event, after)), opaque(after)
            ),
        ),
        by=[preserves, opaque.defn],
    )

    trace = smt.Const("trace", smt.SeqSort(program.State))
    assert isinstance(trace, smt.SeqRef)
    last = kd.Lemma(
        smt.ForAll(
            [trace],
            smt.Implies(
                smt.And(program._trace(trace), trace[0] == start),
                opaque(trace[smt.Length(trace) - 1]),
            ),
        )
    )
    trace = last.fix()
    assert isinstance(trace, smt.SeqRef)
    length = smt.Length(trace)
    prefix = smt.And(program._trace(trace), trace[0] == start)

    def holds_at(i: smt.ExprRef) -> smt.BoolRef:
        """If the trace reaches index ``i``, the invariant holds there."""
        return smt.Implies(smt.And(prefix, i < length), opaque(trace[i]))

    # Induct on the index into the trace.
    base = kd.prove(holds_at(smt.IntVal(0)), by=opaque_start)
    induction = induct_nat(length - 1, holds_at)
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
    advance.auto(by=[opaque_step(trace[i], event, trace[i + 1])])
    nonempty = kd.prove(
        smt.Implies(program._trace(trace), length > 0), unfold=[program._trace]
    )
    last.auto(by=[induction, base, advance.qed(), nonempty])
    last_pf = last.qed()

    # reach(start, state) gives a trace ending at state.
    conclusion = kd.Lemma(
        smt.ForAll([state], smt.Implies(program.reach(start, state), invariant(state)))
    )
    final = conclusion.fix()
    conclusion.intro()
    conclusion.unfold(program.reach, at=0)
    witness, _ = conclusion.obtain(0)
    assert isinstance(witness, smt.SeqRef)
    conclusion.auto(by=[last_pf(witness), opaque.defn(final)])
    return conclusion.qed()


def _extract_wp_from_body(
    body: smt.BoolRef,
    before_var: smt.ExprRef,
    event_var: smt.ExprRef,
    after_var: smt.ExprRef,
    state_var: smt.ExprRef,
    post_for_state: Callable[[smt.ExprRef], smt.BoolRef],
) -> smt.BoolRef:
    """Compute weakest precondition of a reflected block step body."""
    if smt.is_or(body):
        return smt.And(
            *[
                _extract_wp_from_body(
                    body.arg(i), before_var, event_var, after_var, state_var, post_for_state
                )
                for i in range(body.num_args())
            ]
        )
    if smt.is_quantifier(body) and body.is_exists():
        n = body.num_vars()
        fresh = [smt.FreshConst(body.var_sort(i), body.var_name(i)) for i in range(n)]
        inst = smt.substitute_vars(body.body(), *reversed(fresh))
        inner_wp = _extract_wp_from_body(
            inst, before_var, event_var, after_var, state_var, post_for_state
        )
        sexpr = inner_wp.sexpr()
        used = [v for v in fresh if v.decl().name() in sexpr]
        return smt.ForAll(used, inner_wp) if used else inner_wp

    conjuncts = list(body.children()) if smt.is_and(body) else [body]
    guards: list[smt.BoolRef] = []
    ev_expr: smt.ExprRef | None = None
    next_state: smt.ExprRef | None = None
    for c in conjuncts:
        if smt.is_eq(c):
            lhs, rhs = c.arg(0), c.arg(1)
            if lhs.eq(after_var):
                next_state = rhs
                continue
            if rhs.eq(after_var):
                next_state = lhs
                continue
            if lhs.eq(event_var):
                ev_expr = rhs
                continue
            if rhs.eq(event_var):
                ev_expr = lhs
                continue
        guards.append(c)

    if next_state is None:
        raise ValueError(f"Could not extract next state from block body: {body}")

    next_s = smt.substitute(next_state, (before_var, state_var))
    guards_s = [smt.substitute(g, (before_var, state_var)) for g in guards]
    post = post_for_state(next_s)

    if ev_expr is not None:
        ev_s = smt.substitute(ev_expr, (before_var, state_var))
        if smt.is_int_value(ev_s) and ev_s.as_long() <= 0:
            concl = post
        else:
            concl = smt.And(smt.Not(ev_s > 0), post)
    else:
        concl = post

    if guards_s:
        return smt.Implies(smt.And(*guards_s) if len(guards_s) > 1 else guards_s[0], concl)
    return concl


def _find_updated_pc(expr: smt.ExprRef) -> int | None:
    """Extract the integer PC written by ``update-field`` in a block's next state."""
    if smt.is_app(expr) and expr.decl().kind() == smt.Z3_OP_DT_UPDATE_FIELD:
        if expr.num_args() == 2 and smt.is_int_value(expr.arg(1)):
            if expr.arg(1).sort() == smt.IntSort():
                return expr.arg(1).as_long()
    for ch in expr.children():
        found = _find_updated_pc(ch)
        if found is not None:
            return found
    return None


def _reverse_topo_non_cutpoints(fn: Function, cutpoints: set[int]) -> list[int]:
    """Return non-cutpoint PCs with successors before predecessors."""
    visited: set[int] = set()
    postorder: list[int] = []

    def dfs(pc: int) -> None:
        if pc in visited or pc in cutpoints or pc not in fn.blocks:
            return
        visited.add(pc)
        for succ in fn.blocks[pc].successors:
            dfs(succ)
        postorder.append(pc)

    for pc in sorted(fn.blocks):
        dfs(pc)
    return postorder


def prove_wp(
    program: Program,
    function: str,
    input_vars: Sequence[smt.ExprRef],
    *,
    requires: smt.BoolRef = smt.BoolVal(True),
    ensures: Callable[[smt.ExprRef, smt.ExprRef], smt.BoolRef],
    loop_invariants: (
        dict[int | str, Callable[[StateRef], smt.BoolRef]]
        | Sequence[Callable[[StateRef], smt.BoolRef]]
        | None
    ) = None,
    timeout: int = 5000,
) -> kd.Proof:
    """Prove ``ForAll(input_vars, program.meets_spec(...))`` using cutpoints only.

    Non-cutpoint PCs (straight-line code and branches) are synthesized by backward
    weakest precondition over the acyclic CFG DAG and verified via :func:`prove_invariant`.
    For functions with loops, ``loop_invariants`` may be:
    - ``None``: use ``__CPROVER_loop_invariant(...)`` annotations from the C source
      (conjoined with unmodified parameter preservation),
    - a ``dict`` keyed by loop-head PC or C label name (``fn.labels``), or
    - a sequence ordered by ``sorted(fn.loop_heads)``.
    """
    fn = program.functions[function]
    loop_heads = sorted(fn.loop_heads)

    resolved_loops: dict[int, Callable[[StateRef], smt.BoolRef]] = {}
    if loop_invariants is None:
        for lh in loop_heads:
            if lh not in fn.loop_invariants:
                raise ValueError(
                    f"{function} has a loop head at PC {lh} with no __CPROVER_loop_invariant "
                    f"in C and no loop_invariants passed to prove_wp."
                )
            resolved_loops[lh] = fn.loop_invariants[lh]
    elif isinstance(loop_invariants, dict):
        for key, inv_fn in loop_invariants.items():
            if isinstance(key, str):
                if key not in fn.labels:
                    raise KeyError(
                        f"Unknown C label {key!r} in {function}; available labels: {sorted(fn.labels)}"
                    )
                resolved_loops[fn.labels[key]] = inv_fn
            else:
                resolved_loops[key] = inv_fn
    else:
        if len(loop_invariants) != len(loop_heads):
            raise ValueError(
                f"{function} has {len(loop_heads)} loop(s) at PCs {loop_heads}, "
                f"got {len(loop_invariants)} loop_invariants."
            )
        resolved_loops = dict(zip(loop_heads, loop_invariants))

    assigned_text = "\n".join(
        insn.text
        for blk in fn.blocks.values()
        for insn in blk.instructions
        if insn.type == "ASSIGN"
    )
    unmodified_params = [
        (i, p_name)
        for i, p_name in enumerate(fn.parameters)
        if p_name in fn.locals and f"{p_name} =" not in assigned_text
    ]

    spec = smt.ForAll(
        list(input_vars),
        program.meets_spec(function, *input_vars, requires=requires, ensures=ensures),
    )

    @kd.Theorem(spec)
    def thm(l: ProofState) -> None:
        fixed = [l.fix()] if len(input_vars) == 1 else list(l.fixes())
        req = l.intro()
        var_sub = list(zip(input_vars, fixed))

        cutpoints = {fn.entry_pc, RETURNED_PC, *loop_heads}
        non_cut_order = _reverse_topo_non_cutpoints(fn, cutpoints)

        def at_pc(state: StateRef) -> dict[int, smt.BoolRef]:
            fr = program.State.frame(state)
            w = program.State.world(state)
            inv: dict[int, smt.BoolRef] = {}

            ens = ensures(fn.return_value(fr), w)
            inv[RETURNED_PC] = smt.substitute(ens, *var_sub) if var_sub else ens

            for lh in loop_heads:
                li = resolved_loops[lh](state)
                li = smt.substitute(li, *var_sub) if var_sub else li
                if loop_invariants is None and unmodified_params:
                    param_eqs = [
                        fn.locals[p_name](fr) == fixed[i]
                        for i, p_name in unmodified_params
                    ]
                    li = smt.And(*param_eqs, li)
                inv[lh] = li

            def post_for_state(next_s: smt.ExprRef) -> smt.BoolRef:
                target_pc = _find_updated_pc(next_s)
                if target_pc is not None and target_pc in inv:
                    return smt.substitute(inv[target_pc], (state, next_s))
                raise ValueError(f"Could not resolve target PC from {next_s}")

            before_v = smt.Const("__wp_before", program.State)
            event_v = smt.Int("__wp_event")
            after_v = smt.Const("__wp_after", program.State)

            for pc in [*non_cut_order, fn.entry_pc]:
                defn = fn.blocks[pc].step.defn.thm
                eq = smt.substitute_vars(defn.body(), after_v, event_v, before_v)
                body = eq.arg(1).arg(2)
                inv[pc] = _extract_wp_from_body(
                    body, before_v, event_v, after_v, state, post_for_state
                )

            return inv

        invariant = prove_invariant(
            program,
            program.entry(function, *fixed),
            req,
            invariants={function: at_pc},
            call_stacks={function: lambda cs: smt.Length(cs) == 0},
            timeout=timeout,
        )
        finish_meets_spec(program, l, invariant, function)

    return thm
