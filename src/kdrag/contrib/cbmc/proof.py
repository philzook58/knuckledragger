"""Proof lemmas for the reflected block and finite-trace definitions."""

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from functools import cache
from graphlib import CycleError, TopologicalSorter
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
    WorldRef,
    failed,
)
from ._frame import Case, Frame, _constants, loop_frames
from .memory import memory_lemmas, unchanged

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


type _PCMap[T] = Mapping[int, T] | Mapping[str, T] | Mapping[int | str, T]


def _resolve_pcs[T](fn: Function, items: Iterable[tuple[int | str, T]]) -> dict[int, T]:
    resolved = {}
    for key, value in items:
        if isinstance(key, str):
            if key not in fn.labels:
                raise KeyError(
                    f"{fn.name}: unknown C label {key!r}; available labels: {sorted(fn.labels)}"
                )
            pc = fn.labels[key]
        else:
            pc = key
        if pc in resolved:
            raise ValueError(f"{fn.name}: multiple invariants for PC {pc}")
        resolved[pc] = value
    return resolved


def prove_invariant(
    program: Program,
    start: StateRef,
    requires: smt.BoolRef,
    *,
    invariants: Mapping[str, Callable[[StateRef], _PCMap[smt.BoolRef]]],
    call_stacks: dict[str, Callable[[smt.SeqRef], smt.BoolRef]],
    hints: Hints = lambda fn, block, before, event, after: [],
    timeout: int = 5000,
    safety_hints: Hints | None = None,
    start_hints: Iterable[kd.Proof] = (),
    needs_memory: Callable[[Block], bool] = lambda block: True,
) -> PCInvariant:
    """Prove that every state reachable from ``start`` satisfies per-PC invariants.

    ``invariants[name](state)`` gives the invariant at each PC or C label of
    that function; a PC it leaves out cannot be reached, except ``RETURNED_PC``
    and ``STOPPED_PC``, which default to ``True``.
    ``call_stacks[name](call_stack)`` describes the call stack while that
    function is active. Under ``requires``, every block is proved not to
    fail and to keep the invariant, each in its own small z3 call that
    assumes only the invariant at its PC. The invariants and call stacks
    are opaque definitions, unfolded only at their block and its targets: successors, a callee's entry, or the
    caller's return site. ``hints(function, block, before, event, after)``
    adds lemma instances for a block's cases; ``safety_hints``, if given,
    replaces it for the safety cases, which often need much less.
    ``start_hints`` are for the invariant at ``start``. Blocks without
    ``needs_memory`` get no lemmas about memory, which only slow down a block
    whose invariant is already the weakest precondition.
    """
    State, frame, stack = program.State, program.State.frame, program.State.call_stack
    names = list(invariants)
    state = smt.Const("state", State)
    calls = smt.Const("call_stack", smt.SeqSort(program.Frame))
    n = next(_invariants)
    at_pc = {
        (name, pc): kd.define(f"{State}.{name}.at{pc}.{n}", [state], inv)
        for name in names
        for pc, inv in _resolve_pcs(
            program.functions[name], invariants[name](state).items()
        ).items()
    }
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
            *(memory if needs_memory(block) else ()),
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
        by=[*initial_by, *memory, *start_hints],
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


@dataclass(frozen=True)
class _OpaqueFrame:
    """A loop's frame as one predicate per way into the loop.

    Steps in the loop need not unfold them: ``rules`` says that a store into an
    object that the loop stores into keeps them, like a frame rule.
    """

    frame: Frame
    preds: list[tuple[smt.FuncDeclRef, list[smt.ExprRef]]]
    rules: list[kd.Proof]

    @classmethod
    def define(cls, frame: Frame, name: str) -> "_OpaqueFrame":
        preds, rules = [], []
        for i, case in enumerate(frame.cases):
            body = frame.formula(case)
            args = list(_constants(body).values())
            pred = kd.define(f"{name}.{i}", args, body)
            preds.append((pred, args))
            if frame.stores and case.heap is not None:
                rules += cls._rules(frame, case, pred, args)
        return cls(frame, preds, rules)

    @staticmethod
    def _rules(frame: Frame, case: Case, pred, args) -> Iterable[kd.Proof]:
        program, heap = frame.slots.program, frame.slots.heap
        pointer = smt.FreshConst(heap.domain(), prefix="pointer")
        inside = smt.Or([program.pointer_object(pointer) == o for o in frame.stores])
        ops = [op for n, op in program.memory_ops.items() if n.startswith("store")]
        for op in [smt.Store, *ops]:
            sort = heap.range() if op is smt.Store else op.domain(2)
            value = smt.FreshConst(sort, prefix="value")
            stored = op(heap, pointer, value)
            after = pred(*[stored if a.eq(heap) else a for a in args])
            vs = [*args, pointer, value]
            goal = smt.Implies(pred(*args), smt.Implies(inside, after))

            @kd.Theorem(smt.ForAll(vs, goal, patterns=[after]))
            def rule(l: ProofState) -> None:
                l.fixes()
                l.intro()
                l.intro()
                l.unfold(pred, at=0)
                l.unfold(pred)
                if case.choices:
                    witnesses, _ = l.obtain(0)
                    l.exists(
                        *(witnesses if isinstance(witnesses, list) else [witnesses])
                    )
                l.auto(by=unchanged(program).store)

            yield rule

    @property
    def defns(self) -> list[kd.Proof]:
        return [pred.defn for pred, _ in self.preds]

    def __call__(self, state: StateRef) -> smt.BoolRef:
        here = list(zip(self.frame.slots.values, self.frame.slots.of(state)))
        return smt.Or(
            [
                pred(*[smt.substitute(a, *here) for a in args])
                for pred, args in self.preds
            ]
        )


def prove_wp(
    program: Program,
    function: str,
    input_vars: Sequence[smt.ExprRef],
    *,
    requires: smt.BoolRef | bool = True,
    ensures: Callable[[smt.ExprRef | None, WorldRef], smt.BoolRef | bool] = (
        lambda result, world: True
    ),
    loop_invariants: _PCMap[Callable[[StateRef], smt.BoolRef]] | None = None,
    timeout: int = 5000,
) -> kd.Proof:
    """Prove a function's ``meets_spec`` by propagating assertions between loop heads.

    Each loop head needs a C ``__CPROVER_loop_invariant`` or a Python invariant
    keyed by its GOTO PC or C label. Python entries override C annotations.
    An invariant need not repeat what is known when the loop starts about locals,
    globals and memory that the loop does not assign.
    The function must run without calls to other reflected functions.
    """
    fn = program.functions[function]
    explicit = _resolve_pcs(fn, loop_invariants.items()) if loop_invariants else {}
    loops = fn.loop_invariants | explicit
    heads = set(fn.loop_heads)
    for pc in explicit.keys() - heads:
        raise ValueError(f"{function}: PC {pc} is not a loop head")
    for pc in heads - loops.keys():
        labels = [label for label, target in fn.labels.items() if target == pc]
        location = f"{labels[0]} (PC {pc})" if labels else f"PC {pc}"
        raise ValueError(f"{function}: missing loop invariant at {location}")
    for block in fn.blocks.values():
        if block.callee is not None:
            raise ValueError(
                f"{function}: prove_wp cannot handle call to {block.callee} at PC {block.pc}"
            )

    blocks = fn.blocks.keys() - heads
    try:
        order = tuple(
            TopologicalSorter(
                {
                    pc: tuple(s for s in fn.blocks[pc].successors if s in blocks)
                    for pc in sorted(blocks)
                }
            ).static_order()
        )
    except CycleError as exc:
        raise ValueError(
            f"{function}: cycle without a loop cutpoint at PCs {exc.args[1]}"
        ) from exc

    spec = program.meets_spec(function, *input_vars, requires=requires, ensures=ensures)
    if input_vars:
        spec = smt.ForAll(list(input_vars), spec)

    @kd.Theorem(spec)
    def thm(l: ProofState) -> None:
        fixed = l.fixes() if input_vars else ()
        req = l.intro()
        inputs = tuple(zip(input_vars, fixed))

        def at_head(pc: int) -> Callable[[StateRef], smt.BoolRef]:
            return lambda state: smt.substitute(smt.And(loops[pc](state)), *inputs)

        start = program.entry(function, *fixed)
        n = next(_invariants)
        frames = {
            pc: _OpaqueFrame.define(frame, f"{program.State}.{function}.frame{pc}.{n}")
            for pc, frame in loop_frames(
                program, fn, start, {pc: at_head(pc) for pc in loops}
            ).items()
        }

        def frame_hints(fn, block, before, event, after) -> list[kd.Proof]:
            # Between loop heads, the assertions have the frames of the next one
            if block.pc not in frames:
                return []
            out = list(unchanged(program))
            for pc, frame in frames.items():
                if block.pc in frame.frame.body:
                    out += frame.rules
                if block.pc == pc or block.pc not in frame.frame.body:
                    out += frame.defns
            return out

        def at_pc(state: StateRef) -> dict[int, smt.BoolRef]:
            frame = program.State.frame(state)
            value = None if fn.return_value is None else fn.return_value(frame)
            post = smt.And(ensures(value, program.State.world(state)))
            inv = {RETURNED_PC: smt.substitute(post, *inputs)}
            for pc in fn.loop_heads:
                around = [f(state) for f in frames.values() if pc in f.frame.body]
                inv[pc] = smt.And(at_head(pc)(state), *around)

            def at_target(target: int, after: StateRef) -> smt.BoolRef:
                return smt.substitute(inv[target], (state, after))

            for pc in order:
                wp = fn.blocks[pc]._wp
                if wp is None:
                    raise ValueError(f"{function}: no lowered transitions for PC {pc}")
                inv[pc] = wp(state, at_target)
            return inv

        invariant = prove_invariant(
            program,
            start,
            req,
            invariants={function: at_pc},
            call_stacks={function: lambda cs: smt.Length(cs) == 0},
            hints=frame_hints,
            needs_memory=lambda block: block.pc in heads,
            start_hints=[
                *unchanged(program),
                *(pf for frame in frames.values() for pf in frame.defns),
            ],
            timeout=timeout,
        )
        finish_meets_spec(program, l, invariant, function, timeout=timeout)

    return thm
