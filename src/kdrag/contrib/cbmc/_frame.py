"""What a loop does not assign, and what is known about it when the loop starts."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass

import kdrag as kd
from kdrag import smt

from . import RETURNED_PC, STOPPED_PC, Function, Program, StateRef, failed

MAX_PATHS = 1000


class TooManyPaths(NotImplementedError):
    pass


@dataclass(frozen=True)
class Path:
    """From one cut to the next, or to a failed check if there is no ``target``"""

    source: int
    guard: smt.BoolRef
    target: int | None
    after: StateRef


def paths(fn: Function, source: int, state: StateRef, cuts: set[int]) -> Iterator[Path]:
    """Follow the blocks from ``source`` until the next cut"""
    todo = [(source, state, smt.BoolVal(True), frozenset[int]())]
    count = 0
    while todo:
        pc, state, guard, seen = todo.pop()
        if pc in seen:
            raise ValueError(f"{fn.name}: cycle without a loop head at PC {pc}")
        block = fn.blocks[pc]
        assert block._edges is not None
        for edge in block._edges(state):
            if edge.target is None and block.callee is not None:
                raise NotImplementedError(f"{fn.name}: call to {block.callee}")
            here = smt.simplify(smt.And(guard, edge.guard))
            # The call stack is empty, so there is no caller to resume
            if smt.is_false(here) or edge.target in (None, STOPPED_PC):
                continue
            fails = smt.simplify(failed(edge.event))
            after = smt.simplify(edge.state)
            if not smt.is_false(fails):
                yield Path(source, smt.And(here, fails), None, after)
                here = smt.And(here, smt.Not(fails))
            if edge.target in cuts or edge.target == RETURNED_PC:
                yield Path(source, here, edge.target, after)
            else:
                todo.append((edge.target, after, here, seen | {pc}))
            count += 1
            if count > MAX_PATHS:
                raise TooManyPaths(f"{fn.name}: more than {MAX_PATHS} paths")


@dataclass(frozen=True)
class Slots:
    """The locals and the fields of the world, each with a variable for its value"""

    program: Program
    fn: Function
    values: tuple[smt.ExprRef, ...]

    @classmethod
    def fresh(cls, program: Program, fn: Function) -> Slots:
        World = program.World.constructor(0)
        sorts = [fn.constructor.domain(i) for i in range(1, fn.constructor.arity())]
        sorts += [World.domain(i) for i in range(World.arity())]
        return cls(program, fn, tuple(smt.FreshConst(s, prefix="slot") for s in sorts))

    def state(self, pc: int) -> StateRef:
        n = self.fn.constructor.arity() - 1
        return self.program.State.mk(
            self.fn.constructor(pc, *self.values[:n]),
            smt.Empty(smt.SeqSort(self.program.Frame)),
            self.program.World.constructor(0)(*self.values[n:]),
        )

    def of(self, state: StateRef) -> list[smt.ExprRef]:
        """The value of each slot in ``state``"""
        Frame, World, State = self.program.Frame, self.program.World, self.program.State
        index = next(
            i
            for i in range(Frame.num_constructors())
            if Frame.constructor(i).eq(self.fn.constructor)
        )
        n = self.fn.constructor.arity()
        return [
            *(Frame.accessor(index, i)(State.frame(state)) for i in range(1, n)),
            *(
                World.accessor(0, i)(State.world(state))
                for i in range(World.constructor(0).arity())
            ),
        ]


def _loop_body(fn: Function, head: int) -> set[int]:
    """The natural loop of ``head``: from it, back to it, and only entered there"""
    succ = {pc: set(b.successors) & fn.blocks.keys() for pc, b in fn.blocks.items()}
    outside: set[int] = set()
    todo = [fn.entry_pc]
    while todo:
        pc = todo.pop()
        if pc != head and pc not in outside:
            outside.add(pc)
            todo += succ[pc]
    body = {head}
    todo = [pc for pc in succ if head in succ[pc] and pc not in outside]
    while todo:
        pc = todo.pop()
        if pc not in body:
            body.add(pc)
            todo += [p for p in succ if pc in succ[p] and p not in outside]
    return body


def _conjuncts(t: smt.BoolRef) -> list[smt.BoolRef]:
    if smt.is_and(t):
        return [c for s in t.children() for c in _conjuncts(s)]
    if smt.is_not(t) and smt.is_or(t.arg(0)):
        return [c for s in t.arg(0).children() for c in _conjuncts(smt.Not(s))]
    if smt.is_not(t) and smt.is_not(t.arg(0)):
        return _conjuncts(t.arg(0).arg(0))
    return [] if smt.is_true(t) else [t]


def _constants(t: smt.ExprRef) -> dict[int, smt.ExprRef]:
    return {
        s.get_id(): s
        for s in kd.utils.subterms(t, into_binder=True)
        if smt.is_const(s)
        and s.decl().kind() == smt.Z3_OP_UNINTERPRETED
        and s.decl() not in kd.kernel.defns
    }


def loop_frames(
    program: Program,
    fn: Function,
    start: StateRef,
    invariants: Mapping[int, Callable[[StateRef], smt.BoolRef]],
) -> dict[int, Callable[[StateRef], smt.BoolRef]]:
    """What each loop keeps from the moment it starts.

    A path into the loop knows its branches and the ``invariants`` of the loop head
    it comes from. The facts among these that are only about slots that the loop does
    not assign hold in the loop too. The others are left out, so this can be weaker
    than what a person would write, but ``prove_wp`` proves it like an invariant.
    """
    before = Slots.fresh(program, fn)  # where a path starts
    here = Slots.fresh(program, fn)  # in the loop
    lost = {v.get_id() for v in before.values}
    allowed = {v.get_id() for v in here.values} | _constants(start).keys()
    cuts = {fn.entry_pc, *fn.loop_heads}
    bodies = {head: _loop_body(fn, head) for head in fn.loop_heads}

    def assigned(blocks: set[int]) -> set[int]:
        """Slots that change on a step from one of ``blocks`` to another"""
        res = set()
        for pc in blocks:
            edges = fn.blocks[pc]._edges
            assert edges is not None
            for edge in edges(before.state(pc)):
                if edge.target in blocks:
                    after = before.of(edge.state)
                    res |= {
                        i
                        for i, (old, new) in enumerate(zip(before.values, after))
                        if not smt.simplify(new).eq(old)
                    }
        return res

    def kept(head: int, facts: smt.BoolRef, after: StateRef) -> smt.BoolRef:
        """``facts`` about ``before``, as far as they are about slots that stay"""
        changes = assigned(bodies[head])
        renamed, equal = [], []
        for i, value in enumerate(before.of(after)):
            if i in changes:
                continue
            value = smt.simplify(value)
            if any(value.eq(v) for v in before.values) and not any(
                value.eq(old) for old, _ in renamed
            ):
                renamed.append((value, here.values[i]))
            else:
                equal.append(here.values[i] == value)
        facts = smt.substitute(smt.simplify(smt.And(facts, *equal)), *renamed)
        ground, chosen, choices = [], [], {}
        for c in _conjuncts(facts):
            consts = _constants(c)
            if consts.keys() & lost:
                continue
            # Such as what is in memory that was just allocated
            nondet = {k: v for k, v in consts.items() if k not in allowed}
            choices |= nondet
            (chosen if nondet else ground).append(c)
        if chosen:
            ground.append(smt.Exists(list(choices.values()), smt.And(chosen)))
        return smt.And(ground)

    def kept_by_all() -> smt.BoolRef:
        changes = assigned(set(fn.blocks))
        now = zip(here.values, here.of(start))
        return smt.And(v == old for i, (v, old) in enumerate(now) if i not in changes)

    frames: dict[int, smt.BoolRef] = {}

    def frame(head: int) -> smt.BoolRef:
        if head not in frames:
            into = []
            for source in cuts - bodies[head]:
                first = source == fn.entry_pc and source not in fn.loop_heads
                state = start if first else before.state(source)
                try:
                    ways = [
                        p for p in paths(fn, source, state, cuts) if p.target == head
                    ]
                except TooManyPaths:
                    into = [kept_by_all()]
                    break
                if not ways:  # `source` can be a later loop, which needs this frame
                    continue
                facts = smt.BoolVal(True)
                if not first:
                    at_source = list(zip(here.values, before.values))
                    facts = smt.substitute(frame(source), *at_source)
                    if source in invariants:
                        facts = smt.And(facts, invariants[source](state))
                into += [
                    kept(head, smt.And(facts, path.guard), path.after) for path in ways
                ]
            if head == fn.entry_pc:
                into.append(kept(head, smt.BoolVal(True), start))
            frames[head] = smt.simplify(smt.Or(into))
        return frames[head]

    def at(head: int) -> Callable[[StateRef], smt.BoolRef]:
        fact = frame(head)
        return lambda state: smt.substitute(fact, *zip(here.values, here.of(state)))

    return {head: at(head) for head in fn.loop_heads}
