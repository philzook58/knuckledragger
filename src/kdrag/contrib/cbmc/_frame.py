"""What a loop does not assign, and what is known about it when the loop starts."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass, replace

import kdrag as kd
from kdrag import smt

from . import RETURNED_PC, STOPPED_PC, Function, Program, StateRef, failed
from .memory import unchanged

MAX_PATHS = 1000
MAX_CASES = 32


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

    @property
    def heap_index(self) -> int:
        return self.fn.constructor.arity() - 1

    @property
    def heap(self) -> smt.ArrayRef:
        return self.values[self.heap_index]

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


@dataclass(frozen=True)
class Case:
    """What is known on one way into a loop, about ``Frame.slots``"""

    facts: tuple[smt.BoolRef, ...] = ()
    heap: tuple[tuple[smt.ExprRef, ...], smt.ExprRef] | None = None
    """``(objects, old)``: outside of ``objects``, the heap is still ``old``"""
    choices: tuple[smt.ExprRef, ...] = ()
    """Stand for what is in memory that was just allocated"""


@dataclass(frozen=True)
class Frame:
    """What a loop keeps from the moment it starts, as one formula per way into it"""

    slots: Slots
    cases: list[Case]
    body: set[int]
    stores: tuple[smt.ExprRef, ...]
    """The objects that the loop stores into"""

    def facts(self, case: Case) -> list[smt.BoolRef]:
        if case.heap is None:
            return list(case.facts)
        objects, old = case.heap
        heap = self.slots.heap
        if not objects:
            return [*case.facts, heap == old]
        program = self.slots.program
        footprint = smt.EmptySet(program.World.next_object.range())
        for obj in objects:
            footprint = smt.SetAdd(footprint, obj)
        return [*case.facts, unchanged(program).pred(heap, old, footprint)]

    def formula(self, case: Case) -> smt.BoolRef:
        fact = smt.And(self.facts(case))
        return smt.Exists(list(case.choices), fact) if case.choices else fact

    def __call__(self, state: StateRef) -> smt.BoolRef:
        return smt.substitute(
            smt.Or([self.formula(case) for case in self.cases]),
            *zip(self.slots.values, self.slots.of(state)),
        )


def loop_frames(
    program: Program,
    fn: Function,
    start: StateRef,
    invariants: Mapping[int, Callable[[StateRef], smt.BoolRef]],
) -> dict[int, Frame]:
    """What each loop keeps from the moment it starts.

    A path into the loop knows its branches and the ``invariants`` of the loop head
    it comes from. The facts among these that are only about slots that the loop does
    not assign hold in the loop too. If it stores into the same objects every time,
    all other objects keep their contents. Everything else is left out, so this can
    be weaker than what a person would write, but ``prove_wp`` proves it like an
    invariant.
    """
    before = Slots.fresh(program, fn)  # where a path starts
    here = Slots.fresh(program, fn)  # in the loop
    lost = {v.get_id() for v in before.values}
    allowed = {v.get_id() for v in here.values} | _constants(start).keys()
    cuts = {fn.entry_pc, *fn.loop_heads}
    bodies = {head: _loop_body(fn, head) for head in fn.loop_heads}
    store_ops = {
        op.name() for n, op in program.memory_ops.items() if n.startswith("store")
    }

    def after_steps(blocks: set[int]) -> Iterator[list[smt.ExprRef]]:
        """The slots after each step from one of ``blocks`` to another"""
        for pc in blocks:
            edges = fn.blocks[pc]._edges
            assert edges is not None
            for edge in edges(before.state(pc)):
                if edge.target in blocks:
                    yield [smt.simplify(v) for v in before.of(edge.state)]

    def assigned(blocks: set[int]) -> set[int]:
        return {
            i
            for after in after_steps(blocks)
            for i, (old, new) in enumerate(zip(before.values, after))
            if not new.eq(old)
        }

    def objects_of(pointer: smt.ExprRef) -> list[smt.ExprRef]:
        # `p + i` is an invalid pointer if it leaves the range of offsets
        if smt.is_if(pointer):
            return objects_of(pointer.arg(1)) + objects_of(pointer.arg(2))
        return [smt.simplify(program.pointer_object(pointer))]

    def stored(heap: smt.ExprRef) -> tuple[list[smt.ExprRef], smt.ExprRef]:
        """The objects of the outermost stores in ``heap``, and the heap below them"""
        objects = []
        while smt.is_store(heap) or heap.decl().name() in store_ops:
            objects += objects_of(heap.arg(1))
            heap = heap.arg(0)
        return objects, heap

    def loop_stores(head: int) -> tuple[smt.ExprRef, ...] | None:
        """The objects that the loop stores into, or None for other changes"""
        changes = assigned(bodies[head])
        kept = [
            (v, w)
            for i, (v, w) in enumerate(zip(before.values, here.values))
            if i not in changes
        ]
        objects = {}
        for after in after_steps(bodies[head]):
            new, below = stored(after[before.heap_index])
            if not below.eq(before.heap):
                return None
            for o in new:
                o = smt.substitute(o, *kept)
                if _constants(o).keys() & lost:  # not the same one every time
                    return None
                objects[o.get_id()] = o
        return tuple(objects.values())

    def enter(head: int, case: Case, guard: smt.BoolRef, after: StateRef) -> Case:
        """``case`` is about ``before``, the result is about ``here``"""
        changes = assigned(bodies[head])
        values = [smt.simplify(v) for v in before.of(after)]
        renamed, equal = [], []
        for i, value in enumerate(values):
            if i in changes:
                continue
            if any(value.eq(v) for v in before.values) and not any(
                value.eq(old) for old, _ in renamed
            ):
                renamed.append((value, here.values[i]))
            elif i != before.heap_index:
                equal.append(here.values[i] == value)
        facts = smt.simplify(smt.And(*case.facts, guard, *equal))
        facts = [
            c
            for c in _conjuncts(smt.substitute(facts, *renamed))
            if not _constants(c).keys() & lost
        ]

        def there(t: smt.ExprRef) -> smt.ExprRef | None:
            t = smt.substitute(t, *renamed)
            return None if _constants(t).keys() & lost else t

        heap = None
        if (stores := loop_stores(head)) is not None:
            objects, old = enter_heap(case, values[before.heap_index])
            objects, old = [there(o) for o in objects], there(old)
            if old is not None and None not in objects:
                heap = (*objects, *stores), old
        terms = facts if heap is None else [*facts, *heap[0], heap[1]]
        uses = [_constants(t) for t in terms]
        choices = {k: v for c in uses for k, v in c.items() if k not in allowed}
        # The value of a variable without an initializer says nothing
        idle = {k for k in choices if sum(k in c for c in uses) == 1}
        facts = [
            f
            for f in facts
            if not (smt.is_eq(f) and any(f.arg(1).get_id() == k for k in idle))
        ]
        used = {k for t in facts for k in _constants(t)}
        if heap is not None:
            used |= {k for t in (*heap[0], heap[1]) for k in _constants(t)}
        kept = tuple(v for k, v in choices.items() if k in used)
        return Case(tuple(facts), heap, kept)

    def enter_heap(
        case: Case, value: smt.ExprRef
    ) -> tuple[list[smt.ExprRef], smt.ExprRef]:
        """Like ``Case.heap`` for ``value``, using what ``case`` knows about ``before``"""
        objects, below = stored(value)
        if case.heap is None or not below.eq(before.heap):
            return [], value
        earlier, old = case.heap
        if not earlier:
            return [], smt.substitute(value, (before.heap, old))
        return [*earlier, *objects], old

    def at_source(case: Case) -> Case:
        def move(t):
            return smt.substitute(t, *zip(here.values, before.values))

        heap = case.heap and (tuple(map(move, case.heap[0])), move(case.heap[1]))
        return Case(tuple(map(move, case.facts)), heap, case.choices)

    def never_assigned() -> Case:
        changes = assigned(set(fn.blocks))
        now = zip(here.values, here.of(start))
        facts = [v == old for i, (v, old) in enumerate(now) if i not in changes]
        return Case(tuple(facts))

    cases: dict[int, list[Case]] = {}

    def cases_at(head: int) -> list[Case]:
        if head not in cases:
            into = []
            for source in cuts - bodies[head]:
                state, known = start, [Case()]
                if source in fn.loop_heads:
                    state = before.state(source)
                try:
                    ways = [
                        p for p in paths(fn, source, state, cuts) if p.target == head
                    ]
                except TooManyPaths:
                    return cases.setdefault(head, [never_assigned()])
                if not ways:  # `source` can be a later loop, which needs these cases
                    continue
                if source in fn.loop_heads:
                    known = [at_source(case) for case in cases_at(source)]
                    if source in invariants:
                        extra = invariants[source](state)
                        known = [replace(c, facts=(*c.facts, extra)) for c in known]
                into += [
                    enter(head, case, way.guard, way.after)
                    for way in ways
                    for case in known
                ]
            if head == fn.entry_pc:
                into.append(enter(head, Case(), smt.BoolVal(True), start))
            cases[head] = into if len(into) <= MAX_CASES else [never_assigned()]
        return cases[head]

    return {
        head: Frame(here, cases_at(head), bodies[head], loop_stores(head) or ())
        for head in fn.loop_heads
    }
