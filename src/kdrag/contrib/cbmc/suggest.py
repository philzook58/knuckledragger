"""Guess loop invariants for :func:`kdrag.contrib.cbmc.proof.prove_wp`.

This is Houdini (Flanagan and Leino, FME 2001): start from many simple facts at
every loop head, and drop the ones that a path through the loops breaks. What is
left is inductive. Nothing here is trusted, ``prove_wp`` proves it again.

>>> import tempfile, pathlib
>>> from kdrag.contrib.cbmc import goto_model, reflect
>>> from kdrag.contrib.cbmc.proof import prove_wp
>>> c = pathlib.Path(tempfile.mkdtemp()) / "down.c"
>>> _ = c.write_text('''int down(int n) {
...     while (n > 0) n--;
...     return n;
... }''')
>>> program = reflect(goto_model(c, function="down"), entries=("down",))
>>> n = smt.BitVec("n", 32)
>>> spec = dict(requires=n >= 0, ensures=lambda r, world: r == 0)
>>> loops = suggest_loop_invariants(program, "down", [n], **spec)
>>> print(loops)
down.c:2  __CPROVER_loop_invariant(0 <= n)
>>> pf = prove_wp(program, "down", [n], **spec, loop_invariants=loops)
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from itertools import combinations, permutations
import os

import kdrag as kd
from kdrag import smt

from . import RETURNED_PC, STOPPED_PC, Function, Program, StateRef, WorldRef, failed

MAX_PATHS = 1000


@dataclass(frozen=True)
class _Atom:
    """A local, an input or a constant, as a term over the locals and as C"""

    term: smt.BitVecRef
    c: str
    signed: bool | None  # None for a constant, which can be either


@dataclass(frozen=True)
class _Fact:
    """``a op b``, or ``zero == 0 || a op b``"""

    a: _Atom
    op: str
    b: _Atom
    zero: _Atom | None = None

    @property
    def term(self) -> smt.BoolRef:
        a, b = self.a.term, self.b.term
        signed = self.a.signed if self.a.signed is not None else self.b.signed
        if self.op == "<=":
            fact = a <= b if signed else smt.ULE(a, b)
        elif self.op == "<":
            fact = a < b if signed else smt.ULT(a, b)
        else:
            fact = a == b
        return fact if self.zero is None else smt.Or(self.zero.term == 0, fact)

    def __str__(self):
        fact = f"{self.a.c} {self.op} {self.b.c}"
        return fact if self.zero is None else f"({self.zero.c} == 0 || {fact})"


@dataclass(frozen=True)
class _Path:
    """From one cut to the next, or to a failed check if there is no ``target``"""

    source: int
    guard: smt.BoolRef
    target: int | None
    after: StateRef


class LoopInvariants(dict[int, Callable[[StateRef], smt.BoolRef]]):
    """The ``loop_invariants`` of ``prove_wp``. Printed, they can go into the C source.

    ``facts`` has them as text. An input that the function changes is written ``n0``,
    which C has no name for. ``enough`` tells if they were seen to imply ``ensures``
    and every check. Facts about memory are not guessed, so that can fail for them.
    """

    facts: dict[int, list[str]]
    enough: bool

    def __init__(
        self, fn: Function, locals_: list, facts: dict[int, list[_Fact]], enough
    ):
        def at(pc: int) -> Callable[[StateRef], smt.BoolRef]:
            def invariant(state: StateRef) -> smt.BoolRef:
                frame = state.sort().accessor(0, 0)(state)
                here = [(v, slot(frame)) for slot, v in locals_]
                return smt.substitute(smt.And(*[f.term for f in facts[pc]]), *here)

            return invariant

        super().__init__({pc: at(pc) for pc in facts})
        self.facts = {pc: [str(f) for f in fs] for pc, fs in facts.items()}
        self.enough = enough
        self._where = {pc: fn.blocks[pc].instructions[0] for pc in facts}

    def __str__(self):
        lines = [] if self.enough else ["// not enough for the specification"]
        for pc, facts in self.facts.items():
            at = self._where[pc]
            where = f"{os.path.basename(at.file)}:{at.line}"
            clause = " && ".join(facts) or "1"
            lines.append(f"{where}  __CPROVER_loop_invariant({clause})")
        return "\n".join(lines)


def suggest_loop_invariants(
    program: Program,
    function: str,
    input_vars: Sequence[smt.ExprRef],
    *,
    requires: smt.BoolRef | bool = True,
    ensures: Callable[[smt.ExprRef | None, WorldRef], smt.BoolRef | bool] = (
        lambda result, world: True
    ),
    timeout: int = 1000,
) -> LoopInvariants:
    """Facts at each loop head for :func:`~kdrag.contrib.cbmc.proof.prove_wp`.

    The facts compare the integer locals, the inputs, 0, and the constants in
    ``requires`` and in branches. If these are not enough, it tries sums like
    ``a + b == c`` and ``2 * a == b`` too, and then ``x == 0 || fact``, which is
    what a nested loop often needs.
    ``timeout`` is for one z3 call, in ms.
    """
    fn = program.functions[function]
    State, Frame = program.State, program.Frame
    slots = [Frame.accessor(_index(fn), i) for i in range(1, fn.constructor.arity())]
    locals_ = [(s, smt.FreshConst(s.range(), prefix="local")) for s in slots]
    values = {slot.name(): v for slot, v in locals_}
    given = dict(zip(fn.parameters, input_vars))
    # `prove_wp` knows that these keep their value
    same = [(values[fn.locals[p].name()], given[p]) for p in fn._unchanged_params]

    def start(pc: int) -> StateRef:
        if pc == fn.entry_pc:
            return program.entry(function, *input_vars)
        frame = fn.constructor(pc, *[smt.substitute(v, *same) for _, v in locals_])
        world = smt.FreshConst(program.World, prefix="world")
        return State.mk(frame, smt.Empty(smt.SeqSort(Frame)), world)

    cuts = [fn.entry_pc, *(pc for pc in fn.loop_heads if pc != fn.entry_pc)]
    paths = [path for pc in cuts for path in _paths(fn, pc, start(pc), set(cuts))]

    def facts_after(path: _Path, facts: list[_Fact]) -> list[smt.BoolRef]:
        frame = State.frame(path.after)
        here = [(v, smt.simplify(slot(frame))) for slot, v in locals_]
        return [smt.substitute(f.term, *here) for f in facts]

    def solver(path: _Path) -> smt.Solver:
        s = smt.Solver()
        s.set("timeout", timeout)
        s.add(smt.And(requires), path.guard)
        return s

    def houdini(guess: list[_Fact]) -> dict[int, list[_Fact]]:
        kept = {pc: list(guess) for pc in fn.loop_heads}
        todo = [p for p in paths if p.target in kept]
        while todo:
            path = todo.pop(0)
            target = path.target
            assert target is not None
            s = solver(path)
            s.add(*[f.term for f in kept.get(path.source, [])])
            before = len(kept[target])
            kept[target] = _preserved(s, kept[target], facts_after(path, kept[target]))
            if len(kept[target]) < before:
                # Paths from here had more to go on
                todo += [
                    p
                    for p in paths
                    if p.source == target and p.target in kept and p not in todo
                ]
        return kept

    def needed(kept: dict[int, list[_Fact]]) -> dict[int, list[_Fact]] | None:
        """The facts that the specification uses, directly or to keep another one"""
        used: dict[int, set[_Fact]] = {pc: set() for pc in kept}
        todo: list[tuple[_Path, smt.BoolRef]] = []
        for path in paths:
            if path.target is None:
                todo.append((path, smt.BoolVal(False)))
            elif path.target == RETURNED_PC:
                frame, world = State.frame(path.after), State.world(path.after)
                value = None if fn.return_value is None else fn.return_value(frame)
                todo.append((path, smt.And(ensures(value, world))))
        while todo:
            path, goal = todo.pop()
            s = solver(path)
            s.set("core.minimize", True)
            s.add(smt.Not(goal))
            names = {}
            for fact in kept.get(path.source, []):
                name = smt.FreshBool()
                names[name.get_id()] = fact
                s.assert_and_track(fact.term, name)
            if s.check() != smt.unsat:
                return None
            for name in s.unsat_core():
                fact = names[name.get_id()]
                if fact not in used[path.source]:
                    used[path.source].add(fact)
                    for into in paths:
                        if into.target == path.source:
                            todo.append((into, facts_after(into, [fact])[0]))
        return {pc: [f for f in fs if f in used[pc]] for pc, fs in kept.items()}

    # Not from `paths`: z3 simplifies `i < 10` to something about the bits of `i`
    before = smt.FreshConst(State, prefix="before")
    branches = [
        edge.guard
        for block in fn.blocks.values()
        if block._edges is not None
        for edge in block._edges(before)
    ]
    atoms = _atoms(fn, values, given, [smt.And(requires), *branches])
    order = _comparisons(atoms)
    variables = [a for a in atoms if a.signed is not None]
    changing = [a for a in variables if a.c in _short(fn)]
    kept = houdini(order)
    enough = needed(kept)
    for more in (
        lambda: _linear(variables, _factors(fn, before)),
        lambda: _unless_zero(changing, order),
    ):
        if enough is None:
            kept = houdini(order + more())
            enough = needed(kept)
    facts = enough
    if facts is None:  # `x == 0 || fact` is mostly noise then
        facts = {pc: [f for f in fs if f.zero is None] for pc, fs in kept.items()}
    return LoopInvariants(
        fn,
        locals_,
        {pc: _equalities(fs) for pc, fs in facts.items()},
        enough is not None,
    )


def _index(fn: Function) -> int:
    """Which constructor of ``Frame`` is the one of ``fn``"""
    frame = fn.constructor.range()
    return next(
        i
        for i in range(frame.num_constructors())
        if frame.constructor(i).name() == fn.constructor.name()
    )


def _paths(
    fn: Function, source: int, state: StateRef, cuts: set[int]
) -> Iterator[_Path]:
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
                yield _Path(source, smt.And(here, fails), None, after)
                here = smt.And(here, smt.Not(fails))
            if edge.target in cuts or edge.target == RETURNED_PC:
                yield _Path(source, here, edge.target, after)
            else:
                todo.append((edge.target, after, here, seen | {pc}))
            count += 1
            if count > MAX_PATHS:
                raise NotImplementedError(f"{fn.name}: more than {MAX_PATHS} paths")


def _short(fn: Function) -> dict[str, str]:
    """C names of the integer locals. Two with the same name keep their scope."""
    names = [n.rsplit("::", 1)[-1] for n in fn._integers]
    return {
        short if names.count(short) == 1 else n: n
        for short, n in zip(names, fn._integers)
    }


def _atoms(fn: Function, values, given, terms) -> list[_Atom]:
    atoms = []
    for short, n in _short(fn).items():
        signed = fn._integers[n]
        if n in fn._unchanged_params:
            atoms.append(_Atom(given[n], short, signed))
            continue
        atoms.append(_Atom(values[fn.locals[n].name()], short, signed))
        if n in given:
            atoms.append(_Atom(given[n], f"{short}0", signed))
    widths = {a.term.size() for a in atoms}
    constants = {(0, w) for w in widths}
    for t in terms:
        for s in kd.utils.subterms(t):
            if smt.is_and(s) or smt.is_or(s) or smt.is_not(s) or not smt.is_bool(s):
                continue
            # Only `x < 5` and the like, not what overflow checks compute with
            for c in s.children():
                if smt.is_bv_value(c) and c.size() in widths:
                    constants.add((c.as_signed_long(), c.size()))
    atoms += [_Atom(smt.BitVecVal(k, w), str(k), None) for k, w in sorted(constants)]
    return atoms


def _comparisons(atoms: list[_Atom]) -> list[_Fact]:
    return [
        _Fact(a, op, b)
        for a, b in permutations(atoms, 2)
        if a.term.size() == b.term.size()
        and (a.signed == b.signed or None in (a.signed, b.signed))
        and not (a.signed is None and b.signed is None)
        for op in ("<=", "<")
    ]


def _factors(fn: Function, state: StateRef) -> set[int]:
    """Constants that the function computes with, such as 2 in ``c += 2``"""
    values = {
        t.as_signed_long()
        for block in fn.blocks.values()
        if block._edges is not None
        for edge in block._edges(state)
        for t in kd.utils.subterms(edge.state)
        if smt.is_bv_value(t)
    }
    return {k for k in values if k > 1}


def _linear(variables: list[_Atom], factors: set[int]) -> list[_Fact]:
    """``a + b == c``, ``a + b == c + d`` and ``k * a == b``"""
    facts = []
    for size, signed in {(v.term.size(), v.signed) for v in variables}:
        same = [v for v in variables if (v.term.size(), v.signed) == (size, signed)]
        sums = {
            (a, b): _Atom(a.term + b.term, f"{a.c} + {b.c}", signed)
            for a, b in combinations(same, 2)
        }
        facts += [
            _Fact(ab, "==", c)
            for pair, ab in sums.items()
            for c in same
            if c not in pair
        ]
        facts += [
            _Fact(ab, "==", cd)
            for (p, ab), (q, cd) in combinations(sums.items(), 2)
            if not set(p) & set(q)
        ]
        facts += [
            _Fact(_Atom(k * a.term, f"{k} * {a.c}", signed), "==", b)
            for k in sorted(factors)
            if k < 2 ** (size - 1)
            for a, b in permutations(same, 2)
        ]
    return facts


def _unless_zero(variables: list[_Atom], facts: list[_Fact]) -> list[_Fact]:
    return [
        _Fact(f.a, f.op, f.b, zero)
        for zero in variables
        for f in facts
        if zero not in (f.a, f.b)
    ]


def _preserved(
    s: smt.Solver, facts: list[_Fact], after: list[smt.BoolRef]
) -> list[_Fact]:
    """The ``facts`` that hold as ``after`` in every model of ``s``, as far as z3 can tell"""
    left = list(zip(facts, after))
    while left:
        s.push()
        s.add(smt.Or(*[smt.Not(t) for _, t in left]))
        res = s.check()
        if res == smt.unsat:
            s.pop()
            break
        if res == smt.sat:
            model = s.model()
            fewer = [(f, t) for f, t in left if smt.is_true(model.eval(t, True))]
        else:
            fewer = left
        s.pop()
        if len(fewer) == len(left):  # no answer for all of them, so one at a time
            return [f for f, t in left if s.check(smt.Not(t)) == smt.unsat]
        left = fewer
    return [f for f, _ in left]


def _equalities(facts: list[_Fact]) -> list[_Fact]:
    """``a <= b`` and ``b <= a`` as ``a == b``, and no ``a <= b`` next to ``a < b``"""
    res = []
    for f in facts:
        back = _Fact(f.b, "<=", f.a, f.zero)
        if f.op == "<=" and _Fact(f.a, "<", f.b, f.zero) in facts:
            continue
        if f.op == "<=" and back in facts:
            if _Fact(f.b, "==", f.a, f.zero) not in res:
                res.append(_Fact(f.a, "==", f.b, f.zero))
        else:
            res.append(f)
    return res
