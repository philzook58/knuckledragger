"""Prove safety of a finite-state system by visiting every reachable state.

``model_check(init, actions, safe)`` proves that every trace that starts in
``init`` and takes one of ``actions`` at each step stays in ``safe`` forever. No
inductive invariant is needed: the set of visited states is one.

The search is a defined function run by ``native_decide``. That it implies safety
is proved, with the actions and ``safe`` left opaque, so the proof does not grow
with the model. Visited states are kept in a ``bitset`` under a bitvector key.

States are bitvectors, booleans, enums or structs of those, of at most 32 bits
in all, which takes 512 MB. An action is a total function on states; where it is disabled it should
return its argument. Only safety is covered: a deadlock is a trace that repeats.

>>> import kdrag as kd
>>> from kdrag import smt
>>> x = smt.BitVec("x", 16)
>>> add2 = kd.define("mc_add2", [x], smt.If(smt.ULT(x, 10), x + 2, x))
>>> reset = kd.define("mc_reset", [x], smt.BitVecVal(0, 16))
>>> not7 = kd.define("mc_not7", [x], x != 7)
>>> model_check([smt.BitVecVal(0, 16)], [add2, reset], not7)
|= ForAll(tr,
       Implies(0 == tr[0],
               Implies(ForAll(n,
                              Implies(n >= 0,
                                      Or(tr[n + 1] ==
                                        mc_add2(tr[n]),
                                        tr[n + 1] ==
                                        mc_reset(tr[n])))),
                       ForAll(n,
                              Implies(n >= 0,
                                      mc_not7(tr[n]))))))

A reachable unsafe state is reported with a shortest trace to it:

>>> not6 = kd.define("mc_not6", [x], x != 6)
>>> model_check([smt.BitVecVal(0, 16)], [add2, reset], not6)
Traceback (most recent call last):
...
kdrag.contrib.modelcheck.Unsafe: mc_not6 fails:
  0
  2  by mc_add2
  4  by mc_add2
  6  by mc_add2
"""

import functools
from collections.abc import Sequence
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag import Theorem, define, prove
from kdrag.contrib.wasm import native_decide
from kdrag.contrib.wasm.flat import BitSet, bitset
from kdrag.smt import And, Exists, ForAll, If, Implies, Or

FUEL = 2**62  # never runs out: the timeout comes first


class Unsafe(Exception):
    """An unsafe state is reachable; the message is a shortest trace to it."""


def _bits(x: smt.ExprRef) -> smt.BitVecRef:
    """The fields of a state side by side in one bitvector."""
    S = x.sort()
    if isinstance(x, smt.BitVecRef):
        return x
    if isinstance(x, smt.BoolRef):
        return If(x, smt.BitVecVal(1, 1), smt.BitVecVal(0, 1))
    if isinstance(S, smt.DatatypeSortRef):
        count = S.num_constructors()
        if count == 1:
            fields = [
                _bits(S.accessor(0, i)(x)) for i in range(S.constructor(0).arity())
            ]
            return smt.Concat(*fields) if len(fields) > 1 else fields[0]
        if all(S.constructor(i).arity() == 0 for i in range(count)):
            width = (count - 1).bit_length()
            tag = smt.BitVecVal(0, width)
            for i in range(1, count):
                tag = If(S.recognizer(i)(x), smt.BitVecVal(i, width), tag)
            return tag
    raise NotImplementedError(
        f"model_check states are bitvectors, booleans, enums or structs of those, not {S}"
    )


class _States(NamedTuple):
    key: smt.FuncDeclRef
    key_inj: kd.Proof
    Stack: smt.DatatypeSortRef
    on: smt.FuncDeclRef
    Seen: BitSet


@functools.cache
def _states(S: smt.SortRef) -> _States:
    """Stacks and visited sets of states."""
    name = f"modelcheck.{S.sexpr()}"
    s, p = smt.Consts("s p", S)
    bits = _bits(s)
    if bits.size() > 32:
        raise NotImplementedError(f"{S} needs {bits.size()} bits, more than 32")
    key = define(f"{name}.key", [s], bits)
    Stack_ = kd.Inductive(f"{name}.Stack")
    Stack_.declare("Nil")
    Stack_.declare("Cons", ("head", S), ("tail", Stack_))
    Stack = Stack_.create()
    todo = smt.Const("todo", Stack)
    on = smt.Function(f"{name}.on", Stack, S, smt.BoolSort())
    on = define(
        f"{name}.on",
        [todo, s],
        If(todo.is_Nil, False, Or(s == todo.head, on(todo.tail, s))),
    )
    return _States(
        key=key,
        key_inj=prove(ForAll([s, p], key(s) == key(p), s == p), by=[key.defn]),
        Stack=Stack,
        on=on,
        Seen=bitset(bits.size()),
    )


class _Checker(NamedTuple):
    check: smt.FuncDeclRef
    sound: kd.Proof


def _checker(actions: Sequence[smt.FuncDeclRef], safe: smt.FuncDeclRef) -> _Checker:
    """The search for one system, and the proof that it implies safety."""
    S, Z, B = safe.domain(0), smt.IntSort(), smt.BoolSort()
    key, key_inj, Stack, on, Seen = _states(S)
    Nil, Cons = Stack.Nil, Stack.Cons
    name = f"modelcheck({safe.name()};{','.join(a.name() for a in actions)})"

    s, p = smt.Consts("s p", S)
    todo, rest = smt.Consts("todo rest", Stack)
    t = smt.Const("t", Seen.sort)
    A = smt.Const("A", smt.SetSort(key.range()))  # visited keys
    I = smt.Const("I", smt.SetSort(S))
    tr = smt.Array("tr", Z, S)
    n = smt.Int("n")
    yes = smt.BoolVal(True)

    def push(p, rest):
        return functools.reduce(lambda todo, a: Cons(a(p), todo), actions, rest)

    check = smt.Function(f"{name}.check", Z, Stack, Seen.sort, B)
    p_ = todo.head
    check = define(
        f"{name}.check",
        [n, todo, t],
        If(
            todo.is_Nil,
            True,
            If(
                n <= 0,
                False,
                If(
                    Seen.mem(t, key(p_)),
                    check(n - 1, todo.tail, t),
                    If(
                        safe(p_),
                        check(n - 1, push(p_, todo.tail), Seen.add(t, key(p_))),
                        False,
                    ),
                ),
            ),
        ),
    )

    # An inductive invariant that implies safe
    invariant = define(
        f"{name}.invariant",
        [I],
        ForAll([s], I[s], And(safe(s), *(I[a(s)] for a in actions))),
    )
    # The search maintains: successors of visited states are visited or on the stack.
    pending = define(
        f"{name}.pending",
        [todo, A],
        ForAll(
            [s],
            A[key(s)],
            And(safe(s), *(Or(A[key(a(s))], on(todo, a(s))) for a in actions)),
        ),
    )
    # The search concludes: some invariant holds of everything visited or on the stack.
    covered = define(
        f"{name}.covered",
        [todo, A],
        Exists(
            [I],
            And(
                invariant(I),
                ForAll([s], Implies(Or(A[key(s)], on(todo, s)), I[s])),
            ),
        ),
    )

    on_nil = prove(ForAll([s], smt.Not(on(Nil, s))), by=[on.defn])
    on_cons = prove(
        ForAll([p, rest, s], on(Cons(p, rest), s) == Or(s == p, on(rest, s))),
        by=[on.defn],
    )
    on_push = prove(
        ForAll(
            [p, rest, s],
            on(push(p, rest), s) == Or(on(rest, s), *(s == a(p) for a in actions)),
        ),
        by=[on_cons],
    )

    @Theorem(ForAll([A], pending(Nil, A), covered(Nil, A)))
    def done(l):
        """Nothing left to visit: the visited states are the invariant."""
        A = l.fix()
        h = l.intro()
        l.unfold(covered)
        l.exists(smt.Lambda([s], A[key(s)]))
        l.unfold(invariant)
        l.unfold(pending, at=h)
        l.auto(by=[on_nil])

    def grows(todo1, A1, todo2, A2):
        """covered carries back from a later search state to an earlier one."""
        return Implies(
            ForAll(
                [s], Implies(Or(A2[key(s)], on(todo2, s)), Or(A1[key(s)], on(todo1, s)))
            ),
            Implies(covered(todo1, A1), covered(todo2, A2)),
        )

    todo2, A2 = smt.Const("todo2", Stack), smt.Const("A2", A.sort())

    @Theorem(ForAll([todo, A, todo2, A2], grows(todo, A, todo2, A2)))
    def covered_mono(l):
        todo, A, todo2, A2 = l.fixes()
        l.intro()
        h = l.intro()
        l.unfold(covered, at=h)
        I, _ = l.obtain(-1)
        l.unfold(covered)
        l.exists(I)
        l.auto()

    @Theorem(
        ForAll(
            [p, rest, A],
            A[key(p)],
            And(
                Implies(pending(Cons(p, rest), A), pending(rest, A)),
                Implies(covered(rest, A), covered(Cons(p, rest), A)),
            ),
        )
    )
    def skip(l):
        """Popping a visited state changes nothing."""
        p, rest, A = l.fixes()
        l.intro()
        l.split()
        l.unfold(pending)
        l.auto(by=[on_cons])
        l.auto(by=[covered_mono(rest, A, Cons(p, rest), A), on_cons])

    @Theorem(
        ForAll(
            [p, rest, A],
            safe(p),
            And(
                Implies(
                    pending(Cons(p, rest), A),
                    pending(push(p, rest), smt.Store(A, key(p), yes)),
                ),
                Implies(
                    covered(push(p, rest), smt.Store(A, key(p), yes)),
                    covered(Cons(p, rest), A),
                ),
            ),
        )
    )
    def visit(l):
        """Visiting p moves it from the stack to the visited set."""
        p, rest, A = l.fixes()
        l.intro()
        l.split()
        l.intro()
        l.unfold(pending)
        s = l.fix()
        l.auto(
            by=[
                pending.defn(Cons(p, rest), A),
                key_inj(s, p),
                *(on_cons(p, rest, a(s)) for a in actions),
                *(on_push(p, rest, a(s)) for a in actions),
            ]
        )
        A2 = smt.Store(A, key(p), yes)
        l.auto(by=[covered_mono(push(p, rest), A2, Cons(p, rest), A), on_cons, on_push])

    @Theorem(
        ForAll(
            [n],
            n >= 0,
            ForAll(
                [todo, t],
                check(n, todo, t),
                pending(todo, Seen.arr(t)),
                covered(todo, Seen.arr(t)),
            ),
        )
    )
    def check_covered(l):
        n = l.fix()
        l.intro()
        l.induct(n, using=int_.induct_nat)
        todo, t = l.fixes()
        l.auto(by=[check.defn(0, todo, t), done(Seen.arr(t))])
        n = l.fix()
        l.intro()
        ih = l.intro()
        todo, t = l.fixes()
        p, rest = todo.head, todo.tail
        t2 = Seen.add(t, key(p))
        l.specialize(ih, rest, t, keep=True)
        l.specialize(ih, push(p, rest), t2)
        l.auto(
            by=[
                check.defn(n + 1, todo, t),
                done(Seen.arr(t)),
                Seen.mem_eq(t, key(p)),
                Seen.arr_add(t, key(p)),
                skip(p, rest, Seen.arr(t)),
                visit(p, rest, Seen.arr(t)),
            ]
        )
        l.auto()

    steps = ForAll([n], n >= 0, Or(*(tr[n + 1] == a(tr[n]) for a in actions)))

    @Theorem(
        ForAll(
            [I, tr],
            invariant(I),
            I[tr[0]],
            steps,
            ForAll([n], n >= 0, I[tr[n]]),
        )
    )
    def invariant_trace(l):
        I, tr = l.fixes()
        l.intros()
        n = l.fix()
        l.intro()
        l.induct(n, using=int_.induct_nat)
        l.auto()
        l.auto(by=[invariant.defn(I)])
        l.auto()

    @Theorem(
        ForAll(
            [todo],
            check(FUEL, todo, Seen.empty),
            ForAll([tr], on(todo, tr[0]), steps, ForAll([n], n >= 0, safe(tr[n]))),
        )
    )
    def sound(l):
        """If the search succeeds, every trace from the stack is safe."""
        todo = l.fix()
        l.intro()
        fuel = smt.IntVal(FUEL)
        A = Seen.arr(Seen.empty)
        l.have(pending(todo, A), by=[pending.defn(todo, A), Seen.arr_empty])
        l.have(
            covered(todo, A),
            by=[check_covered(fuel)(prove(fuel >= 0))(todo, Seen.empty)],
        )
        l.unfold(covered, at=-1)
        I, _ = l.obtain(-1)
        tr = l.fix()
        l.intros()
        l.have(ForAll([n], n >= 0, I[tr[n]]), by=[invariant_trace(I, tr)])
        l.fix()
        l.intro()
        l.auto(by=[invariant.defn(I)])

    return _Checker(check, sound)


def _counterexample(init, actions, safe) -> str | None:
    """A shortest trace to an unsafe state, by breadth-first search in Python."""

    def run(e: smt.ExprRef) -> smt.ExprRef:
        return smt.simplify(kd.kernel.unfold_defns(e, defns)[0])

    defns = [kd.kernel.defns[f] for f in (*actions, safe)]
    parent = {run(s): (None, None) for s in init}
    queue = list(parent)
    for s in queue:
        if smt.is_false(run(safe(s))):
            lines: list[str] = []
            while s is not None:
                before, action = parent[s]
                lines.append(f"  {s}" + (f"  by {action}" if action else ""))
                s = before
            return "\n".join(reversed(lines))
        for a in actions:
            s2 = run(a(s))
            if s2 not in parent:
                parent[s2] = (s, a.name())
                queue.append(s2)
    return None


def model_check(
    init: Sequence[smt.ExprRef],
    actions: Sequence[smt.FuncDeclRef],
    safe: smt.FuncDeclRef,
    timeout: float = 60.0,
) -> kd.Proof:
    """Prove that every trace from ``init`` by ``actions`` stays ``safe``.

    ``actions`` and ``safe`` are functions introduced with ``kd.define``. Raises
    ``Unsafe`` with a shortest trace if an unsafe state is reachable.
    """
    S = safe.domain(0)
    _, _, Stack, on, Seen = _states(S)
    check, sound = _checker(actions, safe)
    todo = Stack.Nil
    for s in reversed(init):
        todo = Stack.Cons(s, todo)
    try:
        ran = native_decide(check(FUEL, todo, Seen.empty), timeout=timeout)
    except ValueError:
        trace = _counterexample(init, actions, safe)
        raise Unsafe(f"{safe} fails:\n{trace}") from None

    tr, n = smt.Array("tr", smt.IntSort(), S), smt.Int("n")
    steps = ForAll([n], n >= 0, Or(*(tr[n + 1] == a(tr[n]) for a in actions)))
    always = ForAll([n], n >= 0, safe(tr[n]))

    @Theorem(ForAll([tr], Or(*(tr[0] == s for s in init)), steps, always))
    def pf(l):
        tr = l.fix()
        start = l.intro()
        l.have(on(todo, tr[0]), by=[on.defn])
        l.clear(start)
        l.auto(by=[sound(todo)(ran)(tr)])

    return pf
