"""
Iterators as state machines, and coinduction for them. Experimental.

An iterator is a step function and a state. The step is a z3 lambda from a state to `some(x, rest)`,
an item and the next state, or to `none(A, S)` at the end. `nth(step, s, k)` is `Some` of the item
after `k` others, or `None_` if the iterator stops before.

>>> n = smt.Int("n")
>>> countdown = smt.Lambda(n, smt.If(n > 0, some(n, n - 1), none(INT, INT)))
>>> kd.prove(smt.Eq(nth(countdown, 2, 1), kd.Some(1)), by=[nth_decl(INT, INT).defn])
|= nth.Int.Int(..., 2, 1) == Some(1)
>>> kd.prove(nth(countdown, 2, 2).is_None_, by=[nth_decl(INT, INT).defn])
|= is(None_, nth.Int.Int(..., 2, 2))

Two iterators have the same items, though maybe an endless number of them, if some relation `R` holds of
their states and is a bisimulation: related states both stop, or have the same item and related next
states. That is a proof about one step. Here are two ways to count the odd numbers:

>>> x, i, k = smt.Ints("x i k")
>>> odds, doubles = smt.Lambda(x, some(x, x + 2)), smt.Lambda(i, some(2 * i + 1, i + 1))
>>> R = smt.Lambda([x, i], x == 2 * i + 1)
>>> step = kd.prove(is_bisim(odds, doubles, R))
>>> same = nth_eq_of_bisim(INT, INT, INT)(odds, doubles, R, smt.IntVal(1), smt.IntVal(0))
>>> kd.prove(smt.ForAll([k], k >= 0, smt.Eq(nth(odds, 1, k), nth(doubles, 0, k))), by=[same, step])
|= ForAll(k, ...)

The sorts of the states may differ. What never changes, like the `f` of a `map`, is best captured by the
lambda. If it is in the state, `R` must say that it stays the same.
"""

import functools

import kdrag as kd
import kdrag.smt as smt
from kdrag.int import induct_nat

INT, BOOL = smt.IntSort(), smt.BoolSort()


def some(x: smt.ExprRef, rest: smt.ExprRef) -> smt.DatatypeRef:
    """The result of a step with an item `x`. The next state is `rest`."""
    return kd.Some(kd.tuple_(x, rest))


def none(A: smt.SortRef, S: smt.SortRef) -> smt.DatatypeRef:
    """The result of a step at the end, for items of sort `A` and states of sort `S`."""
    return kd.OptionSort(kd.TupleSort(A, S)).None_


def step_sort(A: smt.SortRef, S: smt.SortRef) -> smt.ArraySortRef:
    """
    >>> step_sort(smt.BoolSort(), smt.IntSort())
    Array(Int, Option_Tuple2_Bool_Int)
    """
    return smt.ArraySort(S, none(A, S).sort())


@functools.cache
def nth_decl(A: smt.SortRef, S: smt.SortRef) -> smt.FuncDeclRef:
    step, s, k = smt.Const("step", step_sort(A, S)), smt.Const("s", S), smt.Int("k")
    r, O = step[s], kd.OptionSort(A)
    name = f"nth.{kd._sort_name(A)}.{kd._sort_name(S)}"
    nth = smt.Function(name, step.sort(), S, INT, O)
    item = smt.If(k <= 0, O.Some(r.val[0]), nth(step, r.val[1], k - 1))
    return kd.define(name, [step, s, k], smt.If(r.is_Some, item, O.None_))


def nth(step: smt.ArrayRef, s, k) -> smt.DatatypeRef:
    """`Some` of the item after `k` others when starting at `s`, or `None_`."""
    A = step[smt.Const("s", step.sort().domain())].val[0].sort()
    return nth_decl(A, step.sort().domain())(step, s, k)


def is_bisim(p: smt.ArrayRef, q: smt.ArrayRef, R: smt.ArrayRef) -> smt.BoolRef:
    """Do states related by `R` both stop, or have the same item and related next states?"""
    s, t = smt.Const("s", p.sort().domain()), smt.Const("t", q.sort().domain())
    a, b = p[s], q[t]
    same = smt.And(smt.Eq(a.val[0], b.val[0]), R[a.val[1], b.val[1]])
    both = smt.And(smt.Eq(a.is_Some, b.is_Some), smt.Implies(a.is_Some, same))
    return smt.ForAll([s, t], R[s, t], both)


@functools.cache
def nth_eq_of_bisim(A: smt.SortRef, S: smt.SortRef, T: smt.SortRef) -> kd.Proof:
    """
    Coinduction: iterators at states related by a bisimulation have the same items.

    >>> nth_eq_of_bisim(smt.BoolSort(), smt.IntSort(), smt.RealSort())
    |= ForAll([p, q, R, s, t], ...)
    """
    p, q = smt.Const("p", step_sort(A, S)), smt.Const("q", step_sort(A, T))
    R = smt.Const("R", smt.ArraySort(S, T, BOOL))
    s, t, k = smt.Const("s", S), smt.Const("t", T), smt.Int("k")

    def same(p, q, s, t):
        return smt.ForAll([k], k >= 0, smt.Eq(nth(p, s, k), nth(q, t, k)))

    # The initial states are arguments, since z3 does not find them under the lambdas of a step
    @kd.Theorem(
        smt.ForAll([p, q, R, s, t], is_bisim(p, q, R), R[s, t], same(p, q, s, t))
    )
    def nth_eq_of_bisim(l):
        p, q, _, s, t = l.fixes()
        l.intros()
        k = l.fix()
        l.intro()
        # By induction on `k` for all related states, as they are still related after a step
        l.revert(1)
        l.generalize(s, t)
        l.induct(k, using=induct_nat)
        l.auto(by=[nth_decl(A, S).defn, nth_decl(A, T).defn])
        l.auto(by=[nth_decl(A, S).defn, nth_decl(A, T).defn])

    return nth_eq_of_bisim
