"""
Python's `iter` and `next` as sort dispatches, and coinduction for them. Experimental.

An iterator is a state, and `next(it)` is `None_`, or `Some` of a pair of an item and the next state.
Python changes the iterator instead. `iter` makes an iterator from a sequence, and does nothing to an
iterator.

>>> xs = smt.Const("xs", smt.SeqSort(smt.IntSort()))
>>> iter(xs)
SeqIter_Int(xs, 0)
>>> next[iter(xs).sort()].defn
|= ForAll(it, ...)

`next.define` makes any sort an iterator. A `Struct` keeps it apart from others with the same fields.

>>> Countdown = kd.Struct("Countdown", ("n", smt.IntSort()))
>>> it = smt.Const("it", Countdown)
>>> _ = next.define(it, smt.If(it.n > 0, some(it.n, Countdown(it.n - 1)), none(smt.IntSort(), Countdown)))
>>> kd.prove(next(Countdown(0)).is_None_, by=[next[Countdown].defn])
|= is(None_, Countdown.next(Countdown(0)))

`nth(it, n)` is the item after `n` others, if there is one. Two iterators have the same items if some
relation that holds of them is a bisimulation: related iterators both stop, or have the same item and
related next states. This is a theorem, `nth_eq_of_bisim`, and `coinduct` uses it.

>>> n, x = smt.Ints("n x")
>>> double, succ = smt.Lambda(x, 2 * x), smt.Lambda(x, x + 1)
>>> odds = map(smt.Lambda(x, 2 * x + 1), count(n))
>>> coinduct([n], map(succ, map(double, count(n))), odds)
|= ForAll([n, k], ...)

`fold(h, acc, it)` is `for x in it: acc = h[acc, x]`. It is a tail call, so it may be defined without
a proof that `it` ends. If it does not end, nothing is known about the result.

>>> Int, add = smt.IntSort(), smt.Lambda([n, x], n + x)
>>> kd.prove(smt.Eq(fold(add, 0, xs), smt.SeqFoldLeft(add, 0, xs)), by=[fold_iter(Int, Int)])
|= ...
"""

import functools
from collections.abc import Sequence

import kdrag as kd
import kdrag.smt as smt
from kdrag.int import induct_nat

INT, BOOL = smt.IntSort(), smt.BoolSort()

next = kd.notation.SortDispatch(name="next")
"""`next(it)` is `none(A, S)`, or `some(x, rest)` with an item `x : A` and the next state `rest : S`."""


def some(x: smt.ExprRef, rest: smt.ExprRef) -> smt.DatatypeRef:
    """What `next` returns if there is an item `x`. The next state is `rest`."""
    return kd.Some(kd.tuple_(x, rest))


def none(A: smt.SortRef, S: smt.SortRef) -> smt.DatatypeRef:
    """What `next` returns at the end of an iterator of sort `S` with items of sort `A`."""
    return kd.OptionSort(kd.TupleSort(A, S)).None_


def _next(it: smt.ExprRef):
    """Whether there is an item, the item, and the next state."""
    r = next(it)
    return r.is_Some, r.val[0], r.val[1]


def item_sort(S: smt.SortRef) -> smt.SortRef:
    """
    The sort of the items of an iterator.

    >>> item_sort(SeqIter(smt.BoolSort()))
    Bool
    """
    return _next(smt.Const("it", S))[1].sort()


@functools.cache
def SeqIter(T: smt.SortRef) -> smt.DatatypeSortRef:
    """The iterator of a sequence: the whole sequence, and the index of the next item, like in Python."""
    S = kd.Struct(f"SeqIter_{kd._sort_name(T)}", ("xs", smt.SeqSort(T)), ("i", INT))
    it = smt.Const("it", S)
    item = some(it.xs[it.i], S(it.xs, it.i + 1))
    next.define(it, smt.If(it.i < smt.Length(it.xs), item, none(T, S)))
    return S


def _iter_factory(S: smt.SortRef):
    if isinstance(S, smt.SeqSortRef):
        return lambda xs: SeqIter(S.basis())(xs, 0)
    if S in next:
        return lambda it: it
    raise TypeError(f"{S} is not iterable. Use `iter.register` or `next.define`")


iter = kd.notation.SortDispatch(name="iter", default_factory=_iter_factory)
"""The iterator of a value. Use `iter.register` for other sorts."""


Count = kd.Struct("Count", ("n", INT))
_it = smt.Const("it", Count)
next.define(_it, some(_it.n, Count(_it.n + 1)))


def count(n) -> smt.DatatypeRef:
    """`n`, `n + 1`, ... like `itertools.count`."""
    return Count(n)


@functools.cache
def Map(S: smt.SortRef, B: smt.SortRef) -> smt.DatatypeSortRef:
    """The iterator of `map(f, it)`, where `it` has sort `S` and `f` returns a `B`."""
    F = smt.ArraySort(item_sort(S), B)
    M = kd.Struct(f"Map_{S}_{kd._sort_name(B)}", ("f", F), ("it", S))
    m = smt.Const("it", M)
    more, x, rest = _next(m.it)
    next.define(m, smt.If(more, some(m.f[x], M(m.f, rest)), none(B, M)))
    return M


def map(f: smt.ArrayRef, it: smt.ExprRef) -> smt.DatatypeRef:
    """`f[x]` for each item `x` of `it`."""
    it = iter(it)
    return Map(it.sort(), f.sort().range())(f, it)


@functools.cache
def nth_decl(S: smt.SortRef) -> smt.FuncDeclRef:
    it, n = smt.Const("it", S), smt.Int("n")
    more, x, rest = _next(it)
    O = kd.OptionSort(x.sort())
    name = f"iter.nth.{S}"
    nth = smt.Function(name, S, INT, O)
    item = smt.If(n <= 0, O.Some(x), nth(rest, n - 1))
    return kd.define(name, [it, n], smt.If(more, item, O.None_))


def nth(it: smt.ExprRef, n) -> smt.DatatypeRef:
    """`Some` of the item after `n` others, or `None_` if `it` stops before."""
    return nth_decl(it.sort())(it, n)


@functools.cache
def fold_decl(S: smt.SortRef, B: smt.SortRef) -> smt.FuncDeclRef:
    it, acc = smt.Const("it", S), smt.Const("acc", B)
    more, x, rest = _next(it)
    h = smt.Const("h", smt.ArraySort(B, x.sort(), B))
    name = f"iter.fold.{S}.{kd._sort_name(B)}"
    fold = smt.Function(name, h.sort(), B, S, B)
    # Not checked to end, which is fine for a tail call
    return kd.define(name, [h, acc, it], smt.If(more, fold(h, h[acc, x], rest), acc))


def fold(h: smt.ArrayRef, acc, it: smt.ExprRef) -> smt.ExprRef:
    """`acc` after `for x in it: acc = h[acc, x]`."""
    it = iter(it)
    return fold_decl(it.sort(), h.sort().range())(h, acc, it)


# Coinduction


def is_bisim(R: smt.ArrayRef) -> smt.BoolRef:
    """Do related iterators both stop, or have the same item and related next states?"""
    s, t = smt.Const("s", R.sort().domain_n(0)), smt.Const("t", R.sort().domain_n(1))
    (s_more, x, s1), (t_more, y, t1) = _next(s), _next(t)
    same = smt.Implies(s_more, smt.And(smt.Eq(x, y), R[s1, t1]))
    return smt.ForAll([s, t], R[s, t], smt.And(smt.Eq(s_more, t_more), same))


@functools.cache
def nth_eq_of_bisim(S: smt.SortRef, T: smt.SortRef) -> kd.Proof:
    """
    Coinduction: iterators related by a bisimulation have the same items.

    >>> nth_eq_of_bisim(Count, Count)
    |= ForAll(R, ...)
    """
    R = smt.Const("R", smt.ArraySort(S, T, BOOL))
    s, t, k = smt.Const("s", S), smt.Const("t", T), smt.Int("k")
    same = smt.ForAll([s, t], R[s, t], smt.Eq(nth(s, k), nth(t, k)))

    @kd.Theorem(smt.ForAll([R], is_bisim(R), smt.ForAll([k], k >= 0, same)))
    def nth_eq_of_bisim(l):
        l.fix()
        l.intro()
        k = l.fix()
        l.intro()
        # After one step the states are still related, and `k` is one less
        l.induct(k, using=induct_nat)
        l.auto(by=[nth_decl(S).defn, nth_decl(T).defn])
        l.auto(by=[nth_decl(S).defn, nth_decl(T).defn])

    return nth_eq_of_bisim


def _nexts(S: smt.SortRef) -> list[smt.FuncDeclRef]:
    """The definitions of `next` for `S` and the iterators in its fields."""
    if S not in next:
        return []
    res = [next[S]] if next[S] in kd.kernel.defns else []
    if isinstance(S, smt.DatatypeSortRef):
        for i in range(S.num_constructors()):
            for j in range(S.constructor(i).arity()):
                res.extend(_nexts(S.accessor(i, j).range()))
    return res


def coinduct(
    vs: list[smt.ExprRef],
    lhs: smt.ExprRef,
    rhs: smt.ExprRef,
    hyps: Sequence[smt.BoolRef] = (),
    by: Sequence[kd.Proof] = (),
) -> kd.Proof:
    """
    Prove that `lhs` and `rhs` have the same items for all `vs` that satisfy `hyps`.

    The relation is that the states are `lhs` and `rhs` for some `vs`. So after a step they must be
    `lhs` and `rhs` for some other `vs`, as `count(n)` steps to `count(n + 1)`. If not, state something
    more general, or use `nth_eq_of_bisim` with another relation.

    Fix variables that no step changes beforehand, instead of putting them in `vs`, like the `f` of
    `map(f, it)`. Else z3 has to find them again at each step. If the items differ, z3 usually times
    out instead of finding a counterexample.

    >>> n = smt.Int("n")
    >>> coinduct([n], count(n), map(smt.Lambda(n, n + 1), count(n - 1)))
    |= ForAll([n, k], ...)
    """
    S, T = lhs.sort(), rhs.sort()
    s, t, k = smt.Const("s", S), smt.Const("t", T), smt.Int("k")
    rel = smt.And(*hyps, smt.Eq(s, lhs), smt.Eq(t, rhs))
    R = smt.Lambda([s, t], smt.Exists(vs, rel))
    nexts = [d.defn for d in dict.fromkeys(_nexts(S) + _nexts(T))]
    step = kd.prove(is_bisim(R), by=[*nexts, *by])
    bisim = nth_eq_of_bisim(S, T)(R, step)
    goal = smt.ForAll([*vs, k], *hyps, k >= 0, smt.Eq(nth(lhs, k), nth(rhs, k)))
    return kd.prove(goal, by=[bisim])


# Lemmas


@functools.cache
def nth_iter(T: smt.SortRef) -> kd.Proof:
    """
    >>> nth_iter(smt.IntSort())
    |= ForAll(k, ...)
    """
    xs, i, k = smt.Const("xs", smt.SeqSort(T)), smt.Int("i"), smt.Int("k")
    S, O = SeqIter(T), kd.OptionSort(T)
    item = smt.If(i + k < smt.Length(xs), O.Some(xs[i + k]), O.None_)

    @kd.Theorem(
        smt.ForAll([k], k >= 0, smt.ForAll([xs, i], smt.Eq(nth(S(xs, i), k), item)))
    )
    def nth_iter(l):
        k = l.fix()
        l.intro()
        l.induct(k, using=induct_nat)
        l.auto(by=[nth_decl(S).defn, next[S].defn])
        k = l.fix()
        l.intro()
        ih = l.intro()
        xs, i = l.fixes()
        l.specialize(ih, xs, i + 1)
        l.auto(by=[nth_decl(S).defn(S(xs, i), k + 1), next[S].defn(S(xs, i))])

    return nth_iter


@functools.cache
def map_map(S: smt.SortRef, B: smt.SortRef, C: smt.SortRef) -> kd.Proof:
    """
    >>> map_map(Count, smt.IntSort(), smt.BoolSort())
    |= ForAll([g, f], ...)
    """
    A = item_sort(S)
    f, g = smt.Const("f", smt.ArraySort(A, B)), smt.Const("g", smt.ArraySort(B, C))
    it, x = smt.Const("it", S), smt.Const("x", A)
    lhs, rhs = map(g, map(f, it)), map(smt.Lambda(x, g[f[x]]), it)
    k = smt.Int("k")
    same = smt.ForAll([it, k], k >= 0, smt.Eq(nth(lhs, k), nth(rhs, k)))

    @kd.Theorem(smt.ForAll([g, f], same))
    def map_map(l):
        # `g` and `f` stay the same, so fix them first. Else z3 has to find them again at each step
        g1, f1 = l.fixes()
        l.exact(
            coinduct([it], *[smt.substitute(e, (g, g1), (f, f1)) for e in (lhs, rhs)])
        )

    return map_map


@functools.cache
def fold_iter(T: smt.SortRef, B: smt.SortRef) -> kd.Proof:
    """
    >>> fold_iter(smt.IntSort(), smt.IntSort())
    |= ForAll([h, acc, xs], ...)
    """
    xs, ys, zs = smt.Consts("xs ys zs", smt.SeqSort(T))
    h, acc = smt.Const("h", smt.ArraySort(B, T, B)), smt.Const("acc", B)
    S = SeqIter(T)
    defn = fold_decl(S, B).defn

    def at(ys, zs):
        """The iterator of `ys + zs` after the items of `ys`"""
        return S(ys + zs, smt.Length(ys))

    rest = smt.Eq(fold(h, acc, at(ys, zs)), smt.SeqFoldLeft(h, acc, zs))

    @kd.Theorem(smt.ForAll([h, zs, ys, acc], rest))
    def fold_rest(l):
        h, zs, ys, acc = l.fixes()
        l.generalize(ys, acc)
        l.induct(zs)
        ys, acc = l.fixes()
        l.auto(by=[defn(h, acc, at(ys, smt.Empty(zs.sort()))), next[S].defn])
        x, zs = l.fixes()
        ih = l.intro()
        ys, acc = l.fixes()
        # `x` moves from what is left to what is done
        l.specialize(ih, ys + smt.Unit(x), h[acc, x])
        l.auto(by=[defn(h, acc, at(ys, smt.Unit(x) + zs)), next[S].defn])

    goal = smt.Eq(fold(h, acc, xs), smt.SeqFoldLeft(h, acc, xs))
    return smt.ForAll([h, acc, xs], goal).fun(
        lambda h, acc, xs, goal: goal.by(fold_rest(h, xs, smt.Empty(xs.sort()), acc))
    )
