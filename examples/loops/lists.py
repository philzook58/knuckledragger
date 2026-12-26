"""Loops on lists of integers"""

import kdrag as kd
import kdrag.smt as smt
from examples.loops.loop_rule import loop_rule
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import And, ForAll, If, Implies, Length, Or

i, j, k, x, y = smt.Ints("i j k x y")
xs = smt.Const("xs", smt.SeqSort(smt.IntSort()))


def contains(xs, x):
    return smt.Contains(xs, smt.Unit(x))


def tail(xs):
    return smt.Extract(xs, 1, Length(xs) - 1)


@reflect
def total(xs: list[int]) -> int:
    return 0 if len(xs) == 0 else xs[0] + total(xs[1:])


@reflect
def total_iter(xs: list[int]) -> int:
    acc = 0
    for x in xs:
        acc += x
    return acc


total_loop = loop_rule(
    total_iter,
    post=lambda acc, x_rest, result: result.acc == acc + total(x_rest),
    decreases=lambda x_rest: Length(x_rest),
    by=lambda x_rest: [total.defn(x_rest)],
)
total_correct = kd.prove(
    ForAll([xs], total_iter(xs) == total(xs)), by=[total_iter.defn, total_loop]
)


@reflect
def rev(xs: list[int]) -> list[int]:
    return [] if len(xs) == 0 else rev(xs[1:]) + [xs[0]]


@reflect
def rev_iter(xs: list[int]) -> list[int]:
    out: list[int] = []
    for x in xs:
        out = [x] + out
    return out


rev_loop = loop_rule(
    rev_iter,
    post=lambda out, x_rest, result: result.out == rev(x_rest) + out,
    decreases=lambda x_rest: Length(x_rest),
    by=lambda x_rest: [rev.defn(x_rest)],
)
rev_correct = kd.prove(
    ForAll([xs], rev_iter(xs) == rev(xs)), by=[rev_iter.defn, rev_loop]
)


@kd.Theorem(
    ForAll(
        [xs],
        Length(xs) > 0,
        ForAll([x], contains(xs, x) == Or(x == xs[0], contains(tail(xs), x))),
    )
)
def contains_tail(l):
    xs = l.fix()
    l.intro()
    l.have(xs == smt.Unit(xs[0]) + tail(xs), by=[])
    l.fix()
    l.auto()


@reflect
def maximum(xs: list[int]) -> int:
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best


maximum_loop = loop_rule(
    maximum,
    post=lambda best, x_rest, result: And(
        result.best >= best,
        ForAll([x], contains(x_rest, x), x <= result.best),
        Or(result.best == best, contains(x_rest, result.best)),
    ),
    decreases=lambda x_rest: Length(x_rest),
    by=lambda x_rest: [contains_tail(x_rest)],  # without it, a few seeds time out
)
maximum_bound = kd.prove(
    ForAll([xs, x], contains(xs, x), x <= maximum(xs)), by=[maximum.defn, maximum_loop]
)
maximum_mem = kd.prove(
    ForAll([xs], Length(xs) > 0, contains(xs, maximum(xs))),
    by=[maximum.defn, maximum_loop],
)


@reflect
def search(xs: list[int], y: int) -> int:
    i = 0
    while i < len(xs) and xs[i] != y:
        i += 1
    return i


search_loop = loop_rule(
    search,
    inv=lambda xs, i: And(0 <= i, i <= Length(xs)),
    post=lambda xs, y, i, result: And(
        i <= result.i,
        result.i <= Length(xs),
        Implies(result.i < Length(xs), xs[result.i] == y),
        ForAll([j], i <= j, j < result.i, xs[j] != y),
    ),
    decreases=lambda xs, i: Length(xs) - i,
)
search_found = kd.prove(
    ForAll([xs, y], search(xs, y) < Length(xs), xs[search(xs, y)] == y),
    by=[search.defn, search_loop],
)
search_first = kd.prove(
    ForAll([xs, y, j], 0 <= j, j < search(xs, y), xs[j] != y),
    by=[search.defn, search_loop],
)


# Sorted lists. z3 rarely finds which two elements to compare, so the proofs name them.

Sorted = kd.define(
    "Sorted", [xs], ForAll([i, j], 0 <= i, i <= j, j < Length(xs), xs[i] <= xs[j])
)


@kd.Theorem(
    ForAll([xs, i, j], Sorted(xs), 0 <= i, i <= j, j < Length(xs), xs[i] <= xs[j])
)
def sorted_le(l):
    xs, i, j = l.fixes()
    l.intros()
    all_ = l.have(Sorted.defn(xs).thm.arg(1), by=[Sorted.defn(xs)])
    l.auto(by=[kd.kernel.specialize([i, j], all_)])


@kd.Theorem(
    ForAll(
        [xs, k],
        Sorted(xs),
        0 <= k,
        k < Length(xs),
        And(
            ForAll([j], 0 <= j, j <= k, xs[j] <= xs[k]),
            ForAll([j], k <= j, j < Length(xs), xs[k] <= xs[j]),
        ),
    )
)
def sorted_at(l):
    xs, k = l.fixes()
    l.intros()
    l.split()
    j = l.fix()
    l.auto(by=[sorted_le(xs, j, k)])
    j = l.fix()
    l.auto(by=[sorted_le(xs, k, j)])


@reflect
def bisect(xs: list[int], y: int) -> int:
    lo, hi = 0, len(xs)
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < y:
            lo = mid + 1
        else:
            hi = mid
    return lo


def split_at(xs, y, lo, hi):
    """Everything before lo is less than y, and nothing from hi on is"""
    return And(
        ForAll([j], 0 <= j, j < lo, xs[j] < y),
        ForAll([j], hi <= j, j < Length(xs), xs[j] >= y),
    )


bisect_loop = loop_rule(
    bisect,
    inv=lambda xs, y, lo, hi: And(
        Sorted(xs), 0 <= lo, lo <= hi, hi <= Length(xs), split_at(xs, y, lo, hi)
    ),
    post=lambda xs, y, result: And(
        0 <= result.lo, result.lo <= Length(xs), split_at(xs, y, result.lo, result.lo)
    ),
    decreases=lambda lo, hi: hi - lo,
    by=lambda xs, lo, hi: [sorted_at(xs, (lo + hi) / 2)],
)
bisect_correct = kd.prove(
    ForAll([xs, y], Sorted(xs), split_at(xs, y, bisect(xs, y), bisect(xs, y))),
    by=[bisect.defn, bisect_loop],
)


# Insertion sort. Only that the result is sorted, not that it is a permutation.


@reflect
def place(xs: list[int], y: int) -> int:
    i = 0
    while i < len(xs) and xs[i] < y:
        i += 1
    return i


@reflect
def insert(xs: list[int], y: int) -> list[int]:
    i = place(xs, y)
    return xs[:i] + [y] + xs[i:]


@reflect
def isort(xs: list[int]) -> list[int]:
    out: list[int] = []
    for x in xs:
        out = insert(out, x)
    return out


place_loop = loop_rule(
    place,
    inv=lambda xs, i: And(0 <= i, i <= Length(xs)),
    post=lambda xs, y, i, result: And(
        i <= result.i,
        result.i <= Length(xs),
        Implies(result.i < Length(xs), xs[result.i] >= y),
        ForAll([j], i <= j, j < result.i, xs[j] < y),
    ),
    decreases=lambda xs, i: Length(xs) - i,
)
at = place(xs, y)
place_correct = kd.prove(
    ForAll(
        [xs, y],
        And(
            0 <= at,
            at <= Length(xs),
            Implies(at < Length(xs), xs[at] >= y),
            ForAll([j], 0 <= j, j < at, xs[j] < y),
        ),
    ),
    by=[place_loop, place.defn],
)


@kd.Theorem(ForAll([xs, y], Length(insert(xs, y)) == Length(xs) + 1))
def insert_len(l):
    xs, y = l.fixes()
    l.auto(by=[insert.defn(xs, y), place_correct(xs, y)])


@kd.Theorem(
    ForAll(
        [xs, y, j],
        0 <= j,
        j <= Length(xs),
        insert(xs, y)[j] == If(j < at, xs[j], If(j == at, y, xs[j - 1])),
    )
)
def insert_nth(l):
    xs, y, j = l.fixes()
    l.intros()
    at, out = place(xs, y), insert(xs, y)
    l.have(And(0 <= at, at <= Length(xs)), by=[place_correct(xs, y)])
    before, after = smt.Extract(xs, 0, at), smt.Extract(xs, at, Length(xs) - at)
    l.have(out == before + smt.Unit(y) + after, by=[insert.defn(xs, y)])
    # Together these are slow
    l.have(Implies(j < at, out[j] == xs[j]), by=[])
    l.have(Implies(j == at, out[j] == y), by=[])
    l.have(Implies(j > at, out[j] == xs[j - 1]), by=[])
    l.auto()


@kd.Theorem(
    ForAll(
        [xs, y, i, j],
        Sorted(xs),
        0 <= i,
        i <= j,
        j <= Length(xs),
        insert(xs, y)[i] <= insert(xs, y)[j],
    )
)
def insert_le(l):
    xs, y, i, j = l.fixes()
    l.intros()
    at = place(xs, y)
    out = insert(xs, y)
    l.have(And(0 <= at, at <= Length(xs)), by=[place_correct(xs, y)])
    l.have(Implies(i < at, xs[i] < y), by=[place_correct(xs, y)])
    l.have(
        Implies(at < j, y <= xs[j - 1]),
        by=[place_correct(xs, y), sorted_le(xs, at, j - 1)],
    )
    l.have(
        out[i] == If(i < at, xs[i], If(i == at, y, xs[i - 1])),
        by=[insert_nth(xs, y, i)],
    )
    l.have(
        out[j] == If(j < at, xs[j], If(j == at, y, xs[j - 1])),
        by=[insert_nth(xs, y, j)],
    )
    l.auto(by=[sorted_le(xs, i, j), sorted_le(xs, i - 1, j - 1)])


@kd.Theorem(ForAll([xs, y], Sorted(xs), Sorted(insert(xs, y))))
def insert_sorted(l):
    xs, y = l.fixes()
    l.intros()
    unfold = Sorted.defn(insert(xs, y))
    l.newgoal(unfold.thm.arg(1), by=[unfold])
    i, j = l.fixes()
    l.intros()
    l.auto(by=[insert_le(xs, y, i, j), insert_len(xs, y)])


isort_loop = loop_rule(
    isort,
    inv=lambda out: Sorted(out),
    post=lambda result: Sorted(result.out),
    decreases=lambda x_rest: Length(x_rest),
    by=lambda out, x_rest: [insert_sorted(out, x_rest[0])],
)
isort_sorted = kd.prove(
    ForAll([xs], Sorted(isort(xs))),
    by=[isort.defn, isort_loop, Sorted.defn(smt.Empty(xs.sort()))],
)
