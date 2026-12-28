"""
Reflection is trusted, not proved, so compare the definitions with the Python they came from.
"""

import builtins
import dataclasses
import functools
import itertools
import re
import linecache
import math
import runpy
import types
import typing
from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass, replace
from types import SimpleNamespace
from typing import Annotated, Optional

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import seq
from kdrag.contrib.reflect2 import reflect, store
from kdrag.contrib.wasm import WasmFunction, WasmTrap

Int, Bool = smt.IntSort(), smt.BoolSort()
type Byte = Annotated[int, smt.BitVecSort(8)]
Fun = Callable[[int], int]

INTS = range(-4, 5)
LISTS = [list(xs) for n in range(4) for xs in itertools.product((-1, 0, 2), repeat=n)]


def lower(v, sort):
    if isinstance(v, tuple):
        mk = sort.constructor(0)
        return mk(*[lower(x, mk.domain(i)) for i, x in enumerate(v)])
    if isinstance(v, str):
        # Not StringVal, which reads escapes
        return sum([smt.Unit(smt.CharVal(ord(c))) for c in v], smt.StringVal(""))
    return kd.cast.cast(sort, v)


def evaluate(t):
    while True:
        t1 = smt.simplify(kd.rewrite.unfold(t))
        if t1.eq(t):
            return t
        t = t1


def agree(f, on):
    """Reflect f and evaluate its definition wherever the Python returns a value."""
    fun = reflect(f)
    sorts = [fun.domain(i) for i in range(fun.arity())]
    for args in on:
        try:
            want = f(*args)
        except (ZeroDivisionError, IndexError):
            continue
        t = fun.decl(*[lower(v, s) for v, s in zip(args, sorts)])
        got = evaluate(t)
        assert smt.is_true(smt.simplify(got == lower(want, fun.range()))), (args, want)
    return fun


def test_return_in_loop():
    def after(xs: list[int], n: int) -> int:
        """What follows the loop uses and changes variables, and loops again."""
        k, unused = 10, 7  # noqa: F841
        for x in xs:
            if x == n:
                return k
            if x < 0:
                k += 1
                continue
            if x > n:
                break
            k += x
        k *= 2
        for x in xs:
            k += x
        return k + n

    def twice(xs: list[int], n: int) -> int:
        seen = 0
        for x in xs:
            if x == n:
                return seen
            seen += 1
        for x in xs:
            if x > n:
                return -x
        return seen + 100

    def branches(xs: list[int], n: int) -> int:
        """The loop is reached twice, with different values."""
        k = 0
        if n > 0:
            k = n
        elif n < -2:
            return -1
        for x in xs:
            match x:
                case 0:
                    return k
                case _:
                    k += x
        return -k

    def in_branch(xs: list[int], n: int) -> int:
        if n > 0:
            for x in xs:
                if x == n:
                    return 1
        else:
            n = -n
        return n

    def inner_loop(xs: list[int], n: int) -> int:
        for x in xs:
            t = 0
            for y in xs:
                t += y
            if t + x > n:
                return t
        return n

    def unbound_before(xs: list[int], n: int) -> int:
        if n > 0:
            tmp = 1
            if n == 5:
                return tmp
        for x in xs:
            if x == n:
                return x
        return 0

    for f in (after, twice, branches, in_branch, inner_loop, unbound_before):
        agree(f, on=itertools.product(LISTS, INTS))

    def is_prime(n: int) -> bool:
        for i in range(2, n):
            if n % i == 0:
                return False
        return n > 1

    assert agree(is_prime, on=[(n,) for n in range(12)]).agrees(11)


def test_while_true():
    """Only `break` and `return` leave it, so nothing need follow it, and what is bound before a `break` stays."""

    def multiple(n: int) -> int:
        while True:
            if n % 5 == 0:
                return n
            n += 1

    def at_once() -> int:
        while True:
            return 3

    def bound_inside(n: int) -> int:
        while True:
            y = n * 2
            if y > 10:
                break
            if n < -3:
                return 0
            n += 1
        return y + n

    agree(multiple, on=[(n,) for n in INTS])
    agree(at_once, on=[()])
    agree(bound_inside, on=[(n,) for n in INTS])


def test_div_mod():
    def divs(x: int, y: int) -> tuple[int, int]:
        return x // y, x % y

    def by_literals(x: int) -> tuple[int, int]:
        return x // 3 + x % 3, x // -3 + x % -3

    agree(divs, on=itertools.product(INTS, INTS))
    agree(by_literals, on=[(x,) for x in INTS])


def test_operators():
    def ints(x: int, y: int) -> int:
        return (-x if x < y <= 3 else abs(y) ** 2) + min(x, y) * 2 - max(x, 1)

    def bools(x: int, y: int) -> bool:
        return x == y or not (x > 0 and y != 2) and x >= -1

    pairs = list(itertools.product(INTS, INTS))
    agree(ints, on=pairs)
    agree(bools, on=pairs)


def test_sequences():
    def index(xs: list[int], i: int) -> int:
        return xs[i] + xs[-1] + len(xs)

    def slices(xs: list[int], i: int, j: int) -> list[int]:
        return xs[i:j] + xs[:i] + xs[j:] + [i] + xs[1:-1] + xs[-2:] + ([i] + [j])

    def member(xs: list[int], i: int) -> bool:
        return i in xs and i + 1 not in xs

    agree(index, on=itertools.product(LISTS, INTS))
    agree(slices, on=itertools.product(LISTS[::3], INTS, INTS))

    def literals(xs: list[int], i: int) -> bool:
        return i in (1, len(xs)) or i in [-1] or i not in (0, 1, 2) and i in ()

    agree(member, on=itertools.product(LISTS, INTS))
    agree(literals, on=itertools.product(LISTS, INTS))


def test_loops():
    def isqrt(n: int) -> int:
        lo, hi = 0, n + 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid * mid <= n:
                lo = mid
            else:
                hi = mid
        return lo

    def nested(n: int) -> int:
        """The inner loop is a function of its own, and `i` is reassigned."""
        acc = 0
        for i in range(n):
            for j in range(i, -1, -2):
                acc += i * j
            i = 100
        return acc

    def exits(xs: list[int]) -> int:
        """`if` before a loop, continue, break, and the list rebound while it is iterated."""
        total, xs0 = 0, xs
        if len(xs) > 2:
            total = 10
        for x in xs:
            xs = []
            if x < 0:
                continue
            total += x
            if total > 11:
                break
        return total + len(xs) + len(xs0)

    def repeat(xs: list[int], n: int) -> list[int]:
        out = xs[:0]
        while n > 0:
            out, n = out + xs, n - 1
        return out

    def bounds(n: int) -> int:
        """Python evaluates the bounds once."""
        m = 0
        for i in range(n):
            n, m = n + 1, m + i
        return n * 100 + m

    def bound_by_branch(n: int) -> int:
        """Two ways to reach one loop, one of them with a known bound."""
        if n > 5:
            m = 3
        elif n > 0:
            m = n
        else:
            return 0
        total = 0
        for i in range(m):
            total += i + 1
        return total

    def literal_bound(n: int) -> int:
        total = n
        for i in range(4):
            total += i
        return total

    agree(bounds, on=[(n,) for n in range(-1, 6)])
    agree(bound_by_branch, on=[(n,) for n in range(-1, 9)])
    agree(isqrt, on=[(n,) for n in range(20)])
    agree(repeat, on=itertools.product(LISTS[:5], INTS))
    assert len(agree(nested, on=[(n,) for n in range(-1, 6)]).loops) == 2
    # A loop has the same parameters however its bound is written
    assert [v.decl().name() for v in reflect(literal_bound).loop_params[0]] == [
        "total",
        "i!stop",
        "i",
    ]
    # Both branches of the `if` share the loop
    assert len(agree(exits, on=[(xs,) for xs in LISTS]).loops) == 1


def test_ways_to_a_loop():
    """A loop does not take a variable that only some of the ways there bind."""

    def bound_first(xs: list[int], n: int) -> int:
        total = 0
        if n > 0:
            y = 5
        elif n < -2:
            return 7
        for x in xs:
            y = x + 1
            total += y
        return total

    def bound_last(xs: list[int], n: int) -> int:
        total = 0
        if n <= 0:
            if n < -2:
                return 7
        else:
            y = 5
        for x in xs:
            y = x + 1
            total += y
        return total

    def inner_target(xs: list[int], n: int) -> int:
        j = total = n
        for x in xs:
            for j in range(3):
                if j == n:
                    break
                total += j * x
        return total

    arities = [
        [loop.arity() for loop in agree(f, on=on).loops]
        for f in (bound_first, bound_last, inner_target)
        for on in [list(itertools.product(LISTS[::4], INTS))]
    ]
    assert arities == [[2], [2], [3, 5]]


def test_failure_defines_nothing():
    def retried(n: int) -> int:
        total = 0
        for i in range(n):
            total += i
        return total / 2

    with pytest.raises(SyntaxError, match="use `//`"):
        reflect(retried)

    # Its loop has the name that the first one would have had
    def retried(n: int) -> int:
        total = 1
        for i in range(n):
            total += 2 * i
        return total

    agree(retried, on=[(n,) for n in INTS])


free = smt.Int("x")  # the name of a parameter below


def test_binders_do_not_capture():
    @reflect
    def plus(x: int) -> int:
        return x + free

    @reflect
    def adder(y: int) -> Fun:
        return lambda x: x + y + free

    @reflect
    def repeat(x: int, n: int) -> int:
        for i in range(n):
            x += free
        return x

    @reflect
    def shadow(x: int) -> Callable[[int], Fun]:
        return lambda x: lambda x: x

    y, z = smt.Ints("y z")
    kd.prove(plus(y) == y + free, by=[plus.defn])
    kd.prove(adder(y)[z] == z + y + free, by=[adder.defn])
    kd.prove(shadow(y)[y][z] == z, by=[shadow.defn])
    loop, vs = repeat.loops[0], repeat.loop_params[0]
    assert vs[0].decl().name() == "x_"
    kd.prove(loop(y, 1, 0) == y + free, by=[loop.defn])


def test_lambdas_see_no_later_change():
    @reflect
    def call(f: Fun, x: int) -> int:
        return f(x)

    def assigned_later(x: int) -> int:
        f: Fun = lambda y: x + y
        x += 1
        return f(0)

    def loop_target(xs: list[int]) -> int:
        f: Fun = lambda y: y
        for x in xs:
            f = lambda y: x + y  # noqa: E731
        return f(0)

    def nested(x: int) -> int:
        f: Callable[[int], Fun] = lambda y: lambda z: x + y + z
        x = 5
        return f(1)(2)

    def matched_later(p: tuple[int, int]) -> int:
        a, b = p
        f: Fun = lambda y: a + y
        match b:
            case a:
                return f(a)

    def passed_down(xs: list[int]) -> int:
        """The rule does not depend on where the lambda goes."""
        total = 0
        for x in xs:
            total = total + call(lambda y: x * y, 2)
        return total

    def comprehension_target(xs: list[int]) -> int:
        return len([call(lambda y: x * y, 2) for x in xs])

    def iterated_over(x: int) -> int:
        """The first `x` is the parameter, although the comprehension has its own."""
        f: Fun = lambda y: len([x for x in [x, y]])
        x += 1
        return f(x)

    for f in [
        comprehension_target,
        iterated_over,
        passed_down,
        assigned_later,
        loop_target,
        nested,
        matched_later,
    ]:
        with pytest.raises(SyntaxError, match="may change after it"):
            reflect(f)

    # These cannot see a change
    def assigned_once(x: int) -> int:
        z = x + 1
        f: Fun = lambda y: z + y
        return f(0)

    def own_parameter(x: int) -> int:
        f: Fun = lambda x: x + 1
        x = f(x)
        return x

    def own_target(x: int) -> int:
        f: Callable[[list[int]], list[int]] = lambda ys: [x + 1 for x in ys if x > 0]
        x += 1
        return len(f([x, -1]))

    def in_a_loop(xs: list[int], n: int) -> int:
        total = 0
        for x in xs:
            total = total + call(lambda y: n * y, x)
        return total

    agree(assigned_once, on=[(7,)])
    agree(own_parameter, on=[(7,)])
    agree(own_target, on=[(7,)])
    agree(in_a_loop, on=[(xs, 3) for xs in LISTS[::5]])


def test_underscore_is_a_variable():
    def assigned(_: int) -> int:
        _ = 10
        return _

    def targets(xs: list[int]) -> int:
        total, _ = 0, True
        for _ in xs:
            total += _
        _, y = total, 2
        match y:
            case 3:
                return 0
            case _:
                return _ + y

    agree(assigned, on=[(4,)])
    agree(targets, on=[(xs,) for xs in LISTS[::5]])


def test_other_decorator():
    def add_one(f):
        @functools.wraps(f)
        def wrapper(x):
            return f(x) + 1

        return wrapper

    with pytest.raises(SyntaxError, match="innermost decorator"):

        @reflect
        @add_one
        def decorated(x: int) -> int:
            return x


BV8 = smt.BitVecSort(8)


def test_annotations_of_variables():
    def scale(xs: list[Byte], n: int) -> list[Byte]:
        f: Callable[[int], bool] = lambda x: x != n
        out: list[Byte] = []
        total: Byte = 0
        for x in xs:
            if f(len(out)):
                total += x
                out = out + [total]
        return out

    agree(scale, on=[([1, 2, 3], 9), ([1, 2, 3], 0), ([], 0)])


def test_long_list():
    @reflect
    def running(xs: list[int]) -> list[int]:
        total = 0
        out: list[int] = []
        for x in xs:
            total += x
            out = out + [total]
        return out

    assert running.agrees(list(range(600)))


def test_match():
    def total(xs: list[int]) -> int:
        match xs:
            case []:
                return 0
            case [x]:
                return x
            case [1 | 2, 0, *rest]:
                return total(rest)
            case [x, *rest]:
                return x + total(rest)

    def zeros(x: int, y: int) -> tuple[int, int]:
        match x, y:
            case (0, _) | (_, 0):
                x = 7
            case (a, 1 | 2 as b):
                return a, b
        return y, x

    def uncovered(xs: list[int]) -> int:
        """Without a case for `[_]` it can go on after the match."""
        match xs:
            case []:
                return 0
            case [x, _, *_]:
                return x
        return -1

    agree(uncovered, on=[(xs,) for xs in LISTS])
    agree(total, on=[(xs,) for xs in LISTS])
    agree(zeros, on=itertools.product(INTS, INTS))


def test_guards():
    def sign(xs: list[int]) -> int:
        match xs:
            case [x, *_] if x > 0:
                return x
            case [x, y, *_] if x < y and y > 2:
                return y
            case []:
                return -1
            case [x, *_]:
                return x - 10

    def goes_on(x: int, y: int) -> int:
        """No case may apply. Assigns in one, instead of a return"""
        match x, y:
            case (1, b) if b > 1:
                y = b + 5
            case (a, _) if a == y:
                y = 7
        return y

    def none_with_guard(n: int | None, b: bool) -> int:
        """After `case None if b`, `n` can still be None"""
        match n:
            case None if b:
                return 1
            case None:
                return 2
            case m if b:
                return m
            case m:
                return m + 10

    def narrows(n: int | None, x: int) -> int:
        match x:
            case 0 if n is not None:
                return n
            case _:
                return x

    agree(sign, on=[(xs,) for xs in LISTS])
    agree(goes_on, on=itertools.product(INTS, INTS))
    f, g = reflect(none_with_guard), reflect(narrows)
    assert all(f.agrees(n, b) for n in NONE_OR_INT for b in (True, False))
    assert all(g.agrees(n, x) for n in NONE_OR_INT for x in INTS)


def test_branches_merge(tmp_path):
    def signs(x: int, y: int) -> int:
        a = b = 0
        if x > 0:
            a = 1
            for i in range(x):
                b += y
        elif y > 0:
            tmp = x * y
            a, b = tmp, -1
        if a == b:
            return 7
        if y < 0:
            b = b - a
        return a * 10 + b

    agree(signs, on=itertools.product(INTS, INTS))

    # Sixteen `if`s in a row. One copy of the rest per branch would be 65536 copies.
    source = "def many(x: int) -> int:\n    y = 0\n"
    for i in range(16):
        source += f"    if x > {i}:\n        y = y * 2 + {i}\n"
    path = tmp_path / "many.py"
    path.write_text(source + "    return y\n")
    many = runpy.run_path(str(path))["many"]
    agree(many, on=[(-1,), (5,), (20,)])


def test_names_are_resolved():
    def outer(range):
        def shadowed(n: int) -> int:
            total = 0
            for i in range(n):
                total += i
            return total

        return shadowed

    with pytest.raises(SyntaxError, match="not a reflected"):
        reflect(outer(lambda n: [10, 10]))

    class Wrong:
        R2Point = int

    def named(p: R2Point) -> int:
        match p:
            case Wrong.R2Point(x, _):
                return x
        return 0

    with pytest.raises(SyntaxError, match="not a constructor pattern"):
        reflect(named)


@dataclass(frozen=True)
class R2Nil:
    pass


@dataclass(frozen=True)
class R2Branch:
    left: "R2Bin"
    val: int
    right: "R2Bin"


type R2Bin = R2Nil | R2Branch


def test_datatypes_and_calls():
    @reflect
    def tree_map(t: R2Bin, f: Fun) -> R2Bin:
        match t:
            case R2Nil():
                return R2Nil()
            case R2Branch(l, x, r):
                return R2Branch(tree_map(l, f), f(x), tree_map(r, f))

    @reflect
    def add(t: R2Bin, n: int) -> R2Bin:
        return tree_map(t, lambda x: x + n)

    assert add.agrees(R2Branch(R2Nil(), 1, R2Nil()), 2)
    T, x = smt.sort_of(R2Bin), smt.Int("x")
    one = T.R2Branch(T.R2Nil, x, T.R2Nil)
    kd.prove(T.R2Branch_val(add(one, 2)) == x + 2, by=[add.defn, tree_map.defn])


def test_reflected_callbacks():
    @reflect
    def all_upto(n: int, p: Callable[[int], bool]) -> bool:
        if n <= 0:
            return True
        if all_upto(n - 1, p):
            return p(n)
        return False

    @reflect
    def small(x: int) -> bool:
        return x < 3

    # The recursive call passes `small` along and runs as Python
    assert all_upto(2, small) is True and all_upto(3, small) is False
    assert all(all_upto.agrees(n, small) for n in range(5))
    n = smt.Int("n")
    assert all_upto(n, small).decl().eq(all_upto.decl)
    assert smt.is_bool(all_upto.term(2, small))


@dataclass(frozen=True)
class R2CPU:
    pc: Byte
    acc: Byte


def test_updates():
    @reflect
    def swap_then_read(f: Fun, i: int, j: int) -> int:
        f, old = store(f, i, f(j)), f(i)
        f = store(f, j, old)
        return f(i) - ~f(j)

    @reflect
    def poly(x: int) -> int:
        return 7 if x == 1 else x * x + 1

    for i, j in itertools.product(range(3), repeat=2):
        assert swap_then_read.agrees(poly, i, j)
    # Python would run it on a term, and take one side of its `if`
    with pytest.raises(TypeError, match="Reflect"):
        swap_then_read.agrees(lambda x: 7 if x == 1 else x, 0, 1)

    @reflect
    def step(s: R2CPU) -> R2CPU:
        return replace(R2CPU(s.pc + 1, 0), acc=~s.acc)

    s = smt.Const("s", smt.sort_of(R2CPU))
    kd.prove(step(step(s)).acc == s.acc, by=[step.defn])


def dict_ops(d: dict[int, bool], k: int) -> tuple[bool, bool, bool, bool, bool, int]:
    e = d | {k: True, 2: False}
    e = e | {2: k in d}
    new: dict[int, bool] = {}
    for x in range(k):
        new = new | {x: e.get(x, False)}
    other = {k: 5} if k in new else {0: k}
    return d.get(k, k > 0), k in e, 3 not in e, e[2], len([k]) in new, other.get(k, 7)


def test_dicts():
    f = reflect(dict_ops)
    # A key with the value False is still in the dict
    for d, k in itertools.product([{}, {1: False}, {1: True, 3: False}], range(4)):
        assert f.agrees(d, k)

    @reflect
    def lookup(d: dict[int, int], k: int) -> int:
        return d[k]

    assert lookup.agrees({1: 7, 2: 8}, 1)
    with pytest.raises(KeyError):
        lookup({1: 7}, 2)
    with pytest.raises(WasmTrap):
        WasmFunction([], lookup.term({1: 7}, 2))()
    with pytest.raises(smt.Z3Exception):  # in Python it has a value at 2
        lookup.term(defaultdict(int), 2)


n = 10


def test_comprehensions():
    def shadows(xs: list[int], k: int) -> list[int]:
        # The first `xs` is the parameter, and each other is an element. The last `n` is the global.
        positive = [xs > 0 for xs in xs if xs != k]
        return [len(positive)] + [n for n in [k]] + xs + [n]

    def in_a_loop(xs: list[int], k: int) -> list[int]:
        x, out = k, [k]
        for y in xs:
            out = out + [x for x in xs if x == y]
        return out + [x]

    def nested(xs: list[int], k: int) -> list[int]:
        return [len([y for y in xs if y < x]) for x in xs if x > 0 if x != k]

    def pairs(xs: list[int], k: int) -> list[int]:
        ps = [(x, x + k) for x in xs]
        return [a * b for a, b in ps if a != 0]

    def annotated(xs: list[int], k: int) -> list[int]:
        yss: list[list[int]] = [[] for x in xs]
        return [len(ys) + k for ys in yss]

    @reflect
    def of_entry(d: dict[int, list[int]], k: int) -> list[int]:
        return [x + 1 for x in d.get(k, [])]

    assert of_entry.agrees({1: [2, 3]}, 1) and of_entry.agrees({1: [2, 3]}, 2)

    def quantified(xs: list[int], k: int) -> bool:
        bs = [x == k for x in xs]
        return any(bs) and all([x >= 0 for x in xs])

    for f in shadows, in_a_loop, nested, pairs, annotated, quantified:
        fun = agree(f, on=itertools.product(LISTS[::3], (-1, 0, 2)))
        for xs in LISTS[::9]:
            assert fun.agrees(xs, 2), (f, xs)


def test_comprehension_proof():
    @reflect
    def larger(xs: list[int], k: int) -> list[int]:
        return [x for x in xs if x > k]

    @reflect
    def all_larger(xs: list[int], k: int) -> bool:
        return all([x > k for x in xs])

    xs = smt.Const("xs", smt.sort_of(list[int]))
    k, i = smt.Ints("k i")

    @kd.Theorem(smt.ForAll([xs, k], all_larger(larger(xs, k), k)))
    def all_larger_larger(l):
        l.fixes()
        l.unfold(all_larger.decl, larger.decl)
        l.auto(by=[seq.all_filter(Int)])

    # What `all` says about one element. With `all_larger.defn` in `by`, z3 finds this only sometimes.
    in_range = smt.And(i >= 0, i < smt.Length(xs))

    @kd.Theorem(smt.ForAll([xs, k, i], in_range, all_larger(xs, k), xs[i] > k))
    def larger_of_all_larger(l):
        l.fixes()
        l.unfold(all_larger.decl)
        l.auto(by=[seq.all_map_iff(Int)])


def test_dict_proof():
    @reflect
    def insert(d: dict[int, int], k: int, v: int) -> dict[int, int]:
        return d | {k: v}

    d = smt.Const("d", smt.sort_of(dict[int, int]))
    j, k, v, w = smt.Ints("j k v w")
    swapped = insert(insert(d, k, w), j, v)
    kd.prove(
        smt.ForAll(
            [d, j, k, v, w],
            smt.Implies(j != k, insert(insert(d, j, v), k, w) == swapped),
        ),
        by=[insert.defn],
    )


def test_python_term_and_wasm_calls():
    @reflect
    def fib(n: int) -> int:
        return n if n < 2 else fib(n - 1) + fib(n - 2)

    n = smt.Int("n")
    assert fib(n).eq(fib.decl(n)) and fib.term(3).eq(fib.decl(3))
    with pytest.raises(TypeError, match="takes 1 arguments"):
        fib.term(1, 2)
    assert [fib(i) for i in range(10)] == [fib.wasm(i) for i in range(10)]

    @reflect
    def split(xs: list[int], y: int) -> tuple[list[int], int]:
        count = 0
        below: list[int] = []
        for x in xs:
            if x < y:
                below = below + [x]
                count += 1
        below, count = below + xs[count:], count // -2
        return below, count

    assert split([3, 1, 2], 3) == ([1, 2, 2], -1)
    # A list next to a term, and a term in a list
    assert split([3, 1], n).eq(split.term([3, 1], n))
    kd.prove(split.term([n], n)[1] == 0, by=[split.defn, split.loops[0].defn])
    assert all(split.agrees(xs, 1) for xs in LISTS[::4])

    @reflect
    def less(x: Byte, y: Byte) -> bool:
        return x < y

    @reflect
    def inc(x: Byte) -> Byte:
        return x + 1

    assert less.agrees(1, 2) and less.agrees(1, -100)
    # Overflow is where the definition and the Python differ
    assert inc.wasm(127) == -128
    with pytest.raises(OverflowError, match="128 does not fit"):
        inc.agrees(127)
    for run in (inc.wasm, inc.term, inc.agrees):
        with pytest.raises(TypeError, match="requires an int"):
            run(1.5)
        for x in (128, -129):
            with pytest.raises(OverflowError, match="from -128 to 127"):
                run(x)


def test_bitvecs_are_signed():
    """Where nothing overflows, a BitVec does what an int does."""

    def bits(x: Byte, y: Byte) -> tuple[Byte, Byte, Byte, Byte, Byte]:
        return ~x, x & y, x | y, x ^ y, x >> (y & 7)

    def order(x: Byte, y: Byte) -> tuple[bool, bool, Byte, Byte, bool]:
        return x < y, x >= y, min(x, y), max(x, y), x == -128

    def magnitude(x: Byte) -> Byte:
        return abs(x) if x != -128 else 0

    edges = [-128, -127, -100, -1, 0, 1, 100, 127]
    for f in (bits, order):
        agree(f, on=list(itertools.product(edges, repeat=2)))
    fun = agree(magnitude, on=[(x,) for x in edges])
    assert [fun.wasm(x) for x in edges] == [magnitude(x) for x in edges]


def test_loop_proof():
    """A loop is a function of its state, so its invariant is an ordinary lemma about that function."""

    @reflect
    def gauss(n: int) -> int:
        acc = 0
        for i in range(n + 1):
            acc += i
        return acc

    loop, (acc, stop, i), k = gauss.loops[0], gauss.loop_params[0], smt.Int("k")

    @kd.Theorem(
        smt.ForAll(
            [k],
            k >= 0,
            smt.ForAll(
                [acc, i],
                stop - i == k,
                2 * loop(acc, stop, i) == 2 * acc + stop * (stop - 1) - i * (i - 1),
            ),
        )
    )
    def loop_eq(l):
        k = l.fix()
        l.induct(k)
        l.auto(by=[loop.defn])
        l.auto(by=[loop.defn])
        l.auto(by=[loop.defn])

    assert isinstance(loop_eq, kd.Proof)


def no_annotation(x) -> int:
    return x


def no_result(x: int):
    return x


def sort_parameter(x: BV8) -> int:
    return 0


def float_result(x: int) -> float:
    return x


def set_parameter(x: set[int]) -> int:
    return 0


def no_return(x: int) -> int:
    if x > 0:
        return x


def float_div(x: int) -> int:
    return x / 2


def unbound(x: int) -> int:
    n = 0
    for i in range(x):
        n += 1
    return i


def not_reflected(x: int) -> int:
    return agree(x)


def read_in_loop(x: int) -> int:
    if x > 0:
        y = 5
    elif x < -5:
        return 7
    for i in range(x):
        x += y
        y = i
    return x


def undeclared_member(x: int) -> int:
    return 1 if undeclared in () else 0  # noqa: F821


def bare_empty(x: int) -> int:
    xs = []
    return len(xs)


def returned_empty(x: int) -> int:
    xs = []
    return xs


def only_guards(x: int) -> int:
    match x:
        case y if y > 2:
            return y
        case y if y <= 2:
            return 0


def guarded_constructor(xs: list[int]) -> int:
    match xs:
        case []:
            return 0
        case [x, *_] if x > 2:
            return x


def guard_changes(x: int) -> int:
    y = 0
    match x:
        case y if y > 2:
            return 1
        case _:
            return y  # x in Python


def missing_case(x: int) -> int:
    match [x]:
        case [y, *_]:
            return y


@dataclass(frozen=True)
class R2Sample:
    value: float


def equal_float_lists(x: float) -> bool:
    return [x] == [x]


def float_in_list(x: float) -> bool:
    return x in [0.0, 1.0]


def float_case(x: float) -> bool:
    match x:
        case 0.0:
            return True
        case _:
            return False


def float_key(d: dict[float, int]) -> bool:
    return 0.0 in d


def stores_at_float(f: Callable[[float], int], x: float) -> int:
    return store(f, 0.0, 1)(x)


def equal_structs_of_floats(x: R2Sample, y: R2Sample) -> bool:
    return x == y


def mask_of_sign(x: Byte) -> bool:
    return x & 0x80 != 0


def case_above_byte(x: Byte) -> int:
    match x:
        case 200:
            return 1
        case _:
            return 0


def adds_int_to_float(x: float) -> float:
    return x + 1


def undefined_local(x: int) -> int:
    y: Undefined = x  # noqa: F821
    return y


def sort_local(x: int) -> int:
    y: BV8 = 1
    return x


def set_local(x: int) -> int:
    y: set[int] = x
    return x


def equal_functions(x: int) -> int:
    f: Fun = lambda y: x + y
    g: Fun = lambda y: x + y
    return 1 if f == g else 0


def unequal_functions(x: int) -> int:
    f: Fun = lambda y: x + y
    return 1 if (x, f) != (x, f) else 0


def function_in_literal(x: int) -> int:
    f: Fun = lambda y: x + y
    return 1 if f in (f, f) else 0


def function_in_list(x: int) -> int:
    f: Fun = lambda y: x + y
    fs = [f]
    return 1 if f not in fs else 0


def truthy(x: int) -> int:
    return 1 if x else 0


def grows(x: int) -> int:
    xs = [x]
    xs += [1]
    return len(xs)


def variable_step(x: int) -> int:
    step = 1 if x > 0 else 2
    for i in range(x, 0, step):
        x = i
    return x


def step_by_branch(x: int) -> int:
    if x > 5:
        step = 1
    elif x > 0:
        step = -1
    else:
        return 0
    for i in range(0, x, step):
        x = i
    return x


def two_sorts(x: int) -> int:
    if x > 0:
        y = 1
    else:
        y = True
    return x


def no_field(x: int) -> int:
    return replace(HintPoint(x, x), y=1).px


def replaces_int(x: int) -> int:
    return replace(x)


def replaces_tuple(x: int) -> int:
    return replace((x, x), _0=1)[0]


def replaces_nothing(x: int) -> int:
    return replace()


def calls_by_keyword(x: int) -> int:
    return max(x, 1, key=x)


def appends(x: int) -> int:
    out = [x]
    for i in range(x):
        out.append(i + 1)
    return len(out)


def sets_nested_item(x: int) -> int:
    xs = [[x]]
    xs[0][0] = 1
    return xs[0][0]


def sets_slice(x: int) -> int:
    xs = [x]
    xs[0:1] = [1]
    return xs[0]


def sets_entry(x: int) -> int:
    d = {x: 1}
    d[x] = 2
    return d[x]


def bare_empty_dict(x: int) -> int:
    d = {}
    return x


def unpacks(x: int) -> int:
    d = {x: 1}
    return {0: 1, **d}[x]


def unions(x: int) -> int:
    d = {x: 1}
    return (d | d)[x]


def get_or_none(x: int) -> int:
    return {x: 1}.get(x)


def equal_dicts(x: int) -> int:
    return 1 if {x: 1} == {x: 2} else 0


def function_key(x: int) -> int:
    f: Fun = lambda y: x + y
    return 1 if f in {f: 1} else 0


def adds_entry_to_int(x: int) -> int:
    return x | {x: 1}


def sorts_in_place(x: int) -> int:
    xs = [x]
    xs.sort()
    return xs[0]


def sets_negated_index(x: int) -> int:
    xs = [x]
    xs[-x] = 1
    return xs[0]


def sets_unknown_field(x: int) -> int:
    p = HintPoint(x, x)
    p.pz = 1
    return p.px


def sets_computed_index(x: int) -> int:
    xs = [x]
    xs[1 - 2] = 1
    return xs[0]


def extends_by_tuple(x: int) -> int:
    xs = [x]
    xs.extend((1, 2))
    return xs[0]


def updates_by_dict(x: int) -> int:
    d = {x: 1}
    e = {x: 2}
    d.update(e)
    return d[x]


def adds_tuple(x: int) -> int:
    xs = [x]
    xs += (1, 2)
    return xs[0]


def unreachable_yield(x: int) -> int:
    return x + 1
    yield x


def unreachable_yield_value(x: int) -> int:
    return x + 1
    y = yield x  # noqa: F841


def loops_over_missing(x: int) -> int:
    for i in itertools.rang(x):
        x += i
    return x


def loops_over_copy(x: int) -> int:
    xs = [x]
    for y in xs.copy():
        x += y
    return x


def sums(x: int) -> int:
    return sum([x])


def generates(x: int) -> int:
    return len(y for y in [x])


def two_fors(x: int) -> int:
    return len([z for y in [x] for z in [y]])


def any_of_generator(x: int) -> bool:
    return any(10 // y == 10 for y in [1, x])


def any_int(x: int) -> int:
    return 1 if any([x]) else 0


def comprehends_int(x: int) -> int:
    return len([y for y in x])


def len_of_two(x: int) -> int:
    return len([x], [x])


n = 10


def keyword_only(x: int) -> int:
    f: Fun = lambda y, *, n=3: y + n
    return f(x)


def with_default(x: int) -> int:
    f: Callable[[int, int], int] = lambda y, n=3: y + n
    return f(x, x)


def return_in_nested_loop(x: int) -> int:
    for i in range(x):
        while x > i:
            return i
    return x


def no_return_after_loop(x: int) -> int:
    for i in range(x):
        if i > 2:
            return i


def target_after_loop(x: int) -> int:
    for i in range(x):
        if i > 2:
            return x
    return i


def recurses_in_loop(x: int) -> int:
    t = 0
    for i in range(x):
        t += recurses_in_loop(i)
    return t


def recurses_after_loop(x: int) -> int:
    for i in range(x):
        if i * i == x:
            return i
    return recurses_after_loop(x - 1) if x > 0 else 0


@pytest.mark.parametrize(
    "f, msg",
    [
        (no_annotation, "annotate `x` with its type"),
        (no_result, "annotate the result"),
        (sort_parameter, "not a Python type; use `Annotated`"),
        (float_result, "has sort Int, expected FPSort"),
        (set_parameter, "not supported; use `Annotated`"),
        (no_return, "may reach its end"),
        (float_div, "use `//`"),
        (unbound, "`i` may be unbound"),
        (not_reflected, "not a reflected"),
        (read_in_loop, "`y` may be unbound here"),
        (undeclared_member, "`undeclared` is not defined"),
        (bare_empty, "annotate"),
        (only_guards, "the others must cover all values"),
        (guarded_constructor, "the others must cover all values"),
        (guard_changes, "if the guard fails, `y` has already changed"),
        (missing_case, "may reach its end"),
        (returned_empty, "annotate"),
        (equal_float_lists, "floats can only be compared directly"),
        (float_in_list, "floats can only be compared directly"),
        (float_case, "floats can only be compared directly"),
        (float_key, "floats cannot be keys"),
        (stores_at_float, "floats can only be compared directly"),
        (equal_structs_of_floats, "floats can only be compared directly"),
        (mask_of_sign, "128 does not fit in BitVec\\(8\\), from -128 to 127"),
        (case_above_byte, "200 does not fit"),
        (adds_int_to_float, "has sort Int, expected FPSort"),
        (undefined_local, "define it at module level"),
        (sort_local, "not a Python type; use `Annotated`"),
        (set_local, "not supported; use `Annotated`"),
        (equal_functions, "functions and dicts cannot be compared"),
        (unequal_functions, "functions and dicts cannot be compared"),
        (function_in_literal, "functions and dicts cannot be compared"),
        (function_in_list, "functions and dicts cannot be compared"),
        (truthy, "has sort Int, expected Bool"),
        (grows, r"use `xs = xs \+ \[1\]`"),
        (variable_step, "nonzero literal"),
        (step_by_branch, "nonzero literal"),
        (two_sorts, "`y` has sort Int, expected Bool"),
        (appends, r"use `out = out \+ \[i \+ 1\]`"),
        (sets_entry, r"use `d = d \| \{x: 2\}`"),
        (bare_empty_dict, "annotate"),
        (unpacks, r"`\*\*` is not supported"),
        (unions, "unsupported operator on Array"),
        (get_or_none, "may be None"),
        (equal_dicts, "functions and dicts cannot be compared"),
        (function_key, "functions and floats cannot be keys"),
        (adds_entry_to_int, "cannot add entries to Int"),
        (sets_nested_item, "this changes a value"),
        (sets_slice, "this changes a value"),
        (sorts_in_place, "the value of this is not used"),
        (sets_negated_index, r"use `xs = .*` if `-x >= 0`"),
        (sets_unknown_field, "this changes a value; assign a new one"),
        (sets_computed_index, r"use `xs = .*` if `1 - 2 >= 0`"),
        (extends_by_tuple, r"use `xs = xs \+ ...` with a list"),
        (updates_by_dict, r"use `d = d \| ...` with a dict literal"),
        (adds_tuple, r"use `xs = xs \+ ...` with a list"),
        (unreachable_yield, "generators are not supported"),
        (unreachable_yield_value, "generators are not supported"),
        (loops_over_missing, "no attribute 'rang'"),
        (loops_over_copy, "no attribute 'copy'"),
        (sums, "`sum` is not a reflected"),
        (generates, "not a list"),
        (two_fors, "only one `for`"),
        (any_of_generator, "not a list"),
        (any_int, "`x` has sort Int, expected Bool"),
        (comprehends_int, "cannot loop over Int"),
        (len_of_two, "unsupported arguments of `len`"),
        (keyword_only, "only plain positional"),
        (with_default, "only plain positional"),
        (no_field, "no field `y`"),
        (replaces_int, "`replace` needs a struct, not Int"),
        (replaces_tuple, "`replace` needs a struct, not Tuple2"),
        (replaces_nothing, "unsupported arguments of `replace`"),
        (calls_by_keyword, "keyword arguments are not supported"),
        (return_in_nested_loop, "return inside nested loops"),
        (no_return_after_loop, "may reach its end"),
        (target_after_loop, "`i` may be unbound"),
        (recurses_in_loop, "cannot call itself in a loop"),
        (recurses_after_loop, "cannot call itself in a loop, or after one"),
    ],
)
def test_errors_point_at_the_source(f, msg):
    with pytest.raises(SyntaxError, match=msg) as err:
        reflect(f)
    assert err.value.filename == __file__
    first = f.__code__.co_firstlineno
    assert first <= err.value.lineno < first + 9


@dataclass(frozen=True)
class R2Var:
    name: int


@dataclass(frozen=True)
class R2App:
    f: "R2Term"
    arg: "R2Term"


@dataclass(frozen=True)
class R2Hole:
    pass


type R2Term = R2Var | R2App | R2Hole


@dataclass(frozen=True)
class R2Point:
    x: int
    y: int


@dataclass(frozen=True)
class R2Dot:
    at: R2Point


@dataclass(frozen=True)
class R2Flip:
    shape: "R2Shape"


type R2Points = list[R2Point]
type R2Shape = R2Dot | R2Flip
r2_module = SimpleNamespace(R2App=R2App)


def fill(t: R2Term, new: R2Term) -> R2Term:
    match t:
        case R2Hole():
            return new
        case r2_module.R2App(R2Var(0), R2Hole()):
            return R2Hole()
        case R2App(f, a):
            return r2_module.R2App(fill(f, new), fill(a, new))
        case _:
            return t


def test_dataclasses():
    T = smt.sort_of(R2Term)
    assert smt.sort_of(R2Term) is T
    names = [T.constructor(i).name() for i in range(T.num_constructors())]
    assert names == ["R2Var", "R2App", "R2Hole"]

    filled = reflect(fill)
    small = [R2Var(0), R2Var(1), R2Hole()]
    for t in [*small, *itertools.starmap(R2App, itertools.product(small, repeat=2))]:
        assert filled.agrees(t, R2Var(2))


def test_substitution():
    @reflect
    def r2_subst(t: R2Term, env: dict[int, R2Term]) -> R2Term:
        match t:
            case R2Var(x):
                return env[x] if x in env else t
            case R2App(f, a):
                return R2App(r2_subst(f, env), r2_subst(a, env))
            case R2Hole():
                return t

    t = R2App(R2Var(0), R2App(R2Var(1), R2Hole()))
    assert r2_subst.agrees(t, {})
    assert r2_subst.agrees(t, {0: R2App(R2Var(0), R2Var(1))})


def test_structs():
    P = smt.sort_of(R2Point)
    kd.prove(P(1, 2).x == 1)

    @reflect
    def r2_center(s: R2Shape) -> R2Point:
        match s:
            case R2Dot(p):
                return p
            case R2Flip(t):
                p = r2_center(t)
                return R2Point(p.y, -p.x)

    @reflect
    def r2_sum(p: R2Point) -> int:
        match p:
            case R2Point(x, y):
                return x + y

    assert r2_center.agrees(R2Flip(R2Flip(R2Dot(R2Point(1, 2)))))
    assert r2_sum.agrees(R2Point(1, 2))

    @reflect
    def r2_swap(p: R2Point) -> R2Point:
        """Every part reads the fields as they were."""
        return dataclasses.replace(p, y=p.x, x=p.y)

    assert r2_swap(R2Point(1, 2)) == R2Point(2, 1)
    assert r2_swap.agrees(R2Point(1, 2))


@dataclass(frozen=True)
class R2Named:
    name: int


@dataclass(frozen=True)
class R2Device:
    is_ready: bool
    arg: int
    sort: int


def test_fields_named_like_z3_methods():
    @reflect
    def r2_reading(d: R2Device) -> int:
        return d.arg - d.sort if d.is_ready else 0

    assert r2_reading.agrees(R2Device(True, 5, 3))
    D = smt.sort_of(R2Device)
    d = smt.Const("d", D)
    kd.prove(
        smt.ForAll(
            [d], smt.Implies(D.is_ready(d), r2_reading(d) == D.arg(d) - D.sort(d))
        ),
        by=[r2_reading.defn],
    )

    def r2_typo(d: R2Device) -> int:
        return d.args

    with pytest.raises(SyntaxError, match="R2Device has no field `args`"):
        reflect(r2_typo)


def test_type_aliases():
    # A list of a dataclass is not a union of it
    assert smt.sort_of(R2Points).eq(smt.SeqSort(smt.sort_of(R2Point)))
    type Corner = R2Point
    assert smt.sort_of(Corner).eq(smt.sort_of(R2Point))
    type Byte = Annotated[int, smt.BitVecSort(8)]
    Bytes = smt.ArraySort(Int, kd.OptionSort(smt.BitVecSort(8)))
    assert smt.sort_of(dict[int, Byte]).eq(Bytes)


@dataclass(frozen=True)
class R2Rose:
    kids: "list[R2Tree]"


@dataclass(frozen=True)
class R2Odd:
    pred: "R2Even"


@dataclass(frozen=True)
class R2Succ:
    pred: "R2OddNat"


type R2Tree = R2Rose
type R2Even = R2Succ
type R2OddNat = R2Odd
type R2Second = R2Named | R2Var
type R2Mixed = R2Rose | int
type R2Both = R2Point | R2Named


@dataclass(frozen=True)
class R2Leaf:
    pass


@dataclass(frozen=True)
class R2Wrap:
    leaf: R2Leaf


type R2Wrapped = R2Leaf | R2Wrap  # `R2Wrap.leaf` makes `R2Leaf` a struct


@pytest.mark.parametrize(
    "t, error, msg",
    [
        (R2Tree, NotImplementedError, "`R2Tree` contains itself"),
        (R2Even, NotImplementedError, "`R2Even` contains itself"),
        (R2Second, TypeError, r"\['R2Var'\] of `R2Second`"),
        (R2Mixed, NotImplementedError, "not supported"),
        (R2Both, TypeError, r"\['R2Point'\] of `R2Both`"),
        (R2Wrapped, TypeError, r"\['R2Leaf'\] of `R2Wrapped`"),
        (R2Var, TypeError, "`R2Var` is a constructor of R2Term"),
        (R2Named, TypeError, "field `name` of `R2Named`"),
    ],
)
def test_unsupported_types(t, error, msg):
    smt.sort_of(R2Term), smt.sort_of(R2Point)
    for _ in range(2):  # the first failure leaves nothing behind
        with pytest.raises(error, match=msg):
            smt.sort_of(t)


@dataclass(frozen=True)
class HintPoint:
    px: int
    py: int


smt.sort_of(HintPoint)  # now functions can construct it

HINTED = itertools.count()
MUTATIONS = {
    list[int]: [
        "a.append(i + 1)",
        "a.extend([i, i])",
        "a += [i]",
        "a.insert(0, i)",
        "a.pop()",
        "a.pop(0)",
        "i = a.pop()",
        "i = a.pop(0)",
        "a.clear()",
        "a[0] = i",
        "a[-1] = i",
        "a[-2] = i",
        "a[1] = i",
        "a[i] = 4",
        "a[i if i > 1 else 0] = 4",
        "a[i] *= i + 1",
    ],
    dict[int, int]: [
        "a[i] = 4",
        "a[i] -= i + 1",
        "a.update({i + 1: 4})",
        "a |= {i: 4, 3: i}",
        "a.clear()",
    ],
    # Python does not allow these
    Fun: ["a[i] = 4", "a[i] += 4"],
    HintPoint: ["a.px = i", "a.py *= i + 1"],
}


@pytest.mark.parametrize("t, old", [(t, x) for t, xs in MUTATIONS.items() for x in xs])
def test_mutation_hints(t, old, tmp_path):
    """The error for a mutation has a replacement that `reflect` takes and that does the same in Python."""

    def function(name, stmt):
        file = tmp_path / "hint.py"
        header = f"def {name}(a: T, i: int) -> tuple[T, int]:"
        file.write_text(f"{header}\n    {stmt}\n    return a, i\n")
        linecache.checkcache(str(file))
        scope = {"T": t, "replace": replace, "store": store}
        exec(compile(file.read_text(), str(file), "exec"), scope)
        return scope[name]

    name = f"hinted{next(HINTED)}"  # a name can be defined only once
    with pytest.raises(SyntaxError, match="changes a value in place") as err:
        reflect(function(name, old))
    new = err.value.msg.split("`")[1]
    reflect(function(name, new))
    if t is HintPoint:  # frozen, so only the replacement runs
        want = HintPoint(3, 8) if "px" in old else HintPoint(7, 32)
        assert function(name, new)(HintPoint(7, 8), 3) == (want, 3)
    if typing.get_origin(t) in (list, dict):
        f, g = function(name, old), function(name, new)
        a = [7, 8, 9] if t == list[int] else {1: 5, 2: 6}
        for i in (1, 2):
            assert g(a.copy(), i) == f(a.copy(), i)


def test_hints_use_names_in_scope():
    """Names that are not in the function are not suggested without their import."""
    change, put = replace, store

    def set_field(p: HintPoint) -> HintPoint:
        p.px = 1
        return p, change

    def set_field_without_import(p: HintPoint) -> HintPoint:
        p.px = 1
        return p

    def set_entry(f: Fun) -> Fun:
        f[0] = 1
        return f, put

    def set_entry_without_import(f: Fun) -> Fun:
        f[0] = 1
        return f

    def hint(f):
        # Without the globals of this module
        g = types.FunctionType(f.__code__, {}, closure=f.__closure__)
        g.__annotations__ = f.__annotations__
        with pytest.raises(SyntaxError) as err:
            reflect(g)
        return err.value.msg

    assert "use `p = change(p, px=1)`" in hint(set_field)
    assert hint(set_field_without_import).endswith(
        "use `p = replace(p, px=1)` after `from dataclasses import replace`"
    )
    assert "use `f = put(f, 0, 1)`" in hint(set_entry)
    assert hint(set_entry_without_import).endswith(
        "use `f = store(f, 0, 1)` after `from kdrag.contrib.reflect2 import store`"
    )


def test_qualified_range():
    @reflect
    def total(n: int) -> int:
        t = 0
        for i in builtins.range(n):
            t += i
        return t

    assert total.agrees(5)


def test_smt_takes_types():
    T, P = smt.sort_of(R2Term), smt.sort_of(R2Point)
    assert smt.Const("t", R2Term).sort().eq(T)
    assert [x.sort() for x in smt.Consts("x y", int)] == [smt.IntSort()] * 2
    f = smt.Function("f", R2Term, R2Point, bool)
    assert f.domain(0).eq(T) and f.domain(1).eq(P) and f.range() == smt.BoolSort()
    assert smt.ArraySort(int, R2Point).eq(smt.IntSort() >> P)
    assert smt.K(int, 3).sort().eq(smt.IntSort() >> int)
    assert smt.Const("x", sort=int).eq(smt.Int("x"))
    # A set still works as a sort
    assert smt.Const("n", smt.FullSet(int)).assumes is not None
    assert smt.Const("x", float).sort() == smt.Float64()


@reflect
def r2_arith(x: float, y: float) -> float:
    return -x * 0.1 + x / 3.0 - abs(y)


@reflect
def r2_min(x: float, y: float) -> float:
    return min(x, y)


@reflect
def r2_max(x: float, y: float) -> float:
    return max(x, y)


@reflect
def r2_compare(x: float, y: float) -> tuple[bool, bool, bool, bool]:
    return x == y, x != y, x < y, x >= y


@reflect
def r2_total(xs: list[float]) -> float:
    total = 0.0
    for x in xs:
        total += x
    return total


@dataclass(frozen=True)
class Sym:
    name: str


@dataclass(frozen=True)
class Ap:
    fn: "SymTerm"
    arg: "SymTerm"


type SymTerm = Sym | Ap


def test_strings():
    # The third is six characters, which z3's StringVal would read as "A"
    texts = ["", "A", "\\u0041", "\\u{41}", "\\", "AB", "é", "\n", "\U0001f600"]

    def concat(s: str, t: str) -> tuple[str, int]:
        return s + t + "\\u0041", len(s + "\\u{41}")

    def compare(s: str, t: str) -> tuple[bool, bool, bool]:
        return s == t, s < t, s >= t

    def match(s: str, t: str) -> int:
        match s:
            case "A" | "\\":
                return 1
            case "\\u0041":
                return 2
            case _:
                return 3 if t in ("AB", "é") else 4

    pairs = list(itertools.product(texts, repeat=2))
    for f in (concat, compare, match):
        agree(f, pairs)
    for f in (concat, match):
        fun = reflect(f)
        assert all(fun.agrees(*args) for args in pairs)

    @reflect
    def rename(t: SymTerm, names: dict[str, str]) -> SymTerm:
        match t:
            case Sym(name):
                return Sym(names.get(name, name))
            case Ap(f, x):
                return Ap(rename(f, names), rename(x, names))

    t = Ap(Ap(Sym("f"), Sym("x")), Sym("y"))
    assert rename.agrees(t, {"x": "z"})
    assert rename(t, {"x": "z"}) == Ap(Ap(Sym("f"), Sym("z")), Sym("y"))


def test_string_errors():
    def big() -> str:
        return "\U00030000"

    with pytest.raises(SyntaxError, match="no characters above"):
        reflect(big)

    @reflect
    def same(s: str) -> str:
        return s

    with pytest.raises(TypeError, match="no characters above"):
        same.term("\U00030000")

    def index(s: str) -> str:
        return s[0]

    def loop(s: str) -> int:
        n = 0
        for _ in s:
            n += 1
        return n

    for f in (index, loop):
        with pytest.raises(SyntaxError):
            reflect(f)


def test_floats():
    xs = [0.0, -0.0, 0.1, -2.5, 5e-324, 1.7e308, math.inf, -math.inf, math.nan]
    for f in [r2_arith, r2_min, r2_max, r2_compare]:
        for x in xs:
            for y in xs:
                assert f.agrees(x, y), (f, x, y)
    assert r2_total.agrees([0.1, 0.2, 0.3])
    x = smt.Const("x", float)
    kd.prove(
        smt.ForAll([x], r2_compare(x, x)._0 == smt.Not(smt.fpIsNaN(x))),
        by=[r2_compare.defn],
    )


NONE_OR_INT = [None, *INTS]


def test_optional_values():
    @reflect
    def opt_equal(x: int | None, y: Optional[int]) -> int:
        if x is None and y is not None:
            return 1
        return 2 if x == y else 3 if x == 2 else 4

    @reflect
    def opt_step(x: int | None, n: int) -> int | None:
        match x:
            case None:
                x = n
            case m:
                x = m - 1 if m > n else None
        return x

    for x in NONE_OR_INT:
        assert all(opt_equal.agrees(x, y) for y in NONE_OR_INT)
        assert all(opt_step.agrees(x, n) for n in INTS)


def test_optional_signed_bitvec():
    @reflect
    def minimum_or_none(x: Byte | None) -> Byte | None:
        return -128 if x is not None and x < 0 else None

    for x in (None, -128, -1, 0, 127):
        assert minimum_or_none.agrees(x)
    with pytest.raises(OverflowError, match="128 does not fit"):
        minimum_or_none.term(128)


def test_optional_loops():
    @reflect
    def opt_max(xs: list[int]) -> int | None:
        best: int | None = None
        for x in xs:
            match best:
                case None:
                    best = x
                case b:
                    best = x if x > b else b
        return best

    @reflect
    def opt_sum(xs: list[int | None]) -> int:
        total = 0
        for x in xs:
            match x:
                case None:
                    continue
                case 2:
                    break
                case n:
                    total += n - 5
        return total

    @reflect
    def opt_countdown(n: int | None) -> int:
        steps = 0
        while n is not None:
            steps += 1
            match n:
                case None:
                    pass
                case m:
                    n = m - 1 if m > 0 else None
        return steps

    assert all(opt_max.agrees(xs) for xs in LISTS)
    for xs in itertools.product((None, 0, 2), repeat=3):
        assert opt_sum.agrees(list(xs))
    assert all(opt_countdown.agrees(n) for n in NONE_OR_INT)


def test_optional_match():
    @reflect
    def opt_index(t: R2Term | None) -> int | None:
        match t:
            case None:
                return -1
            case R2Var(i):
                return i
            case R2App(R2Var(i), _):
                return i + 10
            case _:
                return None

    @reflect
    def opt_pair(p: tuple[int | None, list[int] | None]) -> int:
        match p:
            case (None, None):
                return 0
            case (None, xs):
                match xs:
                    case None:
                        return 1
                    case ys:
                        return len(ys)
            case (3, _):
                return 7
        return 8

    @reflect
    def opt_list(n: int | None) -> list[int] | None:
        match n:
            case None:
                return []
            case 0:
                return None
            case n1:
                return [n1, n1 + 1]

    terms = [None, R2Var(4), R2Hole(), R2App(R2Var(1), R2Hole())]
    assert all(opt_index.agrees(t) for t in terms)
    for p in itertools.product((None, 3, 4), (None, [], [1, 2])):
        assert opt_pair.agrees(p)
    assert all(opt_list.agrees(n) for n in NONE_OR_INT)


@dataclass(frozen=True)
class R2Box:
    val: int
    next: R2Point | None


def test_optional_fields():
    @reflect
    def opt_box(b: R2Box | None) -> int:
        match b:
            case None:
                return 0
            case box:
                match box.next:
                    case None:
                        return box.val
                    case p:
                        return p.x

    boxes = [None, R2Box(1, None), R2Box(1, R2Point(5, 6))]
    assert all(opt_box.agrees(b) for b in boxes)


def test_optional_dicts():
    @reflect
    def opt_get(d: dict[int, int], k: int) -> int:
        match d.get(k):
            case None:
                return -1
            case v:
                return v + 1

    for d, k in itertools.product([{}, {1: 5}], range(2)):
        assert opt_get.agrees(d, k)

    @reflect
    def opt_get_flat(d: dict[int, int | None], k: int) -> int | None:
        return d.get(k)

    for d, k in itertools.product([{}, {1: None}, {1: 5}], range(2)):
        assert opt_get_flat.agrees(d, k)


@dataclass(frozen=True)
class R2Only:
    only: int


def test_optional_either_order():
    """A `str` meets a `str | None`, whichever comes first."""

    @reflect
    def opt_left(x: str | None) -> bool:
        return "yes" == x and x == "yes"

    @reflect
    def opt_branches(x: str | None, b: bool) -> tuple[str | None, str | None]:
        if b:
            y = "yes"
            z = x
        else:
            y = x
            z = "yes"
        return y, z

    @reflect
    def opt_ternary(x: str | None, b: bool) -> str | None:
        y = "yes" if b else x
        z = None if b else x
        return y if b else z

    for x in (None, "yes", "no"):
        assert opt_left.agrees(x)
        for b in (True, False):
            assert opt_branches.agrees(x, b) and opt_ternary.agrees(x, b)


def test_optional_narrowing():
    @reflect
    def opt_early(x: int | None, y: int | None) -> int:
        if x is None or y is None:
            return 0
        return x + y

    @reflect
    def opt_both(x: int | None, y: int | None) -> bool:
        return x is not None and not y is None and x > y

    @reflect
    def opt_default(x: int | None, y: int | None) -> int:
        if x is None:
            x = 5
        return x + (1 if y is None else y)

    @reflect
    def opt_reset(x: int | None, y: int | None) -> int | None:
        if x is None:
            return y
        x = x - 1 if x > 0 else None
        return x

    @reflect
    def opt_count_to_none(x: int | None, y: int | None) -> int:
        n = 0
        while x is not None:
            n += x
            x = x - 1 if x > 0 else None
        return n

    for f in (opt_early, opt_both, opt_default, opt_reset, opt_count_to_none):
        assert all(f.agrees(x, y) for x in NONE_OR_INT for y in NONE_OR_INT)

    @reflect
    def opt_largest(xs: list[int]) -> int | None:
        best: int | None = None
        for x in xs:
            if best is None or x > best:
                best = x
        return best

    assert all(opt_largest(xs) == max(xs, default=None) for xs in LISTS)
    assert all(opt_largest.agrees(xs) for xs in LISTS)


def test_optional_get_none():
    @reflect
    def opt_get_none(d: dict[int, int], k: int) -> int | None:
        return d.get(k, None)

    assert all(opt_get_none.agrees(d, 1) for d in ({}, {1: 5}))


@dataclass(frozen=True)
class Empty:
    pass


@dataclass(frozen=True)
class Some:
    val: R2Only


type Option_R2Only = Empty | Some


def test_optional_lookalike():
    """A datatype with a constructor `Some` is not an option, even with the name of one."""

    @reflect
    def opt_lookalike(x: Option_R2Only) -> int:
        match x:
            case Empty():
                return 0
            case Some(p):
                return p.only

    assert opt_lookalike.agrees(Empty()) and opt_lookalike.agrees(Some(R2Only(1)))


def opt_concat(xs: list[int | None] | None) -> list[int | None]:
    return [None] + xs


def opt_unchecked(x: int | None) -> int:
    return 1 + x


def opt_wrong_or(x: int | None, b: bool) -> int:
    if x is None or b:
        return x
    return 0


def opt_wrong_and(x: int | None, b: bool) -> int:
    if x is None and b:
        return 0
    return x


def opt_forgotten(x: int | None) -> int:
    if x is not None:
        pass
    return x


def opt_none_again(x: int | None) -> int:
    if x is None:
        return 0
    x = None
    return x


def opt_negated(x: int | None) -> int:
    return -x


def opt_length(xs: list[int] | None) -> int:
    return len(xs)


def opt_item(xs: list[int | None]) -> int:
    return xs[0] + 1


def opt_field(b: R2Box) -> int:
    return b.next.x


def opt_less(x: int | None, y: int | None) -> bool:
    return x < y


def opt_min(x: int | None, y: int | None) -> int | None:
    return min(x, y)


def opt_abs(x: int | None) -> int | None:
    return abs(x)


def opt_invert(x: int | None) -> int | None:
    return ~x


def opt_power(x: int | None) -> int | None:
    return x**2


def opt_mod(x: int | None) -> int | None:
    return x % 2


def opt_slice(xs: list[int] | None) -> list[int]:
    return xs[1:]


def opt_in(xs: list[int] | None) -> bool:
    return 1 in xs


def opt_loop(xs: list[int] | None) -> int:
    n = 0
    for x in xs:
        n += x
    return n


def opt_comprehension(xs: list[int] | None) -> list[int]:
    return [x for x in xs]


def opt_truthy(x: int | None) -> int:
    return 1 if x else 0


def opt_unannotated(x: int | None) -> int:
    y = None
    return 0


def opt_none_last(x: int | None) -> int:
    match x:
        case int(n):
            return n
        case None:
            return 0


@pytest.mark.parametrize(
    "f, msg",
    [
        (opt_unchecked, "`x` may be None; use `x is None` or `match`"),
        (opt_wrong_or, "`x` may be None"),
        (opt_wrong_and, "`x` may be None"),
        (opt_forgotten, "`x` may be None"),
        (opt_none_again, "`x` may be None"),
        (opt_negated, "`x` may be None"),
        (opt_length, "`xs` may be None"),
        (opt_item, "`xs[0]` may be None"),
        (opt_concat, "`xs` may be None"),
        (opt_field, "`b.next` may be None"),
        (opt_less, "`x` may be None"),
        (opt_min, "`x` may be None"),
        (opt_abs, "`x` may be None"),
        (opt_invert, "`x` may be None"),
        (opt_power, "`x` may be None"),
        (opt_mod, "unsupported operator on Option_Int"),
        (opt_slice, "cannot index Option"),
        (opt_in, "not supported on Option"),
        (opt_loop, "cannot loop over Option"),
        (opt_comprehension, "cannot loop over Option"),
        (opt_truthy, "`x` may be None"),
        (opt_unannotated, "annotate the variable, like `x: int | None = None`"),
        (opt_none_last, "not a constructor pattern of Option_Int"),
    ],
)
def test_optional_errors(f, msg):
    with pytest.raises(SyntaxError, match=re.escape(msg)):
        reflect(f)


def test_optional_sorts():
    assert smt.sort_of(Optional[list[int]]).eq(
        kd.OptionSort(smt.SeqSort(smt.IntSort()))
    )
    type MaybeInt = int | None
    assert smt.sort_of(MaybeInt).eq(kd.OptionSort(Int))
    with pytest.raises(TypeError, match="two ways to be None"):
        smt.sort_of(MaybeInt | None)
    with pytest.raises(NotImplementedError):
        smt.sort_of(int | bool | None)


@dataclass(frozen=True)
class PSym:
    name: str


@dataclass(frozen=True)
class PVar:
    index: int


@dataclass(frozen=True)
class PAp:
    fn: "SymPat"
    arg: "SymPat"


type SymPat = PSym | PVar | PAp
type SymSubst = dict[int, SymTerm]


@reflect
def psubst(p: SymPat, s: SymSubst) -> SymTerm:
    match p:
        case PSym(name):
            return Sym(name)
        case PVar(i):
            return s[i]
        case PAp(f, x):
            return Ap(psubst(f, s), psubst(x, s))


@reflect
def pmatch(p: SymPat, t: SymTerm, s: SymSubst) -> SymSubst | None:
    """`s` with what the variables of `p` stand for in `t` added. A variable may occur twice."""
    match p, t:
        case PSym(a), Sym(b):
            return s if a == b else None
        case PVar(i), _:
            if i in s:
                return s if s[i] == t else None
            return s | {i: t}
        case PAp(f, x), Ap(g, y):
            s1 = pmatch(f, g, s)
            if s1 is None:
                return None
            return pmatch(x, y, s1)
        case _:
            return None


@reflect
def pbound(p: SymPat, s: SymSubst) -> bool:
    match p:
        case PSym(_):
            return True
        case PVar(i):
            return i in s
        case PAp(f, x):
            return pbound(f, s) and pbound(x, s)


@reflect
def pmatches(p: SymPat, t: SymTerm) -> bool:
    match pmatch(p, t, {}):
        case None:
            return False
        case s:
            return psubst(p, s) == t


def test_pattern_matching():
    a, b, x, y = Sym("a"), Sym("b"), PVar(0), PVar(1)
    assert pmatch(PAp(x, y), Ap(a, b), {}) == {0: a, 1: b}
    assert pmatch(PAp(x, x), Ap(a, b), {}) is None
    terms = [a, b, Ap(a, a), Ap(a, b), Ap(Ap(a, b), Ap(a, b))]
    pats = [x, PSym("a"), PAp(x, x), PAp(x, y), PAp(PAp(x, y), x)]
    assert all(pmatches.agrees(p, t) for p in pats for t in terms)


def test_pattern_matching_sound():
    """If `p` matches `t`, substituting the result in `p` gives `t`."""
    Subst = smt.sort_of(SymSubst)
    p, t = smt.Const("p", SymPat), smt.Const("t", SymTerm)
    s, s1 = smt.Consts("s s1", Subst)
    i = smt.Int("i")
    Entry, Result = kd.OptionSort(smt.sort_of(SymTerm)), kd.OptionSort(Subst)
    matched, result = Result.is_Some(pmatch(p, t, s)), Result.val(pmatch(p, t, s))
    entries_kept = smt.ForAll([i], smt.Implies(Entry.is_Some(s[i]), s1[i] == s[i]))
    extends = kd.define("pmatch_extends", [s, s1], entries_kept)

    def by_induction(vs, claim, by):
        # The other variables stay quantified in the induction hypotheses
        l = kd.Lemma(smt.ForAll([p], smt.ForAll(vs, claim)))
        l.induct(l.fix())
        for _ in range(p.sort().num_constructors()):
            l.auto(by=by)
        return l.qed()

    grows = by_induction(
        [t, s],
        smt.Implies(matched, extends(s, result)),
        [pmatch.defn, extends.defn],
    )
    stable = by_induction(
        [s, s1],
        smt.Implies(
            smt.And(extends(s, s1), pbound(p, s)),
            smt.And(pbound(p, s1), psubst(p, s1) == psubst(p, s)),
        ),
        [psubst.defn, pbound.defn, extends.defn],
    )
    by_induction(
        [t, s],
        smt.Implies(matched, smt.And(pbound(p, result), psubst(p, result) == t)),
        [pmatch.defn, psubst.defn, pbound.defn, grows, stable],
    )


@dataclass(frozen=True)
class R2Skip:
    n: int


@dataclass(frozen=True)
class R2IfThen:
    then: "R2Stmt"
    orelse: "R2Stmt | None"


type R2Stmt = R2Skip | R2IfThen


@dataclass(frozen=True)
class R2Linked:
    value: int
    next: Optional["R2Linked"]


def test_option_of_itself():
    @reflect
    def r2_else(s: R2Stmt) -> R2Stmt | None:
        match s:
            case R2Skip(_):
                return None
            case R2IfThen(a, b):
                return b

    @reflect
    def r2_push(n: R2Linked | None, x: int) -> R2Linked | None:
        return R2Linked(x, n if n is None or n.value != x else n.next)

    s = R2IfThen(R2IfThen(R2Skip(1), None), R2Skip(2))
    assert r2_else(s) == R2Skip(2) and r2_else.agrees(s)
    assert r2_else(s.then) is None and r2_else.agrees(s.then)
    n = R2Linked(1, R2Linked(2, None))
    assert r2_push(n, 1) == n and r2_push.agrees(n, 1) and r2_push.agrees(None, 1)

    for T, i in [(smt.sort_of(R2Stmt), 1), (smt.sort_of(R2Linked), 0)]:
        O = kd.OptionSort(T)
        assert O == T.constructor(i).domain(1)
        x = smt.Const("x", T)
        assert kd.Some(x).sort() == O
        # A value cannot contain itself
        y = T.accessor(i, 1)(x)
        kd.prove(smt.Not(smt.And(T.recognizer(i)(x), O.is_Some(y), O.val(y) == x)))
    assert smt.sort_of(R2Linked | None) == kd.OptionSort(smt.sort_of(R2Linked))


def test_recursion_in_option():
    @reflect
    def r2_size(s: R2Stmt) -> int:
        match s:
            case R2Skip(_):
                return 1
            case R2IfThen(a, b):
                return r2_size(a) + (0 if b is None else r2_size(b))

    @reflect
    def r2_flip(s: R2Stmt) -> R2Stmt:
        match s:
            case R2Skip(_):
                return s
            case R2IfThen(a, b):
                if b is None:
                    return R2IfThen(r2_flip(a), None)
                return R2IfThen(r2_flip(b), r2_flip(a))

    t = R2IfThen(R2IfThen(R2Skip(1), None), R2Skip(2))
    assert r2_size(t) == 2 and r2_size.agrees(t)
    assert r2_flip(t) == R2IfThen(R2Skip(2), R2IfThen(R2Skip(1), None))
    assert r2_flip.agrees(t)

    S = smt.sort_of(R2Stmt)
    size, flip = r2_size.decl, r2_flip.decl
    s = smt.Const("s", S)

    @kd.Theorem(smt.ForAll([s], size(flip(s)) == size(s)))
    def size_flip(l):
        s = l.fix()
        l.induct(s)
        n = l.fix()
        l.rw(flip.defn(S.R2Skip(n)))
        l.auto(by=size.defn)
        a, b = l.fixes()
        l.rw(flip.defn(S.R2IfThen(a, b)))
        l.auto(by=size.defn)


def test_recursion_on_option():
    @reflect
    def r2_length(n: R2Linked | None) -> int:
        return 0 if n is None else 1 + r2_length(n.next)

    @reflect
    def r2_append(n: R2Linked | None, m: R2Linked | None) -> R2Linked | None:
        if n is None:
            return m
        return R2Linked(n.value, r2_append(n.next, m))

    @reflect
    def r2_last(n: R2Linked) -> int:
        rest = n.next
        return n.value if rest is None else r2_last(rest)

    n = R2Linked(1, R2Linked(2, None))
    assert r2_length(n) == 2 and r2_length.agrees(n) and r2_length.agrees(None)
    assert r2_append(n, n) == R2Linked(1, R2Linked(2, n)) and r2_append.agrees(n, n)
    assert r2_last(n) == 2 and r2_last.agrees(n)

    O = smt.sort_of(R2Linked | None)
    length, append = r2_length.decl, r2_append.decl
    a, b = smt.Consts("a b", O)

    @kd.Theorem(smt.ForAll([a, b], length(append(a, b)) == length(a) + length(b)))
    def length_append(l):
        a, b = l.fixes()
        l.induct(a)
        l.auto(by=[length.defn, append.defn(O.None_, b)])
        n = l.fix()
        l.auto(by=[length.defn, append.defn(O.Some(n), b)])

    for bad in [lambda n: r2_length.decl(n), lambda n: r2_length.decl(O.Some(O.val(n)))]:
        with pytest.raises(kd.kernel.LemmaError, match="must decrease"):
            kd.kernel.check_recursion(length, [a], 1 + bad(a))
