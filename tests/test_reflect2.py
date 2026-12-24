"""
Reflection is trusted, not proved, so compare the definitions with the Python they came from.
"""

import builtins
import functools
import itertools
import linecache
import runpy
import types
import typing
from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from types import SimpleNamespace
from typing import Annotated

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import reflect, sort_of, store
from kdrag.contrib.wasm import WasmFunction, WasmTrap

Int, Bool = smt.IntSort(), smt.BoolSort()
IntList = smt.SeqSort(Int)
Pair = kd.TupleSort(Int, Int)

INTS = range(-4, 5)
LISTS = [list(xs) for n in range(4) for xs in itertools.product((-1, 0, 2), repeat=n)]


def lower(v, sort):
    if isinstance(v, tuple):
        mk = sort.constructor(0)
        return mk(*[lower(x, mk.domain(i)) for i, x in enumerate(v)])
    return kd.cast.cast(sort, v)


def evaluate(t):
    while True:
        t1 = smt.simplify(kd.rewrite.unfold(t))
        if t1.eq(t):
            return t
        t = t1


def agree(f, *sorts, on):
    """Reflect f and evaluate its definition wherever the Python returns a value."""
    fun = reflect(*sorts)(f)
    for args in on:
        try:
            want = f(*args)
        except (ZeroDivisionError, IndexError):
            continue
        t = fun.decl(*[lower(v, s) for v, s in zip(args, sorts)])
        got = evaluate(t)
        assert smt.is_true(smt.simplify(got == lower(want, sorts[-1]))), (args, want)
    return fun


def test_div_mod():
    def divs(x, y):
        return x // y, x % y

    def by_literals(x):
        return x // 3 + x % 3, x // -3 + x % -3

    agree(divs, Int, Int, Pair, on=itertools.product(INTS, INTS))
    agree(by_literals, Int, Pair, on=[(x,) for x in INTS])


def test_operators():
    def ints(x, y):
        return (-x if x < y <= 3 else abs(y) ** 2) + min(x, y) * 2 - max(x, 1)

    def bools(x, y):
        return x == y or not (x > 0 and y != 2) and x >= -1

    pairs = list(itertools.product(INTS, INTS))
    agree(ints, Int, Int, Int, on=pairs)
    agree(bools, Int, Int, Bool, on=pairs)


def test_sequences():
    def index(xs, i):
        return xs[i] + xs[-1] + len(xs)

    def slices(xs, i, j):
        return xs[i:j] + xs[:i] + xs[j:] + [i] + xs[1:-1] + xs[-2:] + ([i] + [j])

    def member(xs, i):
        return i in xs and i + 1 not in xs

    agree(index, IntList, Int, Int, on=itertools.product(LISTS, INTS))
    agree(
        slices, IntList, Int, Int, IntList, on=itertools.product(LISTS[::3], INTS, INTS)
    )

    def literals(xs, i):
        return i in (1, len(xs)) or i in [-1] or i not in (0, 1, 2) and i in ()

    agree(member, IntList, Int, Bool, on=itertools.product(LISTS, INTS))
    agree(literals, IntList, Int, Bool, on=itertools.product(LISTS, INTS))


def test_loops():
    def isqrt(n):
        lo, hi = 0, n + 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid * mid <= n:
                lo = mid
            else:
                hi = mid
        return lo

    def nested(n):
        """The inner loop is a function of its own, and `i` is reassigned."""
        acc = 0
        for i in range(n):
            for j in range(i, -1, -2):
                acc += i * j
            i = 100
        return acc

    def exits(xs):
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

    def repeat(xs, n):
        out = xs[:0]
        while n > 0:
            out, n = out + xs, n - 1
        return out

    def bounds(n):
        """Python evaluates the bounds once."""
        m = 0
        for i in range(n):
            n, m = n + 1, m + i
        return n * 100 + m

    def bound_by_branch(n):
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

    def literal_bound(n):
        total = n
        for i in range(4):
            total += i
        return total

    agree(bounds, Int, Int, on=[(n,) for n in range(-1, 6)])
    agree(bound_by_branch, Int, Int, on=[(n,) for n in range(-1, 9)])
    agree(isqrt, Int, Int, on=[(n,) for n in range(20)])
    agree(repeat, IntList, Int, IntList, on=itertools.product(LISTS[:5], INTS))
    assert len(agree(nested, Int, Int, on=[(n,) for n in range(-1, 6)]).loops) == 2
    # A loop has the same parameters however its bound is written
    assert [
        v.decl().name() for v in reflect(Int, Int)(literal_bound).loop_params[0]
    ] == [
        "total",
        "i!stop",
        "i",
    ]
    # Both branches of the `if` share the loop
    assert len(agree(exits, IntList, Int, on=[(xs,) for xs in LISTS]).loops) == 1


def test_ways_to_a_loop():
    """A loop does not take a variable that only some of the ways there bind."""

    def bound_first(xs, n):
        total = 0
        if n > 0:
            y = 5
        elif n < -2:
            return 7
        for x in xs:
            y = x + 1
            total += y
        return total

    def bound_last(xs, n):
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

    def inner_target(xs, n):
        j = total = n
        for x in xs:
            for j in range(3):
                if j == n:
                    break
                total += j * x
        return total

    arities = [
        [loop.arity() for loop in agree(f, IntList, Int, Int, on=on).loops]
        for f in (bound_first, bound_last, inner_target)
        for on in [list(itertools.product(LISTS[::4], INTS))]
    ]
    assert arities == [[2], [2], [3, 5]]


def test_failure_defines_nothing():
    def retried(n):
        total = 0
        for i in range(n):
            total += i
        return total / 2

    with pytest.raises(SyntaxError, match="use `//`"):
        reflect(Int, Int)(retried)

    # Its loop has the name that the first one would have had
    def retried(n):
        total = 1
        for i in range(n):
            total += 2 * i
        return total

    agree(retried, Int, Int, on=[(n,) for n in INTS])


free = smt.Int("x")  # the name of a parameter below


def test_binders_do_not_capture():
    @reflect(Int, Int)
    def plus(x):
        return x + free

    @reflect(Int, smt.ArraySort(Int, Int))
    def adder(y):
        return lambda x: x + y + free

    @reflect(Int, Int, Int)
    def repeat(x, n):
        for i in range(n):
            x += free
        return x

    @reflect(Int, smt.ArraySort(Int, smt.ArraySort(Int, Int)))
    def shadow(x):
        return lambda x: lambda x: x

    y, z = smt.Ints("y z")
    kd.prove(plus(y) == y + free, by=[plus.defn])
    kd.prove(adder(y)[z] == z + y + free, by=[adder.defn])
    kd.prove(shadow(y)[y][z] == z, by=[shadow.defn])
    loop, vs = repeat.loops[0], repeat.loop_params[0]
    assert vs[0].decl().name() == "x_"
    kd.prove(loop(y, 1, 0) == y + free, by=[loop.defn])


Fun = Callable[[int], int]


def test_lambdas_see_no_later_change():
    @reflect(smt.ArraySort(Int, Int), Int, Int)
    def call(f, x):
        return f(x)

    def assigned_later(x):
        f: Fun = lambda y: x + y
        x += 1
        return f(0)

    def loop_target(xs):
        f: Fun = lambda y: y
        for x in xs:
            f = lambda y: x + y  # noqa: E731
        return f(0)

    def nested(x):
        f: Callable[[int], Fun] = lambda y: lambda z: x + y + z
        x = 5
        return f(1)(2)

    def matched_later(p):
        a, b = p
        f: Fun = lambda y: a + y
        match b:
            case a:
                return f(a)

    def passed_down(xs):
        """The rule does not depend on where the lambda goes."""
        total = 0
        for x in xs:
            total = total + call(lambda y: x * y, 2)
        return total

    def comprehension_target(xs):
        return len([call(lambda y: x * y, 2) for x in xs])

    for f, sort in [
        (comprehension_target, IntList),
        (passed_down, IntList),
        (assigned_later, Int),
        (loop_target, IntList),
        (nested, Int),
        (matched_later, kd.TupleSort(Int, Int)),
    ]:
        with pytest.raises(SyntaxError, match="may change after it"):
            reflect(sort, Int)(f)

    # These cannot see a change
    def assigned_once(x):
        z = x + 1
        f: Fun = lambda y: z + y
        return f(0)

    def own_parameter(x):
        f: Fun = lambda x: x + 1
        x = f(x)
        return x

    def in_a_loop(xs, n):
        total = 0
        for x in xs:
            total = total + call(lambda y: n * y, x)
        return total

    agree(assigned_once, Int, Int, on=[(7,)])
    agree(own_parameter, Int, Int, on=[(7,)])
    agree(in_a_loop, IntList, Int, Int, on=[(xs, 3) for xs in LISTS[::5]])


def test_underscore_is_a_variable():
    def assigned(_):
        _ = 10
        return _

    def targets(xs):
        total, _ = 0, True
        for _ in xs:
            total += _
        _, y = total, 2
        match y:
            case 3:
                return 0
            case _:
                return _ + y

    agree(assigned, Int, Int, on=[(4,)])
    agree(targets, IntList, Int, on=[(xs,) for xs in LISTS[::5]])


def test_other_decorator():
    def add_one(f):
        @functools.wraps(f)
        def wrapper(x):
            return f(x) + 1

        return wrapper

    with pytest.raises(SyntaxError, match="innermost decorator"):

        @reflect(Int, Int)
        @add_one
        def decorated(x):
            return x


BV8 = smt.BitVecSort(8)


def test_annotations_of_variables():
    def scale(xs, n):
        f: Callable[[int], bool] = lambda x: x != n
        out: list[Annotated[int, BV8]] = []
        total: Annotated[int, BV8] = 0
        for x in xs:
            if f(len(out)):
                total += x
                out = out + [total]
        return out

    Bytes = smt.SeqSort(BV8)
    agree(scale, Bytes, Int, Bytes, on=[([1, 2, 3], 9), ([1, 2, 3], 0), ([], 0)])


def test_long_list():
    @reflect(IntList, IntList)
    def running(xs):
        total = 0
        out: list[int] = []
        for x in xs:
            total += x
            out = out + [total]
        return out

    assert running.agrees(list(range(600)))


def test_match():
    def total(xs):
        match xs:
            case []:
                return 0
            case [x]:
                return x
            case [1 | 2, 0, *rest]:
                return total(rest)
            case [x, *rest]:
                return x + total(rest)

    def zeros(x, y):
        match x, y:
            case (0, _) | (_, 0):
                x = 7
            case (a, 1 | 2 as b):
                return a, b
        return y, x

    def uncovered(xs):
        """Without a case for `[_]` it can go on after the match."""
        match xs:
            case []:
                return 0
            case [x, _, *_]:
                return x
        return -1

    agree(uncovered, IntList, Int, on=[(xs,) for xs in LISTS])
    agree(total, IntList, Int, on=[(xs,) for xs in LISTS])
    agree(zeros, Int, Int, Pair, on=itertools.product(INTS, INTS))


def test_branches_merge(tmp_path):
    def signs(x, y):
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

    agree(signs, Int, Int, Int, on=itertools.product(INTS, INTS))

    # Sixteen `if`s in a row. One copy of the rest per branch would be 65536 copies.
    source = "def many(x):\n    y = 0\n"
    for i in range(16):
        source += f"    if x > {i}:\n        y = y * 2 + {i}\n"
    path = tmp_path / "many.py"
    path.write_text(source + "    return y\n")
    many = runpy.run_path(str(path))["many"]
    agree(many, Int, Int, on=[(-1,), (5,), (20,)])


def test_names_are_resolved():
    def outer(range):
        def shadowed(n):
            total = 0
            for i in range(n):
                total += i
            return total

        return shadowed

    with pytest.raises(SyntaxError, match="not a reflected"):
        reflect(Int, Int)(outer(lambda n: [10, 10]))

    Point = kd.Struct("Reflect2Named", ("x", Int))

    class Wrong:
        Reflect2Named = int

    def named(p):
        match p:
            case Wrong.Reflect2Named(x):
                return x
        return 0

    with pytest.raises(SyntaxError, match="not a constructor pattern"):
        reflect(Point, Int)(named)


def test_datatypes_and_calls():
    Tree = kd.Inductive("Reflect2Tree")
    Tree.declare("Leaf")
    Tree.declare("Node", ("left", Tree), ("val", Int), ("right", Tree))
    Tree = Tree.create()

    @reflect(Tree, smt.ArraySort(Int, Int), Tree)
    def tree_map(t, f):
        match t:
            case Tree.Leaf():
                return Tree.Leaf
            case Tree.Node(l, x, r):
                return Tree.Node(tree_map(l, f), f(x), tree_map(r, f))

    @reflect(Tree, Int, Tree)
    def add(t, n):
        return tree_map(t, lambda x: x + n)

    one = Tree.Node(Tree.Leaf, 1, Tree.Leaf)
    kd.prove(add(one, 2).val == 3, by=[add.defn, tree_map.defn])


def test_reflected_callbacks():
    @reflect(Int, smt.ArraySort(Int, Bool), Bool)
    def all_upto(n, p):
        if n <= 0:
            return True
        if all_upto(n - 1, p):
            return p(n)
        return False

    @reflect(Int, Bool)
    def small(x):
        return x < 3

    # The recursive call passes `small` along and runs as Python
    assert all_upto(2, small) is True and all_upto(3, small) is False
    assert all(all_upto.agrees(n, small) for n in range(5))
    n = smt.Int("n")
    assert all_upto(n, small).decl().eq(all_upto.decl)
    assert smt.is_bool(all_upto.term(2, small))


def test_updates():
    Memory = smt.ArraySort(Int, Int)

    @reflect(Memory, Int, Int, Int)
    def swap_then_read(f, i, j):
        f, old = store(f, i, f(j)), f(i)
        f = store(f, j, old)
        return f(i) - ~f(j)

    @reflect(Int, Int)
    def poly(x):
        return 7 if x == 1 else x * x + 1

    for i, j in itertools.product(range(3), repeat=2):
        assert swap_then_read.agrees(poly, i, j)
    # Python would run it on a term, and take one side of its `if`
    with pytest.raises(TypeError, match="Reflect"):
        swap_then_read.agrees(lambda x: 7 if x == 1 else x, 0, 1)

    BV8 = smt.BitVecSort(8)
    CPU = kd.Struct("Reflect2CPU", ("pc", BV8), ("acc", BV8))

    @reflect(CPU, CPU)
    def step(s):
        return CPU(s.pc + 1, 0)._replace(acc=~s.acc)

    s = smt.Const("s", CPU)
    kd.prove(step(step(s)).acc == s.acc, by=[step.defn])


def dict_ops(d, k):
    e = d | {k: True, 2: False}
    e = e | {2: k in d}
    new: dict[int, bool] = {}
    for x in range(k):
        new = new | {x: e.get(x, False)}
    other = {k: 5} if k in new else {0: k}
    return d.get(k, k > 0), k in e, 3 not in e, e[2], len([k]) in new, other.get(k, 7)


def test_dicts():
    result = tuple[bool, bool, bool, bool, bool, int]
    f = reflect(dict[int, bool], int, result)(dict_ops)
    # A key with the value False is still in the dict
    for d, k in itertools.product([{}, {1: False}, {1: True, 3: False}], range(4)):
        assert f.agrees(d, k)

    @reflect(dict[int, int], int, int)
    def lookup(d, k):
        return d[k]

    assert lookup.agrees({1: 7, 2: 8}, 1)
    with pytest.raises(KeyError):
        lookup({1: 7}, 2)
    with pytest.raises(WasmTrap):
        WasmFunction([], lookup.term({1: 7}, 2))()
    with pytest.raises(smt.Z3Exception):  # in Python it has a value at 2
        lookup.term(defaultdict(int), 2)


def test_comprehensions():
    def shadows(xs, n):
        # The first `xs` is the parameter, and each other is an element
        positive = [xs > 0 for xs in xs if xs != n]
        return [len(positive)] + [n for n in range(n)] + xs

    def shadows_in_a_loop(xs, n):
        x, out = n, [n]
        for y in xs:
            out = out + [x for x in xs if x == y]
        return out + [x]

    def nested(xs, n):
        return [len([y for y in xs if y < x]) for x in xs if x > 0 if x != n]

    for f in shadows, shadows_in_a_loop, nested:
        fun = agree(f, IntList, Int, IntList, on=itertools.product(LISTS[::3], (0, 2)))
        for xs in LISTS[::9]:
            assert fun.agrees(xs, 2), (f, xs)
        if f is shadows_in_a_loop:  # which changes `out` and not `x`
            assert fun.loops[0].range() == IntList

    @reflect(list[int], int, int)
    def last_wins(xs, k):
        d = {x % 2: x for x in xs}
        return d.get(k, 0)

    assert last_wins.agrees([1, 2, 3], 1)


def test_comprehension_proof():
    @reflect(IntList, Int, IntList)
    def add(xs, n):
        return [x + n for x in xs]

    # The loop is z3's own `seq.map`, by induction on the list
    [loop] = add.loops
    x, n = smt.Ints("x n")
    acc, xs = smt.Consts("acc xs", IntList)

    def is_map(xs):
        mapped = smt.SeqMap(smt.Lambda(x, x + n), xs)
        return smt.ForAll([acc], loop(n, acc, xs) == acc + mapped)

    kd.prove(smt.ForAll([n], is_map(smt.Empty(IntList))), by=[loop.defn])
    step = smt.Implies(is_map(xs), is_map(smt.Unit(x) + xs))
    kd.prove(smt.ForAll([n, x, xs], step), by=[loop.defn])


def test_dict_proof():
    @reflect(dict[int, int], int, int, dict[int, int])
    def insert(d, k, v):
        return d | {k: v}

    d = smt.Const("d", sort_of(dict[int, int]))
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
    @reflect(Int, Int)
    def fib(n):
        return n if n < 2 else fib(n - 1) + fib(n - 2)

    n = smt.Int("n")
    assert fib(n).eq(fib.decl(n)) and fib.term(3).eq(fib.decl(3))
    with pytest.raises(TypeError, match="takes 1 arguments"):
        fib.term(1, 2)
    assert [fib(i) for i in range(10)] == [fib.wasm(i) for i in range(10)]

    @reflect(IntList, Int, kd.TupleSort(IntList, Int))
    def split(xs, y):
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

    BV8 = smt.BitVecSort(8)

    @reflect(BV8, BV8, Bool)
    def less(x, y):
        return x < y

    @reflect(BV8, BV8)
    def inc(x):
        return x + 1

    # BitVec is where the definition and the Python can differ
    assert less.agrees(1, 2) and not less.agrees(1, 200)
    assert inc.wasm(255) == 0
    with pytest.raises(OverflowError):
        inc.agrees(255)


def test_loop_proof():
    """A loop is a function of its state, so its invariant is an ordinary lemma about that function."""

    @reflect(Int, Int)
    def gauss(n):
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


def no_return(x):
    if x > 0:
        return x


def float_div(x):
    return x / 2


def unbound(x):
    n = 0
    for i in range(x):
        n += 1
    return i


def not_reflected(x):
    return agree(x)


def read_in_loop(x):
    if x > 0:
        y = 5
    elif x < -5:
        return 7
    for i in range(x):
        x += y
        y = i
    return x


def undeclared_member(x):
    return 1 if undeclared in () else 0  # noqa: F821


def bare_empty(x):
    xs = []
    return len(xs)


def returned_empty(x):
    xs = []
    return xs


def guarded(x):
    match x:
        case y if y > 2:
            return y
        case _:
            return 0


def missing_case(x):
    match [x]:
        case [y, *_]:
            return y


def float_local(x):
    ys: list[float] = []
    return len(ys)


def undefined_local(x):
    y: Undefined = x  # noqa: F821
    return y


def sort_local(x):
    y: BV8 = 1
    return x


def set_local(x):
    y: set[int] = x
    return x


def equal_functions(x):
    f: Fun = lambda y: x + y
    g: Fun = lambda y: x + y
    return 1 if f == g else 0


def unequal_functions(x):
    f: Fun = lambda y: x + y
    return 1 if (x, f) != (x, f) else 0


def function_in_literal(x):
    f: Fun = lambda y: x + y
    return 1 if f in (f, f) else 0


def function_in_list(x):
    f: Fun = lambda y: x + y
    fs = [f]
    return 1 if f not in fs else 0


def truthy(x):
    return 1 if x else 0


def grows(x):
    xs = [x]
    xs += [1]
    return len(xs)


def variable_step(x):
    step = 1 if x > 0 else 2
    for i in range(x, 0, step):
        x = i
    return x


def step_by_branch(x):
    if x > 5:
        step = 1
    elif x > 0:
        step = -1
    else:
        return 0
    for i in range(0, x, step):
        x = i
    return x


def two_sorts(x):
    if x > 0:
        y = 1
    else:
        y = True
    return x


def no_field(x):
    return x._replace(y=1)


def appends(x):
    out = [x]
    for i in range(x):
        out.append(i + 1)
    return len(out)


def sets_nested_item(x):
    xs = [[x]]
    xs[0][0] = 1
    return xs[0][0]


def sets_slice(x):
    xs = [x]
    xs[0:1] = [1]
    return xs[0]


def sets_entry(x):
    d = {x: 1}
    d[x] = 2
    return d[x]


def bare_empty_dict(x):
    d = {}
    return x


def unpacks(x):
    d = {x: 1}
    return {0: 1, **d}[x]


def unions(x):
    d = {x: 1}
    return (d | d)[x]


def get_or_none(x):
    return {x: 1}.get(x)


def equal_dicts(x):
    return 1 if {x: 1} == {x: 2} else 0


def function_key(x):
    f: Fun = lambda y: x + y
    return 1 if f in {f: 1} else 0


def adds_entry_to_int(x):
    return x | {x: 1}


def sorts_in_place(x):
    xs = [x]
    xs.sort()
    return xs[0]


def sets_negated_index(x):
    xs = [x]
    xs[-x] = 1
    return xs[0]


def sets_unknown_field(x):
    p = HintPoint(x, x)
    p.pz = 1
    return p.px


def sets_computed_index(x):
    xs = [x]
    xs[1 - 2] = 1
    return xs[0]


def extends_by_tuple(x):
    xs = [x]
    xs.extend((1, 2))
    return xs[0]


def updates_by_dict(x):
    d = {x: 1}
    e = {x: 2}
    d.update(e)
    return d[x]


def adds_tuple(x):
    xs = [x]
    xs += (1, 2)
    return xs[0]


def unreachable_yield(x):
    return x + 1
    yield x


def unreachable_yield_value(x):
    return x + 1
    y = yield x  # noqa: F841


def loops_over_missing(x):
    for i in itertools.rang(x):
        x += i
    return x


def loops_over_copy(x):
    xs = [x]
    for y in xs.copy():
        x += y
    return x


def sums(x):
    return sum([x])


def generates(x):
    return len({y for y in [x]})


def two_fors(x):
    return len([z for y in [x] for z in [y]])


def two_fors_annotated(x):
    out: list[int] = [z for y in [x] for z in [y]]
    return len(out)


def len_of_two(x):
    return len([x], [x])


n = 10


def keyword_only(x):
    f: Fun = lambda y, *, n=3: y + n
    return f(x)


def with_default(x):
    f: Callable[[int, int], int] = lambda y, n=3: y + n
    return f(x, x)


def return_in_loop(x):
    for i in range(x):
        return i
    return x


@pytest.mark.parametrize(
    "f, msg",
    [
        (no_return, "may reach its end"),
        (float_div, "use `//`"),
        (unbound, "`i` may be unbound"),
        (not_reflected, "not a reflected"),
        (read_in_loop, "`y` may be unbound here"),
        (undeclared_member, "`undeclared` is not defined"),
        (bare_empty, "annotate"),
        (guarded, "guards are not supported"),
        (missing_case, "may reach its end"),
        (returned_empty, "annotate"),
        (float_local, "could be Real or Float64"),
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
        (get_or_none, "`get` needs a default"),
        (equal_dicts, "functions and dicts cannot be compared"),
        (function_key, "functions cannot be keys"),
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
        (generates, "unsupported expression"),
        (two_fors, "only one `for`"),
        (two_fors_annotated, "only one `for`"),
        (len_of_two, "unsupported arguments of `len`"),
        (keyword_only, "only plain positional"),
        (with_default, "only plain positional"),
        (no_field, "no field `y`"),
        (return_in_loop, "return inside a loop"),
    ],
)
def test_errors_point_at_the_source(f, msg):
    with pytest.raises(SyntaxError, match=msg) as err:
        reflect(Int, Int)(f)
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


def fill(t, new):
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
    T = sort_of(R2Term)
    assert sort_of(R2Term) is T
    names = [T.constructor(i).name() for i in range(T.num_constructors())]
    assert names == ["R2Var", "R2App", "R2Hole"]

    by_type = reflect(R2Term, R2Term, R2Term)(fill)
    assert by_type.defn.thm.eq(reflect(T, T, T)(fill).defn.thm)
    small = [R2Var(0), R2Var(1), R2Hole()]
    for t in [*small, *itertools.starmap(R2App, itertools.product(small, repeat=2))]:
        assert by_type.agrees(t, R2Var(2))


def test_substitution():
    @reflect(R2Term, dict[int, R2Term], R2Term)
    def r2_subst(t, env):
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
    P = sort_of(R2Point)
    kd.prove(P(1, 2).x == 1)

    @reflect(R2Shape, R2Point)
    def r2_center(s):
        match s:
            case R2Dot(p):
                return p
            case R2Flip(t):
                p = r2_center(t)
                return R2Point(p.y, -p.x)

    @reflect(R2Point, int)
    def r2_sum(p):
        match p:
            case R2Point(x, y):
                return x + y

    assert r2_center.agrees(R2Flip(R2Flip(R2Dot(R2Point(1, 2)))))
    assert r2_sum.agrees(R2Point(1, 2))


@dataclass(frozen=True)
class R2Named:
    name: int


@dataclass(frozen=True)
class R2Device:
    is_ready: bool
    arg: int
    sort: int


def test_fields_named_like_z3_methods():
    @reflect(R2Device, int)
    def r2_reading(d):
        return d.arg - d.sort if d.is_ready else 0

    assert r2_reading.agrees(R2Device(True, 5, 3))
    D = sort_of(R2Device)
    d = smt.Const("d", D)
    kd.prove(
        smt.ForAll(
            [d], smt.Implies(D.is_ready(d), r2_reading(d) == D.arg(d) - D.sort(d))
        ),
        by=[r2_reading.defn],
    )

    def r2_typo(d):
        return d.args

    with pytest.raises(SyntaxError, match="R2Device has no field `args`"):
        reflect(R2Device, int)(r2_typo)


def test_type_aliases():
    # A list of a dataclass is not a union of it
    assert sort_of(R2Points).eq(smt.SeqSort(sort_of(R2Point)))
    type Corner = R2Point
    assert sort_of(Corner).eq(sort_of(R2Point))
    type Byte = Annotated[int, smt.BitVecSort(8)]
    Bytes = smt.ArraySort(Int, kd.OptionSort(smt.BitVecSort(8)))
    assert sort_of(dict[int, Byte]).eq(Bytes)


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
    sort_of(R2Term), sort_of(R2Point)
    for _ in range(2):  # the first failure leaves nothing behind
        with pytest.raises(error, match=msg):
            sort_of(t)


@dataclass(frozen=True)
class HintPoint:
    px: int
    py: int


sort_of(HintPoint)  # now functions can construct it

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
    kd.Struct("Reflect2Hint", ("px", Int), ("py", Int)): ["a.px = i"],
}


@pytest.mark.parametrize("t, old", [(t, x) for t, xs in MUTATIONS.items() for x in xs])
def test_mutation_hints(t, old, tmp_path):
    """The error for a mutation has a replacement that `reflect` takes and that does the same in Python."""

    def function(name, stmt):
        file = tmp_path / "hint.py"
        file.write_text(f"def {name}(a, i):\n    {stmt}\n    return a, i\n")
        linecache.checkcache(str(file))
        scope = {"HintPoint": HintPoint, "store": store}
        exec(compile(file.read_text(), str(file), "exec"), scope)
        return scope[name]

    name = f"hinted{next(HINTED)}"  # a name can be defined only once
    sort = t if isinstance(t, smt.SortRef) else sort_of(t)
    reflect_ = reflect(sort, Int, kd.TupleSort(sort, Int))
    with pytest.raises(SyntaxError, match="changes a value in place") as err:
        reflect_(function(name, old))
    new = err.value.msg.split("`")[1]
    reflect_(function(name, new))
    if typing.get_origin(t) in (list, dict):
        f, g = function(name, old), function(name, new)
        a = [7, 8, 9] if t == list[int] else {1: 5, 2: 6}
        for i in (1, 2):
            assert g(a.copy(), i) == f(a.copy(), i)


def test_hints_use_names_in_scope():
    """Names that are not in the function are not suggested without their import."""
    Alias, put = HintPoint, store

    def set_field(p):
        p.px = 1
        return p, Alias

    def set_unnamed_field(p):
        p.px = 1
        return p

    def set_entry(f):
        f[0] = 1
        return f, put

    def set_entry_without_import(f):
        f[0] = 1
        return f

    def hint(t, f):
        # Without the globals of this module
        g = types.FunctionType(f.__code__, {}, closure=f.__closure__)
        with pytest.raises(SyntaxError) as err:
            reflect(t, t)(g)
        return err.value.msg

    assert "use `p = Alias(1, p.py)`" in hint(HintPoint, set_field)
    assert (
        hint(HintPoint, set_unnamed_field) == "this changes a value; assign a new one"
    )
    assert "use `f = put(f, 0, 1)`" in hint(Fun, set_entry)
    assert hint(Fun, set_entry_without_import).endswith(
        "use `f = store(f, 0, 1)` after `from kdrag.contrib.reflect2 import store`"
    )


def test_qualified_range():
    @reflect(Int, Int)
    def total(n):
        t = 0
        for i in builtins.range(n):
            t += i
        return t

    assert total.agrees(5)
