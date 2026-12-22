"""
Reflection is trusted, not proved, so compare the definitions with the Python they came from.
"""

import functools
import itertools
import random
import runpy
from collections.abc import Callable
from typing import Annotated

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import reflect, store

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


def test_return_in_loop():
    def after(xs, n):
        """What follows the loop uses and changes variables, and loops again."""
        k, unused = 10, 7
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

    def twice(xs, n):
        seen = 0
        for x in xs:
            if x == n:
                return seen
            seen += 1
        for x in xs:
            if x > n:
                return -x
        return seen + 100

    def branches(xs, n):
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

    def in_branch(xs, n):
        if n > 0:
            for x in xs:
                if x == n:
                    return 1
        else:
            n = -n
        return n

    def inner_loop(xs, n):
        for x in xs:
            t = 0
            for y in xs:
                t += y
            if t + x > n:
                return t
        return sum(x for x in xs if x != n)

    for f in (after, twice, branches, in_branch, inner_loop):
        agree(f, IntList, Int, Int, on=itertools.product(LISTS, INTS))

    def forever(n):
        while True:
            if n % 5 == 0:
                return n
            n += 1

    def at_once(n):
        while True:
            return 3

    agree(forever, Int, Int, on=[(n,) for n in INTS])
    agree(at_once, Int, Int, on=[(n,) for n in INTS])


def test_enumerate_and_zip():
    def dot(xs, ys):
        return sum(x * y for x, y in zip(xs, ys))

    def weighted(xs, n):
        total = 0
        for i, x in enumerate(xs, n):
            if x < 0:
                continue
            total += i * x
            i = 7
        return total

    def mixed(xs, ys, n):
        """Nested, with a tuple as the target, `_` twice, and a range that may be the shortest."""
        out = [i * x - y for i, (x, y) in enumerate(zip(xs, ys), start=1)]
        out = out + [p[0] + p[1][0] for p in zip(xs, enumerate(ys))]
        out = (
            out
            + [1 for _, _ in zip(xs, [x > 0 for x in ys])]
            + [2 for _, _ in enumerate(xs)]
        )
        return out + [i - j for i, x, j in zip(range(n), xs, range(9, n, -2))]

    def closures(xs):
        functions: list[Callable[[int], int]] = [lambda y: x + y for x in xs]
        return functions[0](0)

    with pytest.raises(SyntaxError, match="uses `x`, which may change after it"):
        reflect(IntList, Int)(closures)

    def same(xs):
        for x, x in zip(xs, range(1, 3)):
            xs = xs + [x]
        return xs

    pairs = list(itertools.product(LISTS[::3], LISTS[::4]))
    agree(dot, IntList, IntList, Int, on=pairs)
    agree(weighted, IntList, Int, Int, on=itertools.product(LISTS, (-1, 0, 2)))
    agree(same, IntList, IntList, on=[(xs,) for xs in LISTS])
    on = [(xs, ys, n) for xs, ys in pairs[::3] for n in (0, 2, 5)]
    agree(mixed, IntList, IntList, Int, IntList, on=on)
    fun = reflect(IntList, IntList, Int)(dot)
    assert fun.agrees([1, 2, 3], [4, 5]) and len(fun.loop_params[0]) == 3


def test_comprehensions():
    def lists(xs, n):
        x = n
        ys = [x + n for x in xs if x >= 0 if x < n]
        return ys + [x] + [i * x for i in range(n)]

    def sums(xs, n):
        return sum(xs) + sum(x * n for x in xs if x > 0) + sum(1 for x in xs)

    def tests(xs, n):
        return any(x == n for x in xs) or all(x > n for x in xs if x != 0)

    def triangle(n):
        """The bound of the inner loop is a variable of the outer one."""
        return sum(sum(j * n for j in range(i)) for i in range(n))

    def in_loop(xs, n):
        """The `x` of the comprehension is not the parameter `x`."""
        total = 0
        for i in range(n):
            total += sum([x + i for x in xs])
        return total

    def by_branch(n):
        if n > 2:
            m = 2
        elif n > 0:
            m = n
        else:
            return []
        return [i for i in range(m)]

    pairs = list(itertools.product(LISTS[::3], INTS))
    agree(lists, IntList, Int, IntList, on=pairs)
    agree(sums, IntList, Int, Int, on=pairs)
    agree(tests, IntList, Int, Bool, on=pairs)
    agree(triangle, Int, Int, on=[(n,) for n in range(-1, 6)])
    agree(by_branch, Int, IntList, on=[(n,) for n in range(-1, 6)])
    assert len(agree(in_loop, IntList, Int, Int, on=pairs).loops) == 3

    BV8 = smt.BitVecSort(8)

    @reflect(IntList, smt.SeqSort(BV8))
    def zeros(xs):
        return [0 for x in xs]

    assert zeros.agrees([5, 6])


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

    for f, sort in [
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


def random_block(r: random.Random, depth: int, loops: int = 0) -> list[str]:
    """Some statements over the ints a, b and n and the list xs. `loops` is how many surround them."""

    def expr():
        return (
            f"{r.choice('abn')} {r.choice('+-')} {r.choice(['a', 'b', 'n', '1', '3'])}"
        )

    lines = [f"{r.choice('ab')} {r.choice(['=', '+=', '-='])} {expr()}"]
    for _ in range(r.randint(1, 3) if depth else 0):
        kind = r.choice(["if", "if", "loop"] if loops < 2 else ["if"])
        inner = loops + (kind == "loop")
        body = random_block(r, depth - 1, inner)
        if kind == "if":
            head = f"if {expr()} {r.choice(['<', '==', '!='])} {expr()}:"
            # Only the outer of two loops may return
            exits = ["return a - b"] if loops < 2 else []
            exits += ["break", "continue"] if loops else []
            if r.random() < 0.8:
                body.append(r.choice(exits))
        else:
            x = f"x{loops}"
            iters = [f"{x} in xs", f"{x} in range(n % 4)", f"{x}, _ in enumerate(xs)"]
            head = f"for {r.choice(iters)}:"
            body = [f"a += {x}", *body]
        lines += [head, *["    " + line for line in body]]
        if kind == "if" and r.random() < 0.5:
            lines += ["else:", *["    " + s for s in random_block(r, 0)]]
    return lines


def test_random_control_flow(tmp_path):
    """Python and WebAssembly agree on programs that nest branches, loops and exits."""
    for seed in range(25):
        r = random.Random(seed)
        body = ["a, b = 0, 1", *random_block(r, 3), *random_block(r, 2)]
        body.append("return a + 10 * b + 100 * n")
        source = "\n    ".join([f"def random{seed}(xs, n):", *body]) + "\n"
        path = tmp_path / f"random{seed}.py"
        path.write_text(source)
        f = reflect(IntList, Int, Int)(runpy.run_path(str(path))[f"random{seed}"])
        for xs, n in itertools.product([[], [2], [3, -1, 1]], [-2, 1, 3]):
            assert f.agrees(xs, n), f"{source}\nxs = {xs}, n = {n}"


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
    @reflect(smt.ArraySort(Int, Bool), Int, Bool)
    def all_upto(p, n):
        if n <= 0:
            return True
        if all_upto(p, n - 1):
            return p(n)
        return False

    @reflect(Int, Bool)
    def small(x):
        return x < 3

    # The recursive call passes `small` along and runs as Python
    assert all_upto(small, 2) is True and all_upto(small, 3) is False
    assert all(all_upto.agrees(small, n) for n in range(5))
    n = smt.Int("n")
    assert all_upto(small, n).decl().eq(all_upto.decl)
    assert smt.is_bool(all_upto.term(small, 2))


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


def zip_value(x):
    ps = zip([x], [x])
    return len(ps)


def appends(x):
    out = [x]
    for i in range(x):
        out.append(i + 1)
    return len(out)


def sets_item(x):
    xs = [x]
    xs[0] = 1
    return xs[0]


def sum_from(x):
    return sum([x], 10)


def any_ints(x):
    return 1 if any([x]) else 0


n = 10


def keyword_only(x):
    f: Fun = lambda y, *, n=3: y + n
    return f(x)


def with_default(x):
    f: Callable[[int, int], int] = lambda y, n=3: y + n
    return f(x, x)


def return_in_nested_loop(x):
    for i in range(x):
        for j in range(x):
            if i * j == 6:
                return i
    return x


def target_after_return(x):
    for i in range(x):
        if i == 3:
            return x
    return i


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
        (equal_functions, "functions cannot be compared"),
        (unequal_functions, "functions cannot be compared"),
        (function_in_literal, "functions cannot be compared"),
        (function_in_list, "functions cannot be compared"),
        (truthy, "has sort Int, expected Bool"),
        (grows, "this mutates `xs`"),
        (variable_step, "nonzero literal"),
        (step_by_branch, "nonzero literal"),
        (two_sorts, "`y` has sort Int, expected Bool"),
        (zip_value, "only be looped over"),
        (appends, r"use `out = out \+ \[i \+ 1\]`"),
        (sets_item, "this changes a value"),
        (sum_from, "unsupported arguments of `sum`"),
        (any_ints, "`any` needs bools"),
        (keyword_only, "only plain positional"),
        (with_default, "only plain positional"),
        (no_field, "no field `y`"),
        (return_in_nested_loop, "return inside nested loops"),
        (target_after_return, "`i`"),
    ],
)
def test_errors_point_at_the_source(f, msg):
    with pytest.raises(SyntaxError, match=msg) as err:
        reflect(Int, Int)(f)
    assert err.value.filename == __file__
    first = f.__code__.co_firstlineno
    assert first <= err.value.lineno < first + 9
