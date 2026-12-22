"""
Reflection is trusted, not proved, so compare the definitions with the Python they came from.
"""

import itertools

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
    agree(member, IntList, Int, Bool, on=itertools.product(LISTS, INTS))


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

    agree(isqrt, Int, Int, on=[(n,) for n in range(20)])
    agree(repeat, IntList, Int, IntList, on=itertools.product(LISTS[:5], INTS))
    assert len(agree(nested, Int, Int, on=[(n,) for n in range(-1, 6)]).loops) == 2
    # Both branches of the `if` share the loop
    assert len(agree(exits, IntList, Int, on=[(xs,) for xs in LISTS]).loops) == 1


def test_match():
    def total(xs):
        match xs:
            case []:
                return 0
            case [x]:
                return x
            case [x, y, *rest] if x == y:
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

    agree(total, IntList, Int, on=[(xs,) for xs in LISTS])
    agree(zeros, Int, Int, Pair, on=itertools.product(INTS, INTS))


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


def test_updates():
    Memory = smt.ArraySort(Int, Int)

    @reflect(Memory, Int, Int, Int)
    def swap_then_read(f, i, j):
        f, old = store(f, i, f(j)), f(i)
        f = store(f, j, old)
        return f(i) - ~f(j)

    for i, j in itertools.product(range(3), repeat=2):
        assert swap_then_read.agrees(lambda x: x * x + 1, i, j)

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
    assert fib(n).eq(fib.decl(n))
    assert [fib(i) for i in range(10)] == [fib.wasm(i) for i in range(10)]

    @reflect(IntList, Int, kd.TupleSort(IntList, Int))
    def split(xs, y):
        """`below` and `count` get their sorts from the return."""
        below, count = [], 0
        for x in xs:
            if x < y:
                below += [x]
                count += 1
        below, count = below + xs[count:], count // -2
        return below, count

    assert split([3, 1, 2], 3) == ([1, 2, 2], -1)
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

    loop = gauss.loops[0]
    n, acc, i, k = smt.Ints("n acc i k")

    @kd.Theorem(
        smt.ForAll(
            [k],
            k >= 0,
            smt.ForAll(
                [acc, i],
                n + 1 - i == k,
                2 * loop(n, acc, i) == 2 * acc + n * (n + 1) - i * (i - 1),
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


def bare_empty(x):
    xs = []
    return len(xs)


def truthy(x):
    return 1 if x else 0


def grows(x):
    for i in range(x):
        x += 1
    return x


def no_field(x):
    return x._replace(y=1)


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
        (bare_empty, "annotate"),
        (truthy, "has sort Int, expected Bool"),
        (grows, "its own bound"),
        (no_field, "no field `y`"),
        (return_in_loop, "return inside a loop"),
    ],
)
def test_errors_point_at_the_source(f, msg):
    with pytest.raises(SyntaxError, match=msg) as err:
        reflect(Int, Int)(f)
    assert err.value.filename == __file__
    first = f.__code__.co_firstlineno
    assert first <= err.value.lineno < first + 5
