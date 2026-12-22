"""Exercise reflect2 with lists, a stack, and persistent red-black insertion.

Run with ``python -m examples.reflect2.stress`` from the repository root.
"""

from collections.abc import Callable
from itertools import accumulate, groupby, permutations, product
from random import Random

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.wasm import WasmFunction


Int, Bool = smt.IntSort(), smt.BoolSort()
Ints = smt.SeqSort(Int)
Matrix = smt.SeqSort(Ints)
Runs = smt.SeqSort(kd.TupleSort(Int, Int))


@reflect(Ints, Ints)
def quicksort(xs):
    if len(xs) < 2:
        return xs
    pivot = xs[0]
    left = [x for x in xs[1:] if x < pivot]
    right = [x for x in xs[1:] if x >= pivot]
    return quicksort(left) + [pivot] + quicksort(right)


@reflect(Ints, Ints)
def prefix_sums(xs):
    total = 0
    out: list[int] = []
    for x in xs:
        total += x
        out = out + [total]
    return out


@reflect(Ints, Runs)
def run_lengths(xs):
    out: list[tuple[int, int]] = []
    if len(xs) == 0:
        return out
    key, count = xs[0], 1
    for x in xs[1:]:
        if x == key:
            count += 1
        else:
            out = out + [(key, count)]
            key, count = x, 1
    return out + [(key, count)]


@reflect(Matrix, Matrix)
def transpose(rows):
    if len(rows) == 0:
        return []
    return [[row[i] for row in rows] for i in range(len(rows[0]))]


@reflect(Matrix, Int)
def sum_positive(matrix):
    return sum(sum(x for x in row if x > 0) for row in matrix)


@reflect(Ints, Ints, Int)
def dot_product(xs, ys):
    return sum(x * y for x, y in zip(xs, ys))


@reflect(Ints, Bool)
def balanced(xs):
    """Check bracket tokens 1, 2 and their respective closing tokens -1, -2."""
    stack: list[int] = []
    valid = True
    for x in xs:
        if x in (1, 2):
            stack = stack + [x]
        elif len(stack) > 0 and stack[-1] == -x:
            stack = stack[:-1]
        else:
            valid = False
            break
    return valid and len(stack) == 0


@reflect(Ints, Ints, Int)
def edit_distance(xs, ys):
    """Levenshtein distance with one completed row of dynamic programming state."""
    previous = [j for j in range(len(ys) + 1)]
    for i, x in enumerate(xs):
        row = [i + 1]
        for j, y in enumerate(ys):
            cost = 0 if x == y else 1
            row = row + [min(min(previous[j + 1], row[j]) + 1, previous[j] + cost)]
        previous = row
    return previous[-1]


IntFn = Callable[[int], int]


def closure_over_local(x):
    f: IntFn = lambda y: x + y  # noqa: E731
    x += 1
    return f(0)


def closure_in_comprehension(xs):
    functions: list[IntFn] = [lambda y: x + y for x in xs]
    return functions[0](0)


RB = kd.Inductive("StressRB")
RB.declare("Leaf")
RB.declare("Red", ("rl", RB), ("rk", Int), ("rr", RB))
RB.declare("Black", ("bl", RB), ("bk", Int), ("br", RB))
RB = RB.create()


@reflect(RB, RB)
def rb_balance(t):
    match t:
        case RB.Black(RB.Red(RB.Red(a, x, b), y, c), z, d):
            return RB.Red(RB.Black(a, x, b), y, RB.Black(c, z, d))
        case RB.Black(RB.Red(a, x, RB.Red(b, y, c)), z, d):
            return RB.Red(RB.Black(a, x, b), y, RB.Black(c, z, d))
        case RB.Black(a, x, RB.Red(RB.Red(b, y, c), z, d)):
            return RB.Red(RB.Black(a, x, b), y, RB.Black(c, z, d))
        case RB.Black(a, x, RB.Red(b, y, RB.Red(c, z, d))):
            return RB.Red(RB.Black(a, x, b), y, RB.Black(c, z, d))
        case _:
            return t


@reflect(RB, Int, RB)
def rb_insert_inner(t, x):
    match t:
        case RB.Leaf():
            return RB.Red(RB.Leaf, x, RB.Leaf)
        case RB.Red(left, key, right):
            if x < key:
                return RB.Red(rb_insert_inner(left, x), key, right)
            if x > key:
                return RB.Red(left, key, rb_insert_inner(right, x))
            return t
        case RB.Black(left, key, right):
            if x < key:
                return rb_balance(RB.Black(rb_insert_inner(left, x), key, right))
            if x > key:
                return rb_balance(RB.Black(left, key, rb_insert_inner(right, x)))
            return t


@reflect(RB, Int, RB)
def rb_insert(t, x):
    new = rb_insert_inner(t, x)
    match new:
        case RB.Red(left, key, right):
            return RB.Black(left, key, right)
        case _:
            return new


@reflect(Ints, RB)
def rb_build(xs):
    t = RB.Leaf
    for x in xs:
        t = rb_insert(t, x)
    return t


@reflect(RB, Ints)
def rb_keys(t):
    match t:
        case RB.Leaf():
            return []
        case RB.Red(left, key, right):
            return rb_keys(left) + [key] + rb_keys(right)
        case RB.Black(left, key, right):
            return rb_keys(left) + [key] + rb_keys(right)


@reflect(RB, Bool, Int)
def rb_black_height(t, parent_red):
    """Return -1 for a red-red edge or unequal black heights."""
    match t:
        case RB.Leaf():
            return 0
        case RB.Red(left, _, right):
            if parent_red:
                return -1
            lh = rb_black_height(left, True)
            rh = rb_black_height(right, True)
            return lh if lh == rh else -1
        case RB.Black(left, _, right):
            lh = rb_black_height(left, False)
            rh = rb_black_height(right, False)
            return lh + 1 if lh >= 0 and lh == rh else -1


def reduce_ground(term, limit=100):
    """Unfold reflected equations and simplify between passes."""
    term = smt.simplify(term)
    for _ in range(limit):
        result = smt.simplify(kd.rewrite.unfold(term))
        if result.eq(term):
            return result
        term = result
    raise AssertionError(f"did not reach a fixed point after {limit} passes")


def tree_info(t):
    """Independently check a ground tree and return its keys and black height."""
    leaf, red, black = (RB.constructor(i) for i in range(3))
    if t.decl().eq(leaf):
        return [], 0
    assert t.decl().eq(red) or t.decl().eq(black), t
    left, key, right = t.children()
    if t.decl().eq(red):
        assert not left.decl().eq(red) and not right.decl().eq(red), t
    lo, left_height = tree_info(left)
    hi, right_height = tree_info(right)
    k = key.as_long()
    assert left_height == right_height, t
    assert all(x < k for x in lo) and all(k < x for x in hi), t
    return lo + [k] + hi, left_height + int(t.decl().eq(black))


def check_lists():
    inputs = [list(xs) for n in range(5) for xs in product((-1, 0, 1), repeat=n)]
    algorithms = (
        (quicksort, sorted),
        (prefix_sums, lambda xs: list(accumulate(xs))),
        (run_lengths, lambda xs: [(x, len(list(run))) for x, run in groupby(xs)]),
    )
    for function, reference in algorithms:
        for xs in inputs:
            expected = reference(xs)
            assert function(xs) == expected, (function, xs)
            items = (
                [Runs.basis()(*pair) for pair in expected]
                if function is run_lengths
                else expected
            )
            want = kd.cast.cast(function.range(), items)
            assert smt.is_true(reduce_ground(smt.Eq(function.term(xs), want))), (
                function,
                xs,
            )
        for xs in inputs[::13]:
            assert function.agrees(xs), (function, xs)

    for rows in ([], [[]], [[1, -2]], [[1, 2, 3], [4, 5, 6]], [[0], [-7], [6]]):
        assert transpose(rows) == [list(column) for column in zip(*rows)]
        assert sum_positive(rows) == sum(x for row in rows for x in row if x > 0)
        assert transpose.agrees(rows) and sum_positive.agrees(rows), rows

    for xs, ys, expected in (([], [1], 0), ([1, 2, 3], [-2, 5], 8), ([2], [3, 4], 6)):
        assert dot_product(xs, ys) == expected and dot_product.agrees(xs, ys)

    for xs, expected in (
        ([], True),
        ([1, 2, -2, -1], True),
        ([1, 2, -1, -2], False),
        ([-1], False),
        ([1], False),
        ([1, -1, 2, -2], True),
    ):
        assert balanced(xs) == expected and balanced.agrees(xs), xs
    for x, y, expected in (
        ("", "abc", 3),
        ("abc", "", 3),
        ("same", "same", 0),
        ("kitten", "sitting", 3),
        ("flaw", "lawn", 2),
    ):
        xs, ys = list(map(ord, x)), list(map(ord, y))
        assert edit_distance(xs, ys) == expected
        assert edit_distance.agrees(xs, ys)
    print(
        f"Lists: {len(inputs)} inputs per algorithm, plus matrices, brackets, and edit distance"
    )


def check_trees():
    orders = list(permutations(range(5)))
    rng = Random(0)
    orders.extend(tuple(rng.randrange(-16, 16) for _ in range(32)) for _ in range(12))
    black = RB.constructor(2)
    for order in orders:
        t = RB.Leaf
        seen = set()
        for x in order:
            previous, before = t, set(seen)
            t = reduce_ground(rb_insert.term(t, x))
            seen.add(x)
            assert t.decl().eq(black), t
            assert tree_info(t)[0] == sorted(seen), order
            assert tree_info(previous)[0] == sorted(before), order

    for order in ([], [3, 2, 1], [3, 1, 2], [1, 3, 2], [1, 2, 3], [0, -1, 0, 7, -3]):
        expected = kd.cast.cast(Ints, sorted(set(order)))
        tree = rb_build.term(order)
        # Pretend the root's parent is red so a red root also fails the check.
        check = smt.And(
            smt.Eq(rb_keys.term(tree), expected), rb_black_height.term(tree, True) >= 0
        )
        assert WasmFunction([], check)(), order

    a, b, c, d = smt.Consts("a b c d", RB)
    x, y, z = smt.Ints("x y z")
    before = RB.Black(RB.Red(RB.Red(a, x, b), y, c), z, d)
    after = RB.Red(RB.Black(a, x, b), y, RB.Black(c, z, d))
    kd.prove(smt.Eq(rb_balance.term(before), after), by=[rb_balance.defn], timeout=2000)
    print(
        f"Red-black tree: {len(orders)} insertion orders, six Wasm checks, and a symbolic rotation proof"
    )


def check_closures():
    """Python looks `x` up when the lambda runs, so the definition would differ."""
    for function, sort in ((closure_over_local, Int), (closure_in_comprehension, Ints)):
        try:
            reflect(sort, Int)(function)
        except SyntaxError as error:
            assert "uses `x`, which may change after it" in str(error)
        else:
            raise AssertionError(f"{function.__name__} should be rejected")
    print("Closures: two that would see later changes are rejected")


if __name__ == "__main__":
    check_lists()
    check_trees()
    check_closures()
