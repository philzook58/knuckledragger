"""Differential tests: compiled wasm against z3's own evaluation.

The compiler is trusted by ``native_decide``, so every operation is checked at
widths around the i32/i64 boundaries, on edge values where z3 and wasm disagree
natively (division by zero, INT_MIN / -1, shifts past the width).
"""

import itertools
import math
import random
import struct
import subprocess
import sys
import threading
import time

import pytest
import wasmtime
import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import (
    WasmFunction,
    WasmTrap,
    new_engine,
    native_decide,
)
from kdrag.contrib.wasm._compile import bit_width, compile_module

WIDTHS = [1, 3, 8, 16, 31, 32, 33, 48, 63, 64]

BINARY = {
    "add": lambda x, y: x + y,
    "sub": lambda x, y: x - y,
    "mul": lambda x, y: x * y,
    "udiv": smt.UDiv,
    "urem": smt.URem,
    "sdiv": lambda x, y: x / y,
    "srem": smt.SRem,
    "smod": lambda x, y: x % y,
    "and": lambda x, y: x & y,
    "or": lambda x, y: x | y,
    "xor": lambda x, y: x ^ y,
    "shl": lambda x, y: x << y,
    "lshr": smt.LShR,
    "ashr": lambda x, y: x >> y,
    "rotl": smt.RotateLeft,
    "rotr": smt.RotateRight,
    "ult": lambda x, y: smt.If(smt.ULT(x, y), x, y),
    "ule": lambda x, y: smt.If(smt.ULE(x, y), x, y),
    "slt": lambda x, y: smt.If(x < y, x, y),
    "sge": lambda x, y: smt.If(x >= y, x, y),
    "eq": lambda x, y: smt.If(x == y, x, ~y),
    "concat_extract": lambda x, y: smt.Extract(
        x.size() - 1, 0, smt.Concat(x, y) >> (y.size() // 2 if y.size() > 1 else 0)
    )
    if 2 * x.size() <= 64
    else x ^ y,
    "neg_not": lambda x, y: -x ^ ~y,
    "sext_zext": lambda x, y: smt.Extract(
        x.size() - 1, 0, smt.SignExt(1, x) + smt.ZeroExt(1, y)
    )
    if x.size() < 64
    else x,
}


def edge_values(width: int) -> list[int]:
    """Boundary values for a ``width``-bit vector plus a few random ones."""
    top = (1 << width) - 1
    half = 1 << (width - 1)
    values = {0, 1, 2, top, top - 1, half, half - 1, half + 1, width, width - 1}
    rng = random.Random(width)
    values |= {rng.randrange(1 << width) for _ in range(4)}
    return sorted(v & top for v in values)


def z3_value(term: smt.ExprRef) -> int | bool:
    """Evaluate a ground term with z3."""
    value = smt.simplify(term)
    if smt.is_true(value) or smt.is_false(value):
        return smt.is_true(value)
    assert isinstance(value, (smt.BitVecNumRef, smt.IntNumRef)), value
    return value.as_long()


def instantiate(entries: dict[str, tuple[list[smt.ExprRef], smt.ExprRef]]):
    """Compile ``entries`` into one module and return its exports with the store."""
    engine = new_engine()
    store = wasmtime.Store(engine)
    store.set_epoch_deadline(1 << 40)
    module = wasmtime.Module(engine, compile_module(entries)[0])
    return store, wasmtime.Instance(store, module, []).exports(store)


@pytest.mark.parametrize("width", WIDTHS)
def test_bitvec_ops_match_z3(width: int):
    x, y = smt.BitVecs("x y", width)
    terms = {name: op(x, y) for name, op in BINARY.items()}
    store, exports = instantiate({name: ([x, y], t) for name, t in terms.items()})
    bits = 32 if width <= 32 else 64
    signed = lambda v: v - (1 << bits) if v >> (bits - 1) else v  # noqa: E731
    for name, term in terms.items():
        for a in edge_values(width):
            for b in edge_values(width):
                got = exports[name](store, signed(a), signed(b)) % (1 << bits)
                want = z3_value(
                    smt.substitute(
                        term, (x, smt.BitVecVal(a, width)), (y, smt.BitVecVal(b, width))
                    )
                )
                assert got == want, (name, width, a, b)


def unary_ops(x: smt.BitVecRef) -> dict[str, smt.ExprRef]:
    """One-argument operations on ``x``, with results of other widths and sorts."""
    w = x.size()
    ops: dict[str, smt.ExprRef] = {
        "neg": -x,
        "not": ~x,
        "rotl_const": smt.RotateLeft(x, 3),
        "rotr_const": smt.RotateRight(x, 3),
        "redor": smt.BVRedOr(x),
        "redand": smt.BVRedAnd(x),
        "bv2int": smt.BV2Int(x),
        "is_zero": x == 0,
        "slt_zero": x < 0,
    }
    if w < 63:
        ops["sbv2int"] = smt.BV2Int(x, is_signed=True)
    for target in {w + 1, 32, 33, 64}:
        if w < target <= 64:
            ops[f"zext_{target}"] = smt.ZeroExt(target - w, x)
            ops[f"sext_{target}"] = smt.SignExt(target - w, x)
    for low in {0, 1, w // 2}:
        for high in {low, w // 2, w - 2, w - 1}:
            if low <= high < w and (low, high) != (0, w - 1):
                ops[f"extract_{high}_{low}"] = smt.Extract(high, low, x)
    if 2 * w <= 64:
        ops["repeat"] = smt.RepeatBitVec(2, x)
    return ops


def raw_matches_z3(raw: int, term: smt.ExprRef) -> bool:
    """Does the raw wasm result equal z3's value, with no stray bits in the container?"""
    want = z3_value(term)
    sort = term.sort()
    if sort == smt.BoolSort():
        return raw == int(want)
    if sort == smt.IntSort():
        return raw == want
    bits = 32 if bit_width(sort) <= 32 else 64
    return raw % (1 << bits) == want


@pytest.mark.parametrize("width", WIDTHS)
def test_bitvecs_are_signed_ints(width: int):
    x, top = smt.BitVec("x", width), 1 << (width - 1)
    same, negative = WasmFunction([x], x), WasmFunction([x], x < 0)
    for v in (-top, -1, 0, top - 1):
        assert same(v) == v and negative(v) == (v < 0)
    for v in (-top - 1, top):
        with pytest.raises(OverflowError, match="does not fit"):
            same(v)


@pytest.mark.parametrize("width", WIDTHS)
def test_unary_ops_match_z3(width: int):
    x = smt.BitVec("x", width)
    terms = unary_ops(x)
    store, exports = instantiate({name: ([x], t) for name, t in terms.items()})
    bits = 32 if width <= 32 else 64
    for name, term in terms.items():
        for a in edge_values(width):
            arg = a - (1 << bits) if a >> (bits - 1) else a
            ground = smt.substitute(term, (x, smt.BitVecVal(a, width)))
            if name == "bv2int" and a >> 63:
                with pytest.raises(wasmtime.Trap):  # 2^63 or more is not an i64
                    exports[name](store, arg)
                continue
            assert raw_matches_z3(exports[name](store, arg), ground), (name, width, a)


@pytest.mark.parametrize("width", WIDTHS)
def test_int2bv_matches_z3(width: int):
    n = smt.Int("n")
    store, exports = instantiate({"f": ([n], smt.Int2BV(n, width))})
    for a in [0, 1, -1, 2, -2, (1 << 31) - 1, -(1 << 31), (1 << 63) - 1, -(1 << 63)]:
        ground = smt.Int2BV(smt.IntVal(a), width)
        assert raw_matches_z3(exports["f"](store, a), ground), (width, a)


def test_int_ops_match_z3_or_trap():
    n, m = smt.Ints("n m")
    ops = {
        "add": n + m,
        "sub": n - m,
        "mul": n * m,
        "div": n / m,
        "mod": n % m,
        "neg": -n,
        "le": smt.If(n <= m, n, m),
    }
    big = 1 << 63
    values = [
        0,
        1,
        -1,
        2,
        -2,
        7,
        -7,
        3_037_000_499,
        3_037_000_500,
        big - 1,
        -big,
        -big + 1,
    ]
    for name, term in ops.items():
        function = WasmFunction([n, m], term)
        for a in values:
            for b in values:
                ground = smt.substitute(term, (n, smt.IntVal(a)), (m, smt.IntVal(b)))
                exact = None if name in ("div", "mod") and b == 0 else z3_value(ground)
                if exact is None or not -big <= exact < big:
                    with pytest.raises(WasmTrap):
                        function(a, b)
                else:
                    assert function(a, b) == exact, (name, a, b)


def test_recursion():
    n = smt.Int("n")
    fact = smt.Function("fact_wasm", smt.IntSort(), smt.IntSort())
    fact = kd.define("fact_wasm", [n], smt.If(n <= 0, 1, n * fact(n - 1)))
    function = WasmFunction([n], fact(n))
    assert function(20) == 2432902008176640000
    with pytest.raises(WasmTrap):
        function(21)  # overflows i64
    with pytest.raises(WasmTrap):
        function(10**9)  # call stack exhausted: fact is not tail recursive


def test_and_short_circuits_recursion():
    n = smt.Int("n")
    even = smt.Function("even_wasm", smt.IntSort(), smt.BoolSort())
    even = kd.define(
        "even_wasm", [n], smt.Or(n == 0, smt.And(n != 1, n > 0, even(n - 2)))
    )
    function = WasmFunction([n], even(n))
    assert function(1_000_000) is True
    assert function(999_999) is False


def test_shared_subterms_respect_branches():
    # x * y is first reached on a path that may not run (a branch, a short-circuited
    # conjunct) and is needed again after it: its local must not be read unset.
    x, y = smt.BitVecs("x y", 32)
    xy, zero = x * y, smt.BitVecVal(0, 32)
    terms = [
        smt.If(smt.ULT(x, y), xy + 1, zero) + xy,
        smt.If(smt.And(smt.ULT(x, y), xy == 6), xy, zero) + xy,
        smt.If(smt.Implies(smt.ULT(x, y), xy == 6), zero, xy) + xy,
    ]
    for term in terms:
        function = WasmFunction([x, y], term)
        for a, b in [(5, 3), (2, 3), (1, 7)]:
            ground = smt.substitute(
                term, (x, smt.BitVecVal(a, 32)), (y, smt.BitVecVal(b, 32))
            )
            assert function(a, b) == smt.simplify(ground).as_long(), (term, a, b)


def test_shared_subterms_compile_once():
    # z3 terms are DAGs: this one has 80 nodes but unfolds to a 2^40-node tree.
    x = smt.BitVec("x", 32)
    term = x
    for _ in range(40):
        term = term * term + term
    assert len(compile_module({"f": ([x], term)})[0]) < 20_000
    expected = smt.simplify(smt.substitute(term, (x, smt.BitVecVal(3, 32))))
    assert WasmFunction([x], term)(3) == expected.as_long()
    # A shared call runs once.
    n = smt.Int("n")
    square = kd.define("square_wasm", [n], n * n)
    text, _ = compile_module({"f": ([n], square(n) + square(n))})
    assert text.count("(call $square_wasm") == 1


def test_native_decide_rejects_false_open_and_non_bool_goals():
    x = smt.BitVec("x", 8)
    with pytest.raises(ValueError):
        native_decide(smt.BitVecVal(3, 8) * 3 == 10)
    with pytest.raises(NotImplementedError):
        native_decide(smt.ForAll([x], x == x))
    with pytest.raises(NotImplementedError):
        native_decide(x == x)
    with pytest.raises(TypeError):
        native_decide(smt.IntVal(1))  # type: ignore[arg-type]


def test_native_decide_records_definitions():
    n = smt.Int("n")
    double = kd.define("double_wasm", [n], n + n)
    quadruple = kd.define("quadruple_wasm", [n], double(double(n)))
    pf = native_decide(quadruple(3) == 12)
    assert pf.reason[3:] == [quadruple.defn, double.defn]


def test_timeout():
    n = smt.Int("n")
    loop = smt.Function("loop_wasm", smt.IntSort(), smt.IntSort())
    loop = kd.define("loop_wasm", [n], loop(n))
    with pytest.raises(WasmTrap):
        WasmFunction([n], loop(n))(0, timeout=0.2)


def test_timeouts_are_per_function():
    # A timeout advances its own engine's epoch, so it must not interrupt
    # another function's call running at the same time.
    n = smt.Int("n")
    spin = smt.Function("spin_wasm", smt.IntSort(), smt.IntSort())
    spin = kd.define("spin_wasm", [n], smt.If(n <= 0, 0, spin(n - 1)))
    stuck = smt.Function("stuck_wasm", smt.IntSort(), smt.IntSort())
    stuck = kd.define("stuck_wasm", [n], stuck(n))
    slow, forever = WasmFunction([n], spin(n)), WasmFunction([n], stuck(n))
    results = []
    thread = threading.Thread(target=lambda: results.append(slow(100_000_000)))
    thread.start()
    time.sleep(0.05)
    with pytest.raises(WasmTrap):
        forever(0, timeout=0.1)
    thread.join()
    assert results == [0]


# Algebraic datatypes: structs with Wasm GC.

IntList = kd.Inductive("IntList_wasm")
IntList.declare("Nil")
IntList.declare("Cons", ("head", smt.IntSort()), ("tail", IntList))
IntList = IntList.create()

# Two recursive fields, and BitVec and Bool fields.
Tree = kd.Inductive("Tree_wasm")
Tree.declare("Leaf", ("val", smt.BitVecSort(8)))
Tree.declare("Node", ("flag", smt.BoolSort()), ("left", Tree), ("right", Tree))
Tree = Tree.create()


def int_list(xs: list[int]) -> smt.DatatypeRef:
    result = IntList.Nil
    for v in reversed(xs):
        result = IntList.Cons(v, result)
    return result


def tree(rng: random.Random, depth: int) -> smt.DatatypeRef:
    if depth == 0 or rng.random() < 0.3:
        return Tree.Leaf(smt.BitVecVal(rng.randrange(3), 8))
    return Tree.Node(
        smt.BoolVal(rng.random() < 0.5), tree(rng, depth - 1), tree(rng, depth - 1)
    )


def test_datatype_ops_match_z3():
    # z3 evaluates constructors, recognizers, accessors and equality on literals.
    rng = random.Random(0)
    lists = [
        int_list([rng.randrange(3) for _ in range(rng.randrange(4))]) for _ in range(8)
    ]
    trees = [tree(rng, 3) for _ in range(8)]
    terms = []
    for a in lists:
        terms += [IntList.is_Cons(a), smt.If(IntList.is_Cons(a), IntList.head(a), -1)]
        terms += [a == b for b in lists] + [smt.Distinct(a, IntList.Nil, lists[0])]
    for a in trees:
        terms += [a == b for b in trees]
        terms.append(smt.If(Tree.is_Node(a), Tree.flag(a), Tree.val(a) == 0))
    for term in terms:
        expected = smt.simplify(term)
        result = WasmFunction([], term)()
        assert result == (
            expected.as_long() if smt.is_int_value(expected) else smt.is_true(expected)
        ), term


def test_update_field_matches_z3():
    # On the field's constructor it replaces the field; on another, it is the identity.
    # The updated value is shared by the test and the copied fields.
    x, y = smt.Ints("x y")
    values = [int_list([1, 2]), IntList.Nil, smt.If(x > 0, int_list([x]), IntList.Nil)]
    for v in values:
        for acc, new in [(IntList.head, x * 10 + y), (IntList.tail, int_list([y]))]:
            u = v.update_field(acc, new)
            terms = [IntList.is_Cons(u), u == v]
            terms.append(smt.If(IntList.is_Cons(u), IntList.head(u), -1))
            terms.append(
                IntList.is_Cons(smt.If(IntList.is_Cons(u), IntList.tail(u), u))
            )
            for term in terms:
                function = WasmFunction([x, y], term)
                for a, b in [(2, 3), (-1, 5)]:
                    expected = smt.simplify(
                        smt.substitute(term, (x, smt.IntVal(a)), (y, smt.IntVal(b)))
                    )
                    assert function(a, b) == (
                        expected.as_long()
                        if smt.is_int_value(expected)
                        else smt.is_true(expected)
                    ), (term, a, b)


def test_datatype_accessors_in_separate_contexts():
    for fields in (1, 2):
        ctx = smt.Context()
        datatype = smt.Datatype(f"Record{fields}", ctx=ctx)
        datatype.declare(
            "record", *((f"field{i}", smt.IntSort(ctx)) for i in range(fields))
        )
        sort = datatype.create()
        values = [smt.IntVal(i + 1, ctx) for i in range(fields)]
        read = sort.accessor(0, fields - 1)(sort.constructor(0)(*values))
        assert WasmFunction([], read)() == fields


def test_scalar_arguments_and_results_in_another_context():
    ctx = smt.Context()
    x = smt.Int("x", ctx)
    flag = smt.Bool("flag", ctx)
    signed = WasmFunction([x, flag], smt.If(flag, x, -x))
    assert signed(-5, True) == -5
    assert signed(-5, False) == 5
    assert WasmFunction([flag], smt.Not(flag))(False) is True


def test_mutual_datatypes():
    Rose = smt.Datatype("Rose_wasm")
    Forest = smt.Datatype("Forest_wasm")
    Rose.declare("rose", ("label", smt.IntSort()), ("kids", Forest))
    Forest.declare("fnil")
    Forest.declare("fcons", ("first", Rose), ("rest", Forest))
    Rose, Forest = smt.CreateDatatypes(Rose, Forest)
    leaf = Rose.rose(1, Forest.fnil)
    a = Rose.rose(0, Forest.fcons(leaf, Forest.fnil))
    b = Rose.rose(0, Forest.fcons(Rose.rose(2, Forest.fnil), Forest.fnil))
    assert WasmFunction([], a == a)() is True
    assert WasmFunction([], a == b)() is False


def test_datatype_recursion():
    # Tail-recursive list functions, and equality, run as loops on long lists.
    l, acc = smt.Const("l", IntList), smt.Const("acc", IntList)
    k = smt.Int("k")
    rev = smt.Function("rev_wasm", IntList, IntList, IntList)
    rev = kd.define(
        "rev_wasm",
        [l, acc],
        smt.If(
            IntList.is_Nil(l),
            acc,
            rev(IntList.tail(l), IntList.Cons(IntList.head(l), acc)),
        ),
    )
    upto = smt.Function("upto_wasm", smt.IntSort(), IntList, IntList)
    upto = kd.define(
        "upto_wasm", [k, acc], smt.If(k <= 0, acc, upto(k - 1, IntList.Cons(k, acc)))
    )
    assert WasmFunction(
        [], rev(upto(3, IntList.Nil), IntList.Nil) == int_list([3, 2, 1])
    )()
    big = upto(100_000, IntList.Nil)
    native_decide(rev(rev(big, IntList.Nil), IntList.Nil) == big)
    with pytest.raises(ValueError):
        native_decide(rev(big, IntList.Nil) == big)


def test_equality_skips_shared_parts():
    # The tree has 61 distinct nodes but 2^60 leaves; each side builds it with
    # sharing, so only the same-reference check makes the comparison finish.
    t = Tree.Leaf(smt.BitVecVal(1, 8))
    for _ in range(60):
        t = Tree.Node(smt.BoolVal(True), t, t)
    u = Tree.Node(smt.BoolVal(False), t, t)
    v = Tree.Node(smt.BoolVal(False), t, t)
    native_decide(Tree.left(u) == Tree.right(v), timeout=5)


def test_constructors_with_identical_layouts_are_distinct():
    # Wasm types are structural: A and B are both (struct (field i64)), and every
    # nullary constructor is (struct). Only their positions in one rec group
    # make them different types, so ref.test can tell them apart.
    Same = kd.Inductive("SameLayout_wasm")
    Same.declare("A", ("a", smt.IntSort()))
    Same.declare("B", ("b", smt.IntSort()))
    Same = Same.create()
    Color = kd.Inductive("Color_wasm")
    for name in ["red", "green", "blue"]:
        Color.declare(name)
    Color = Color.create()
    a, b = Same.A(1), Same.B(1)
    terms = [Same.is_A(a), Same.is_A(b), Same.is_B(b), a == b, a == Same.A(1)]
    colors = [Color.red, Color.green, Color.blue]
    for c in colors:
        terms += [Color.is_red(c), Color.is_green(c), Color.is_blue(c)]
        terms += [c == d for d in colors]
    for term in terms:
        assert WasmFunction([], term)() == smt.is_true(smt.simplify(term)), term
    with pytest.raises(WasmTrap):
        WasmFunction([], Same.a(b))()


def test_names_do_not_collide():
    # Each pair used to map to one WAT identifier, which wasmtime rejected.
    def datatype(name: str, constructor: str, field: str, sort: smt.SortRef):
        dt = kd.Inductive(name)
        dt.declare(constructor, (field, sort))
        return dt.create()

    spaced = datatype("A B_wasm", "mk", "x", smt.IntSort())
    underscored = datatype("A_B_wasm", "mk", "y", smt.BoolSort())
    dotted = datatype("Pair_wasm.mk", "mk2", "z", smt.IntSort())  # vs Pair_wasm's mk
    pair = datatype("Pair_wasm", "mk", "w", smt.IntSort())
    n = smt.Int("n")
    eq_like = kd.define("eq_Pair_wasm", [n], n + 1)  # vs the generated equality
    helper_like = kd.define("int_add", [n], n + 2)  # vs the runtime helper
    goal = smt.And(
        spaced.x(spaced.mk(1)) == 1,
        underscored.y(underscored.mk(True)),
        dotted.z(dotted.mk2(3)) == pair.w(pair.mk(3)),
        pair.mk(1) == pair.mk(1),
        eq_like(1) == 2,
        helper_like(1) + 1 == 4,
    )
    assert WasmFunction([], goal)() is True


def test_accessor_of_wrong_constructor_traps():
    # z3 leaves head(Nil) unspecified: the cast traps, giving no answer.
    with pytest.raises(WasmTrap):
        WasmFunction([], IntList.head(IntList.Nil))()


def test_heap_values_stay_inside_wasm():
    l = smt.Const("l", IntList)
    s = smt.Unit(smt.IntVal(1))
    f = smt.Const("f", IntFun)
    for params, body in [
        ([l], IntList.is_Nil(l)),
        ([], int_list([1])),
        ([], s),
        ([f], f[1]),
        ([], smt.K(smt.IntSort(), smt.IntVal(1))),
    ]:
        with pytest.raises(NotImplementedError, match="cannot cross the wasm boundary"):
            WasmFunction(params, body)


# Sequences: Wasm GC arrays.


def seq_of(xs: list[smt.ExprRef], sort: smt.SortRef) -> smt.SeqRef:
    if not xs:
        return smt.Empty(smt.SeqSort(sort))
    if len(xs) == 1:
        return smt.Unit(xs[0])
    return smt.Concat(*(smt.Unit(x) for x in xs))


def test_sequence_names_do_not_collide():
    # A datatype named like a sequence sort, and a function named like the index helper.
    Lookalike = kd.Inductive("Seq(Int)")
    Lookalike.declare("mk", ("v", smt.IntSort()))
    Lookalike = Lookalike.create()
    n = smt.Int("n")
    index = kd.define("index", [n], n + 1)
    s = seq_of([smt.IntVal(v) for v in (5, 6, 7)], smt.IntSort())
    goal = smt.And(
        Lookalike.v(Lookalike.mk(4)) + smt.Length(s) == 7,
        s[index(0)] == 6,
    )
    assert WasmFunction([], goal)() is True
    assert WasmFunction([], smt.Length(smt.Concat(s, s)))() == 6


def test_simplified_nth_traps_out_of_range():
    # simplify writes s[i] with z3's internal seq.nth_i and seq.nth_u.
    i = smt.Int("i")
    s = seq_of([smt.IntVal(v) for v in [7, 8, 9]], smt.IntSort())
    term = smt.simplify(s[i])
    assert "seq.nth_u" in str(term)
    function = WasmFunction([i], term)
    assert [function(k) for k in range(3)] == [7, 8, 9]
    for k in (-1, 3):
        with pytest.raises(WasmTrap):
            function(k)


def test_sequence_ops_match_z3():
    # Offsets and lengths are runtime arguments, including z3's total extract and at
    # on negative and past-the-end ones. Results are observed through Length and
    # Nth against z3, not through the compiled ==, which could share a bug.
    i, n, k = smt.Ints("i n k")
    rng = random.Random(0)
    offsets = (-1, 0, 2, 5)
    for sort, value in [
        (smt.IntSort(), smt.IntVal),
        (smt.BitVecSort(8), lambda v: smt.BitVecVal(v, 8)),
    ]:
        seqs = [
            seq_of([value(rng.randrange(3)) for _ in range(m)], sort) for m in range(5)
        ]
        for s in seqs:
            terms = [s.at(i), smt.SubSeq(s, i, n), smt.Concat(smt.SubSeq(s, i, n), s)]
            terms += [smt.Concat(s, t) for t in seqs]
            for term in terms:
                length = WasmFunction([i, n], smt.Length(term))
                nth = WasmFunction([i, n, k], term[k])
                for a in offsets:
                    for b in offsets:
                        expected = smt.simplify(
                            smt.substitute(term, (i, smt.IntVal(a)), (n, smt.IntVal(b)))
                        )
                        size = smt.simplify(smt.Length(expected)).as_long()
                        assert length(a, b) == size, (term, a, b)
                        elements = [smt.simplify(expected[c]) for c in range(size)]
                        assert [nth(a, b, c) for c in range(size)] == [
                            e.as_long() for e in elements
                        ], (term, a, b)
            for t in seqs:
                expected = smt.is_true(smt.simplify(s == t))
                assert WasmFunction([], s == t)() is expected, (s, t)


def test_sequence_nth():
    s = seq_of([smt.IntVal(v) for v in (5, 6, 7)], smt.IntSort())
    assert [WasmFunction([], s[i])() for i in range(3)] == [5, 6, 7]
    # z3 leaves Nth out of range unspecified: it traps.
    for i in [-1, 3, 2**32]:
        with pytest.raises(WasmTrap):
            WasmFunction([], s[i])()


def test_contains_matches_z3():
    floats = ["0.0", "-0.0", "NaN"]  # compared as values, not with IEEE equality
    for values in [
        [smt.IntVal(v) for v in range(3)],
        [smt.FPVal(v, smt.Float32()) for v in floats],
        [smt.CharVal(c) for c in "abc"],
        [seq_of([smt.IntVal(0)] * n, smt.IntSort()) for n in range(3)],
    ]:
        seqs = [
            seq_of(list(xs), values[0].sort())
            for n in range(4)
            for xs in itertools.product(values, repeat=n)
        ]
        for s in seqs[::3] + [smt.Concat(seqs[5], seqs[-4])]:
            goals = []
            for t in seqs:
                expected = smt.simplify(smt.Contains(s, t))
                assert smt.is_true(expected) or smt.is_false(expected)
                goals.append(smt.Contains(s, t) == expected)
            assert WasmFunction([], smt.And(*goals))() is True, s


def test_nested_sequences():
    inner = [
        seq_of([smt.IntVal(v) for v in xs], smt.IntSort()) for xs in ([1], [], [1, 2])
    ]
    outer = seq_of(inner, inner[0].sort())
    other = seq_of(inner[::-1], inner[0].sort())
    assert WasmFunction([], outer == outer)() is True
    assert WasmFunction([], outer == other)() is False
    assert WasmFunction([], smt.Length(outer[2]))() == 2


# Characters and strings: a String is a sequence of code points.


def test_char_ops_match_z3():
    c, d = smt.Consts("c d", smt.CharSort())
    terms = [
        c <= d,
        c < d,
        c == d,
        c.is_digit(),
        c.to_int(),
        c.to_bv(),
        smt.CharFromBv(c.to_bv() ^ 1),
    ]
    values = [
        "\x00",
        "/",
        "0",
        "9",
        ":",
        "a",
        "\u0663",
        "\ud800",
        "\U0001f600",
        "\U0002ffff",
    ]
    for term in terms:
        function = WasmFunction([c, d], term)
        for x, y in itertools.product(values, repeat=2):
            goal = smt.substitute(term, (c, smt.CharVal(x)), (d, smt.CharVal(y)))
            result = function(x, y)
            if term.sort() == smt.CharSort():
                result = ord(result)
                goal = goal.to_int()
            kd.prove(goal == result)  # simplify leaves char.to_bv alone


def test_char_comparisons_with_python_strings():
    c = smt.Const("c", smt.CharSort())
    is_a = WasmFunction([c], c == "a")
    is_not_a = WasmFunction([c], "a" != c)
    is_digit = WasmFunction([c], smt.And("0" <= c, c <= "9"))
    between_a_and_z = WasmFunction([c], smt.And("a" < c, c < "z"))

    assert is_a("a") and not is_a("b")
    assert is_not_a("b") and not is_not_a("a")
    assert [is_digit(v) for v in "/09:"] == [False, True, True, False]
    assert [between_a_and_z(v) for v in "abz"] == [False, True, False]


def test_char_range():
    # z3 proves that no Char is above 0x2FFFF, yet accepts larger constants.
    x = smt.BitVec("x", 18)
    from_bv = WasmFunction([x], smt.CharFromBv(x))
    assert from_bv(0x2FFFF - 2**18) == "\U0002ffff"
    with pytest.raises(WasmTrap):
        from_bv(0x30000 - 2**18)
    with pytest.raises(NotImplementedError):
        WasmFunction([], smt.CharVal(0x30000))
    c = smt.Const("c", smt.CharSort())
    with pytest.raises(ValueError):
        WasmFunction([c], c)("\U00030000")


def test_strings():
    # Literals with escapes, quotes, NUL, and text that looks like z3's own escapes.
    i = smt.Int("i")
    for text in ["", "a", 'q"\\n\n\x00', "h\u00e9\u4e2d\U0001f600", "\\u{41}"]:
        literal = smt.StringVal(text.replace("\\", "\\u{5c}"))
        assert WasmFunction([], smt.Length(literal))() == len(text)
        nth = WasmFunction([i], literal[i])
        assert "".join(nth(k) for k in range(len(text))) == text
    hello = smt.StringVal("hello")
    assert WasmFunction([], hello + " w" == "hello w")() is True
    assert WasmFunction([], hello == "hellO")() is False
    assert WasmFunction([], smt.SubSeq(hello, 1, 3) == "ell")() is True
    # A String is a Seq(Char), whichever way it was built.
    assert WasmFunction([], smt.Unit(smt.CharVal("h")) + "ello" == hello)() is True
    with pytest.raises(NotImplementedError):
        WasmFunction([], smt.IndexOf(hello, "l"))


# Function values: defunctionalized into structs.

IntFun = smt.ArraySort(smt.IntSort(), smt.IntSort())


def test_functions_match_z3():
    # Closures capture variables, compose, and nest; Store and K are function values too.
    f, g = smt.Consts("f g", IntFun)
    h = smt.Const("h", smt.ArraySort(smt.IntSort(), IntFun))
    l = smt.Const("l", IntList)
    x, k, acc, m = smt.Ints("x k acc m")
    lmap = smt.Function("map_wasm", IntFun, IntList, IntList)
    lmap = kd.define(
        "map_wasm",
        [f, l],
        smt.If(
            IntList.is_Nil(l),
            IntList.Nil,
            IntList.Cons(f[IntList.head(l)], lmap(f, IntList.tail(l))),
        ),
        decreases=l,
    )
    fold = smt.Function("fold_wasm", h.sort(), smt.IntSort(), IntList, smt.IntSort())
    fold = kd.define(
        "fold_wasm",
        [h, acc, l],
        smt.If(
            IntList.is_Nil(l),
            acc,
            fold(h, h[acc][IntList.head(l)], IntList.tail(l)),
        ),
    )
    adder = kd.define("adder_wasm", [k], smt.Lambda([x], x + k))
    compose = kd.define("compose_wasm", [f, g], smt.Lambda([x], f[g[x]]))
    plus = smt.Lambda([acc], smt.Lambda([x], acc + x))
    xs = int_list([1, 2, 3, 4])
    table = smt.Store(smt.Store(smt.K(smt.IntSort(), m), 2, 100), 3, 7)
    cases = [
        (fold(plus, 0, lmap(adder(m), xs)), lambda m: 10 + 4 * m),
        (fold(plus, 0, lmap(compose(adder(m), adder(1)), xs)), lambda m: 14 + 4 * m),
        (fold(plus, 0, lmap(table, xs)), lambda m: 107 + 2 * m),
    ]
    defns = [lmap.defn, fold.defn, adder.defn, compose.defn]
    for term, expected in cases:
        function = WasmFunction([m], term)
        for value in [0, 5, -2]:
            assert function(value) == expected(value)
            kd.prove(
                smt.substitute(term, (m, smt.IntVal(value))) == expected(value),
                by=defns,
            )
    native_decide(fold(plus, 0, lmap(adder(3), xs)) == 22)


def test_function_names_do_not_collide():
    # A datatype named like a function sort, and functions named like the helpers.
    Lookalike = kd.Inductive("Array(Int, Int)")
    Lookalike.declare("mk", ("v", smt.IntSort()))
    Lookalike = Lookalike.create()
    n = smt.Int("n")
    lam0 = kd.define("lam0", [n], n + 1)
    apply = kd.define("apply", [n], n + 2)
    succ = smt.Lambda(n, n + 1)
    goal = smt.And(
        Lookalike.v(Lookalike.mk(4)) == succ[3],
        lam0(1) + apply(1) == 5,
        smt.Store(succ, 0, 7)[0] == 7,
    )
    assert WasmFunction([], goal)() is True


def test_function_equality_is_partial():
    # A function value is equal to itself; otherwise == traps (not decidable).
    x = smt.Int("x")
    succ = smt.Lambda(x, x + 1)
    assert native_decide(succ == succ)
    with pytest.raises(WasmTrap):
        WasmFunction([], smt.Lambda(x, x) == smt.Lambda(x, x + 0))()
    # Inside a datatype the same holds: a shared function field compares equal.
    Fn = smt.Datatype("FnPair_wasm")
    Fn.declare("pair", ("fun", IntFun), ("n", smt.IntSort()))
    Fn = Fn.create()
    p = Fn.pair(succ, x)
    assert WasmFunction([x], Fn.n(p) + Fn.fun(p)[x])(3) == 7
    assert WasmFunction([x], Fn.pair(succ, x) == Fn.pair(succ, x + 0))(3) is True
    with pytest.raises(WasmTrap):
        WasmFunction([x], p == Fn.pair(smt.K(smt.IntSort(), x), x))(3)


def test_contains_of_functions_is_partial():
    # Contains compares elements with ==, so it traps at the first distinct function.
    zero, one = (smt.K(smt.IntSort(), smt.IntVal(v)) for v in (0, 1))
    funs = smt.Unit(zero) + smt.Unit(one)
    assert WasmFunction([], smt.Contains(funs, smt.Unit(zero)))() is True
    # Elements with a function in them: the ints are compared first.
    Pair = kd.TupleSort(smt.IntSort(), IntFun)
    pairs = smt.Unit(Pair(0, zero)) + smt.Unit(Pair(1, one))
    assert WasmFunction([], smt.Contains(pairs, smt.Unit(Pair(1, one))))() is True
    same_int = smt.Unit(Pair(1, zero)) + smt.Unit(Pair(1, one))
    for term in [
        smt.Contains(funs, smt.Unit(one)),
        smt.Contains(same_int, smt.Unit(Pair(1, one))),
    ]:
        assert smt.is_true(smt.simplify(term))
        with pytest.raises(WasmTrap):
            WasmFunction([], term)()


def test_functions_of_functions():
    # Store's key comparison is function equality here.
    f = smt.Const("f", IntFun)
    x = smt.Int("x")
    apply3 = smt.Lambda(f, f[3])
    succ = smt.Lambda(x, x + 1)
    assert native_decide(apply3[succ] == 4)
    g = smt.K(IntFun, 0)
    assert native_decide(smt.Store(g, succ, 7)[succ] == 7)


def test_long_store_chain():
    # 100000 Stores built by a tail call, read through $apply as a loop; keys
    # never stored fall through to K.
    n = smt.Int("n")
    a = smt.Const("a", IntFun)
    fill = smt.Function("fill_wasm", smt.IntSort(), IntFun, IntFun)
    fill = kd.define(
        "fill_wasm", [n, a], smt.If(n == 0, a, fill(n - 1, smt.Store(a, n, n * n)))
    )
    big = fill(100_000, smt.K(smt.IntSort(), smt.IntVal(0)))
    assert native_decide(big[1] == 1)
    assert native_decide(big[100_000] == 10_000_000_000)
    assert native_decide(big[-1] == 0)


def test_store_over_a_closure():
    # Keys not stored still run the captured lambda.
    x, y = smt.Ints("x y")
    f = smt.Store(smt.Lambda(x, x + y), 0, 100)
    function = WasmFunction([y, x], f[x])
    assert [function(10, k) for k in (-1, 0, 1, 5)] == [9, 100, 11, 15]


def test_multi_index_arrays():
    # One index per parameter: a Store keyed by both indices over a lambda.
    # (z3's K takes a single domain sort.)
    x, y, m = smt.Ints("x y m")
    f = smt.Store(smt.Store(smt.Lambda([x, y], m * x + y), 1, 2, 100), 2, 1, -1)
    function = WasmFunction([m, x, y], f[x, y])
    for args in [(10, 1, 2), (10, 2, 1), (10, 1, 3), (10, 3, 1), (-4, 5, 6)]:
        values = [smt.IntVal(a) for a in args]
        expected = smt.simplify(smt.substitute(function.body, *zip([m, x, y], values)))
        assert function(*args) == expected.as_long()


def test_multi_index_store_differs_in_second_index():
    # Index sorts differ (Int, BitVec(8)), so swapped key fields would not
    # validate. The outer Store differs from the inner one only in its second
    # key: a read at the inner key must fall through the outer Store to the
    # inner one, and a read at neither falls through both to the lambda,
    # which captures m.
    i, m = smt.Ints("i m")
    b = smt.BitVec("b", 8)
    lam = smt.Lambda([i, b], m * i + smt.BV2Int(b))
    f = smt.Store(smt.Store(lam, 1, 2, 100), 1, 3, 200)
    function = WasmFunction([m, i, b], f[i, b])
    for args in [
        (10, 1, 2),
        (10, 1, 3),
        (10, 1, 4),
        (10, 2, 2),
        (10, 2, 3),
        (-4, 0, -1),
    ]:
        values = [smt.IntVal(args[0]), smt.IntVal(args[1]), smt.BitVecVal(args[2], 8)]
        expected = smt.simplify(smt.substitute(function.body, *zip([m, i, b], values)))
        assert function(*args) == expected.as_long()
    assert [function(10, 1, k) for k in (2, 3, 4)] == [100, 200, 14]


def test_multi_index_array_sort_names_do_not_collide():
    A = kd.Enum("IndexA", ["a"])
    B = kd.Enum("IndexB", ["b"])
    Joined = kd.Enum("IndexA*IndexB", ["joined"])
    x = smt.Const("x", A)
    y = smt.Const("y", B)
    z = smt.Const("z", Joined)

    binary = smt.Lambda([x, y], smt.IntVal(5))
    unary = smt.Lambda(z, smt.IntVal(4))
    assert WasmFunction([], binary[A.a, B.b] + unary[Joined.joined])() == 9


def test_sequences_and_functions_compose():
    # Sequences of functions, functions keyed by sequences, and nested captures.
    x, y, m = smt.Ints("x y m")
    funs = seq_of([smt.Lambda([x], x + m), smt.Lambda([x], x * m)], IntFun)
    assert WasmFunction([m, x], funs[0][x] + funs[1][x])(3, 4) == 19

    s1 = seq_of([smt.IntVal(1), smt.IntVal(2)], smt.IntSort())
    # Extract copies the elements into a separate Wasm array.
    s2 = smt.SubSeq(s1, 0, 2)
    s3 = seq_of([smt.IntVal(3)], smt.IntSort())
    tbl = smt.Store(smt.K(s1.sort(), smt.IntVal(0)), s1, smt.IntVal(42))
    assert native_decide(smt.And(tbl[s2] == 42, tbl[s3] == 0))

    nested = smt.Lambda([x], smt.Lambda([y], x + y + m))
    assert WasmFunction([m], nested[10][20])(5) == 35


def test_map_and_foldl_match_z3():
    x, y, m, k, acc = smt.Ints("x y m k acc")
    ys = smt.Const("ys", smt.SeqSort(smt.IntSort()))
    empty = smt.Empty(ys.sort())
    functions = [
        smt.Lambda([x], x * m),
        smt.Store(smt.Store(smt.K(smt.IntSort(), m), 2, 100), 3, 7),
        smt.Lambda([x], x > m),
        smt.Lambda([x], smt.Unit(x) + smt.Unit(m)),
        # A map in the function of a map, which uses both variables
        smt.Lambda([x], smt.SeqMap(smt.Lambda([y], x * 10 + y + m), smt.Unit(x))),
    ]
    folds = [
        (smt.Lambda([acc, x], acc * 10 + x), m),  # depends on the order
        (smt.Lambda([ys, x], smt.If(x > m, ys + smt.Unit(x), ys)), empty),
        (smt.Lambda([ys, x], smt.Unit(x) + ys), smt.Unit(m)),
    ]
    for n in range(4):
        xs = seq_of([smt.IntVal(v) for v in range(1, n + 1)], smt.IntSort())
        terms = [smt.SeqMap(f, xs) for f in functions]
        terms += [smt.SeqFoldLeft(f, a, xs) for f, a in folds]
        for term in terms:
            for value in (0, 1, -2):
                # z3 evaluates the term, and wasm says if it gets the same
                expected = smt.simplify(smt.substitute(term, (m, smt.IntVal(value))))
                kinds = {d.kind() for d in kd.utils.decls(expected)}
                assert kinds.isdisjoint({z3.Z3_OP_SEQ_MAP, z3.Z3_OP_SEQ_FOLDL}), (
                    expected
                )
                assert WasmFunction([m], term == expected)(value) is True, (term, value)

    # Only the elements are passed to the function
    divisors = seq_of([smt.IntVal(v) for v in (1, 0)], smt.IntSort())
    inverses = smt.SeqMap(smt.Lambda([x], 7 / x), smt.SubSeq(divisors, 0, k))
    length = WasmFunction([k], smt.Length(inverses))
    assert (length(0), length(1)) == (0, 1)
    with pytest.raises(WasmTrap):
        length(2)


def test_mapi_matches_z3():
    i, j, x, y, start = smt.Ints("i j x y start")
    xs = seq_of([smt.IntVal(1), smt.IntVal(2)], smt.IntSort())
    # The inner function captures the outer index.
    inner = smt.Lambda([j, y], i * 10 + j + y)
    nested = smt.Lambda([i, x], smt.SeqMapI(inner, x, smt.Unit(x)))
    stored = smt.Store(smt.Lambda([i, x], i * 10 + x), -1, 2, 100)
    for f, source in ((nested, xs), (stored, xs), (stored, smt.Empty(xs.sort()))):
        term = smt.SeqMapI(f, start, source)
        expected = smt.simplify(smt.substitute(term, (start, smt.IntVal(-2))))
        assert all(d.kind() != z3.Z3_OP_SEQ_MAPI for d in kd.utils.decls(expected))
        assert WasmFunction([start], term == expected)(-2) is True, term


def test_mapi_index_overflow():
    # The index traps on overflow, like any other Int
    i, x, start = smt.Ints("i x start")
    xs = seq_of([smt.IntVal(0), smt.IntVal(0)], smt.IntSort())
    last = WasmFunction([start], smt.SeqMapI(smt.Lambda([i, x], i), start, xs)[1])
    assert last(2**63 - 2) == 2**63 - 1
    with pytest.raises(WasmTrap):
        last(2**63 - 1)


def test_long_mapi_and_foldl():
    # A loop, so it does not use the stack
    n = smt.Int("n")
    xs = smt.Const("xs", smt.SeqSort(smt.IntSort()))
    doubled = smt.Function("doubled_wasm", smt.IntSort(), xs.sort(), xs.sort())
    doubled = kd.define(
        "doubled_wasm", [n, xs], smt.If(n <= 0, xs, doubled(n - 1, xs + xs))
    )
    x, i, acc = smt.Ints("x i acc")
    ones = doubled(17, smt.Unit(smt.IntVal(1)))
    total = smt.SeqFoldLeft(smt.Lambda([acc, x], acc + x), 0, ones)
    assert WasmFunction([], total)() == 2**17
    indices = smt.SeqMapI(smt.Lambda([i, x], i), 0, ones)
    total = smt.SeqFoldLeft(smt.Lambda([acc, x], acc + x), 0, indices)
    assert WasmFunction([], total)() == sum(range(2**17))


def test_clean_exit_with_live_wasm_function():
    # A WasmFunction kept alive until interpreter teardown should not print
    # wasmtime-py's "Exception ignored" errors from Store/Engine.__del__.
    code = (
        "import sys; from kdrag import smt; "
        "from kdrag.contrib.wasm import WasmFunction; "
        "x = smt.Int('x'); "
        "sys._keep_wasm = WasmFunction([x], x + 1); "
        "assert sys._keep_wasm(41) == 42"
    )
    proc = subprocess.run(
        [sys.executable, "-c", code], capture_output=True, text=True, check=True
    )
    assert "Exception ignored" not in proc.stderr
    assert "wasmtime" not in proc.stderr


# Floats. A wasm float is compared by its bits; every NaN is z3's one NaN.

FLOATS = {"f32": smt.Float32(), "f64": smt.Float64()}


def float_format(sort: smt.FPSortRef) -> str:
    return "<f" if sort.ebits() == 8 else "<d"


def float_of_bits(bits: int, sort: smt.FPSortRef) -> float:
    fmt = float_format(sort)
    return struct.unpack(fmt, bits.to_bytes(struct.calcsize(fmt), "little"))[0]


def bits_of_float(value: float, sort: smt.FPSortRef) -> int:
    return int.from_bytes(struct.pack(float_format(sort), value), "little")


def z3_bits(value: smt.FPNumRef) -> int:
    bits = smt.simplify(smt.fpToIEEEBV(value))
    assert isinstance(bits, smt.BitVecNumRef), value
    return bits.as_long()


def float_values(sort: smt.FPSortRef) -> list[smt.FPNumRef]:
    """Zeros, infinities, NaN, subnormals, ties, integer boundaries and random bits."""
    e, p = sort.ebits(), sort.sbits()
    patterns = [
        1,  # smallest subnormal
        (1 << (p - 1)) - 1,  # largest subnormal
        1 << (p - 1),  # smallest normal
        ((1 << e) - 1 << (p - 1)) - 1,  # largest finite
    ]
    rng = random.Random(p)
    patterns += [rng.getrandbits(e + p) for _ in range(4)]
    values = [float_of_bits(b, sort) for b in patterns]
    values += [0.0, math.inf, 1.0, 0.5, 1.5, 2.5, 3.0, 2.0**-p, 1.0 + 2.0 ** (1 - p)]
    values += [2.0 ** (p - 1) + 1, 128.5, 255.5, 2.0**31, 2.0**63, 2.0**64]
    values += [-v for v in values]
    return [smt.fpNaN(sort)] + [smt.FPVal(v, sort) for v in values]


def as_python(value: smt.ExprRef) -> int | float:
    """A z3 literal as a wasm argument."""
    if isinstance(value, smt.BitVecNumRef):
        n, bits = value.as_long(), 32 if value.size() <= 32 else 64
        return n - (1 << bits) if n >> (bits - 1) else n
    assert isinstance(value, smt.FPNumRef)
    return math.nan if value.isNaN() else float_of_bits(z3_bits(value), value.sort())


def same_float(got: float, want: smt.ExprRef) -> bool:
    """Is ``got`` the z3 float value ``want``: the same bits, or both NaN?"""
    assert isinstance(want, smt.FPNumRef), want
    if want.isNaN():
        return math.isnan(got)
    return bits_of_float(got, want.sort()) == z3_bits(want)


def check_float_ops(params, ops, args_list):
    """Each op agrees with z3's ``simplify``, and traps exactly where z3 leaves it unspecified."""
    store, exports = instantiate({name: (params, t) for name, t in ops.items()})
    values = (smt.is_fp_value, smt.is_bv_value, smt.is_true, smt.is_false)
    for name, term in ops.items():
        for args in args_list:
            ground = smt.simplify(smt.substitute(term, *zip(params, args)))
            if not any(is_value(ground) for is_value in values):
                with pytest.raises(wasmtime.Trap):
                    exports[name](store, *map(as_python, args))
                continue
            got = exports[name](store, *map(as_python, args))
            if isinstance(term.sort(), smt.FPSortRef):
                assert same_float(got, ground), (name, args, got, ground)
            else:
                assert raw_matches_z3(got, ground), (name, args, got, ground)


@pytest.mark.parametrize("typ", FLOATS)
def test_float_binary_ops_match_z3(typ: str):
    sort = FLOATS[typ]
    x, y = smt.FPs("x y", sort)
    ops = {
        "add": x + y,
        "sub": x - y,
        "mul": x * y,
        "div": x / y,
        "min": smt.fpMin(x, y),
        "max": smt.fpMax(x, y),
        "fp_eq": smt.fpEQ(x, y),
        "lt": x < y,
        "le": x <= y,
        "gt": x > y,
        "ge": x >= y,
        "eq": x == y,  # z3's =: NaN = NaN, +0 != -0
        "ite": smt.If(x == y, x, y),
    }
    values = float_values(sort)
    check_float_ops([x, y], ops, [(a, b) for a in values for b in values])


@pytest.mark.parametrize("typ", FLOATS)
def test_float_unary_ops_match_z3(typ: str):
    sort = FLOATS[typ]
    other = FLOATS["f64" if typ == "f32" else "f32"]
    x = smt.FP("x", sort)
    ops: dict[str, smt.ExprRef] = {
        "neg": -x,
        "abs": smt.fpAbs(x),
        "sqrt": smt.fpSqrt(smt.RNE(), x),
        "to_other": smt.fpToFP(smt.RNE(), x, other),
        "to_same": smt.fpToFP(smt.RNE(), x, sort),
        "bits": smt.fpToIEEEBV(x),
    }
    for name, pred in [
        ("nan", smt.fpIsNaN),
        ("inf", smt.fpIsInf),
        ("zero", smt.fpIsZero),
        ("normal", smt.fpIsNormal),
        ("subnormal", smt.fpIsSubnormal),
        ("negative", smt.fpIsNegative),
        ("positive", smt.fpIsPositive),
    ]:
        ops[f"is_{name}"] = pred(x)
    check_float_ops([x], ops, [(a,) for a in float_values(sort)])


@pytest.mark.parametrize("typ", FLOATS)
@pytest.mark.parametrize("width", [8, 32, 33, 64])
def test_float_of_bitvec_matches_z3(typ: str, width: int):
    sort = FLOATS[typ]
    b = smt.BitVec("b", width)
    ops = {
        "signed": smt.fpSignedToFP(smt.RNE(), b, sort),
        "unsigned": smt.fpUnsignedToFP(smt.RNE(), b, sort),
    }
    n, p = sort.ebits() + sort.sbits(), sort.sbits()
    if width == n:  # the float with these bits
        ops["of_bits"] = smt.fpBVToFP(b, sort)
        parts = [
            smt.Extract(n - 1, n - 1, b),
            smt.Extract(n - 2, p - 1, b),
            smt.Extract(p - 2, 0, b),
        ]
        ops["fp"] = smt.fpFP(*parts)
    values = edge_values(width) + [(1 << width) - (1 << k) for k in range(0, width, 7)]
    check_float_ops([b], ops, [(smt.BitVecVal(v, width),) for v in values])


def test_float_rounding_modes_other_than_rne_are_refused():
    x, y = smt.FPs("x y", smt.Float32())
    rm = smt.Const("rm", smt.RNE().sort())
    refused = [
        smt.fpAdd(smt.RTZ(), x, y),
        smt.fpSqrt(smt.RNA(), x),
        smt.fpToFP(smt.RTP(), x, smt.Float16()),
        smt.fpToFP(smt.RTN(), smt.FP("z", smt.Float64()), smt.Float32()),
        smt.fpAdd(rm, x, y),
        smt.fpRoundToIntegral(smt.RNE(), x),
        smt.fpToSBV(smt.RNE(), x, smt.BitVecSort(32)),
        smt.fpToUBV(smt.RNE(), x, smt.BitVecSort(32)),
        smt.fpRem(x, y),  # no wasm instruction
        smt.fpFMA(smt.RNE(), x, y, x),
        smt.fpToReal(x) > 0,
        smt.fpRealToFP(smt.RNE(), smt.RealVal(1) / 3, smt.Float32()) == x,
        smt.FP("h", smt.Float16()) == smt.FP("h", smt.Float16()),
    ]
    for term in refused:
        with pytest.raises(NotImplementedError):
            WasmFunction([x, y], term)


def test_floats_cross_the_boundary_exactly():
    a = smt.FP("a", smt.Float32())
    identity = WasmFunction([a], a)
    for v in [0.0, -0.0, math.inf, 2.0**-149, 1.5]:
        assert math.copysign(1, identity(v)) == math.copysign(1, v) and identity(v) == v
    assert math.isnan(identity(math.nan))
    with pytest.raises(ValueError, match="not a Float32"):
        identity(0.1)  # wasmtime would round it to the nearest f32
    with pytest.raises(ValueError, match="not a Float32"):
        identity(1e300)
    d = smt.FP("d", smt.Float64())
    assert WasmFunction([d], d + 0.2)(0.1) == 0.1 + 0.2


@pytest.mark.parametrize("typ", FLOATS)
def test_integer_arguments_to_floats_must_be_exact(typ: str):
    x = smt.FP("x", FLOATS[typ])
    identity = WasmFunction([x], x)
    assert identity(2**53) == 2**53
    with pytest.raises(ValueError, match="Float"):
        identity(2**53 + 1)  # Python's float() already rounds this integer
    with pytest.raises(ValueError, match="Float"):
        identity(2**1024)  # Python's float() overflows
    if typ == "f32":
        with pytest.raises(ValueError, match="Float32"):
            identity(2**24 + 1)  # exact in Python's float, inexact in f32
    else:
        assert identity(2**24 + 1) == 2**24 + 1


def test_native_decide_floats():
    F = smt.Float64()
    third = smt.FPVal(1.0, F) / smt.FPVal(3.0, F)
    assert native_decide(smt.FPVal(0.1, F) + smt.FPVal(0.2, F) != smt.FPVal(0.3, F))
    assert native_decide(third * 3 == smt.FPVal(1.0, F))
    with pytest.raises(WasmTrap):  # z3 leaves the order of +0 and -0 unspecified
        native_decide(
            smt.fpIsNegative(smt.fpMin(smt.fpPlusZero(F), smt.fpMinusZero(F)))
        )


def test_floats_in_heap_values():
    # Sequences, datatypes and function keys compare floats as z3 values.
    F = smt.Float32()
    nan, pz, nz = smt.fpNaN(F), smt.fpPlusZero(F), smt.fpMinusZero(F)
    Pt = kd.Struct("PtF32", ("x", F), ("y", F))
    table = smt.Store(smt.K(F, smt.IntVal(0)), pz, smt.IntVal(1))
    goals = [
        smt.Unit(nan) == smt.Unit(nan),
        smt.Unit(pz) != smt.Unit(nz),
        Pt(nan, pz) == Pt(nan, pz),
        Pt(nan, pz) != Pt(nan, nz),
        smt.And(table[pz] == 1, table[nz] == 0, table[nan] == 0),
    ]
    for goal in goals:
        assert smt.is_true(smt.simplify(goal)), goal
        assert native_decide(goal)


def test_code_definition():
    n = smt.Int("n")
    Int = smt.IntSort()
    f = smt.Function("code_f", Int, Int)
    f = kd.define("code_f", [n], smt.If(n <= 0, 0, f(n - 1) + 1))
    g = kd.define("code_g", [n], f(n) + 1)
    assert native_decide(f(5) == 5).reason[3:] == [f.defn]
    fast = kd.prove(
        smt.ForAll([n], f(n) == smt.If(n <= 0, 0, f(n - 1) + 1 + 0)), by=[f.defn]
    )
    try:
        kd.definitions.register_code_definition(kd.kernel.make_unfolding(fast))
        # Also for a call inside another definition. The proof says what was used.
        assert native_decide(g(5) == 6).reason[3:] == [g.defn, fast]
        # An equation that says nothing runs forever, but never answers wrongly.
        loop = kd.prove(smt.ForAll([n], f(n) == f(n)))
        kd.definitions.register_code_definition(kd.kernel.make_unfolding(loop))
        with pytest.raises(WasmTrap):
            WasmFunction([n], f(n))(3, timeout=0.2)
    finally:
        kd.definitions._code_definitions.pop(f, None)
    assert native_decide(f(5) == 5).reason[3:] == [f.defn]


def test_unfolding_does_not_change_execution():
    """What tactics unfold with can be impossible to compile."""
    n, m = smt.Ints("n m")
    even = kd.define("code_even", [n], n % 2 == 0)
    pf = kd.prove(
        smt.ForAll([n], even(n) == smt.Not(smt.ForAll([m], n != 2 * m))),
        by=[even.defn],
    )
    definition = even.defn
    kd.definitions.register_definition(kd.kernel.make_unfolding(pf))
    assert even.defn is pf
    assert native_decide(even(4)).reason[3:] == [definition]


def test_redefinition_does_not_change_execution(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", False)
    n = smt.Int("n")
    f = kd.define("code_twice", [n], n + 1, admit=True)
    checked = kd.define("code_twice", [n], n + 1).defn
    assert not checked.admit
    assert kd.define("code_twice", [n], n + 2).defn.admit
    assert native_decide(f(1) == 2).reason[3:] == [checked]


def test_code_definition_without_definition():
    n, y = smt.Ints("n y")
    (double,), chosen = kd.tactics.choose_fun([n], smt.Exists([y], y == 2 * n))
    with pytest.raises(NotImplementedError, match="nor a defined function"):
        WasmFunction([n], double(n))
    pf = kd.prove(smt.ForAll([n], double(n) == n + n), by=[chosen])
    kd.definitions.register_code_definition(kd.kernel.make_unfolding(pf))
    assert WasmFunction([n], double(n))(21) == 42


def test_constant_constructors():
    """Constructors without fields are i31s: in lists, arrays, sequences and =."""
    Color = kd.Enum("WasmI31Color", "Red Green Blue")
    Shape = kd.Inductive("WasmI31Shape")
    Shape.declare("Dot")
    Shape.declare("Box", ("w", smt.IntSort()), ("inner", Shape))
    Shape.declare("Tint", ("c", Color))
    Shape.declare("Gap")
    Shape = Shape.create()
    x = smt.Int("x")
    dot, gap, red = Shape.Dot, Shape.Gap, Shape.Tint(Color.Red)
    shape = smt.If(
        x == 0, dot, smt.If(x == 1, gap, smt.If(x == 2, red, Shape.Box(x, gap)))
    )
    values = [
        dot,
        gap,
        red,
        Shape.Tint(Color.Blue),
        Shape.Box(3, gap),
        Shape.Box(3, dot),
    ]
    tests = [shape == v for v in values]
    tests += [shape.is_Dot, shape.is_Gap, shape.is_Box, shape.is_Tint]
    tests += [
        smt.Concat(smt.Unit(shape), smt.Unit(dot))
        == smt.Concat(smt.Unit(gap), smt.Unit(dot)),
        smt.Store(smt.K(Shape, 0), shape, 7)[gap] == 7,
        smt.K(smt.IntSort(), shape)[5] == dot,
        smt.And(shape.is_Tint, shape.c == Color.Red),
    ]
    for i in range(4):
        for t in tests:
            want = smt.is_true(smt.simplify(smt.substitute(t, (x, smt.IntVal(i)))))
            assert WasmFunction([x], t)(i) == want, (i, t)
    with pytest.raises(WasmTrap):  # a field of a constant
        WasmFunction([x], shape.w)(0)
    assert "struct.new" not in WasmFunction([x], smt.If(x == 0, dot, gap).is_Dot).wat


# Arrays written in place.

BV8, BV16, BV64 = (smt.BitVecSort(w) for w in (8, 16, 64))
Z = smt.IntSort()

MutableNode = kd.Inductive("MutableNode")
MutableNode.declare("Var", ("v", BV8))
MutableNode.declare("Empty")
MutableNode.declare("App", ("op", Z), ("child", kd.OptionSort(BV16)))
MutableNode = MutableNode.create()


def _bits(e: smt.ExprRef) -> smt.BitVecRef:
    """``e`` as 64 bits, different for different test values."""
    if e.sort() == MutableNode:
        arg = smt.If(e.child.is_Some, _bits(e.child.val) + 1, smt.BitVecVal(0, 64))
        app = 5 * _bits(e.op) + 7 * arg + 2
        return smt.If(e.is_Var, _bits(e.v), smt.If(e.is_Empty, -1, app))
    if smt.is_bool(e):
        return smt.If(e, smt.BitVecVal(1, 64), smt.BitVecVal(0, 64))
    if smt.is_int(e):
        return smt.Int2BV(e, 64)
    if smt.is_fp(e):
        return _bits(smt.fpToIEEEBV(e))
    return smt.ZeroExt(64 - e.size(), e)


def _literal(sort: smt.SortRef, n: int) -> smt.ExprRef:
    if sort == MutableNode:
        some = kd.OptionSort(BV16).Some(smt.BitVecVal(n >> 3, 16))
        arg = some if n % 2 else kd.OptionSort(BV16).None_
        return [
            sort.Var(smt.BitVecVal(n, 8)),
            sort.Empty,
            sort.App(smt.IntVal(-n), arg),
        ][n % 3]
    if sort == smt.BoolSort():
        return smt.BoolVal(n % 2 == 1)
    if sort == smt.Float64():
        return smt.FPVal(n / 3, sort)
    return smt.IntVal(-n) if sort == Z else smt.BitVecVal(n, sort)


def _key(sort: smt.SortRef, n: smt.ExprRef) -> smt.ExprRef:
    """A key made from an Int, by each of the constructors."""
    byte = smt.Int2BV(n, 8)
    if sort != MutableNode:
        return smt.If(n == 0, sort.None_, sort.Some(byte))
    child = kd.OptionSort(BV16)
    some = smt.If(n % 2 == 0, child.Some(smt.Int2BV(n, 16)), child.None_)
    app = sort.App(n / 8, some)
    return smt.If(n % 4 == 0, sort.Var(byte), smt.If(n == -1, sort.Empty, app))


@pytest.mark.parametrize(
    "domain, range_, bits",
    [
        (BV8, BV8, None),
        (BV16, Z, None),
        (smt.BitVecSort(1), smt.BoolSort(), None),
        (BV8, smt.Float64(), None),
        (BV8, MutableNode, None),
        # hash tables, the small ones nearly full
        (Z, BV16, None),
        (BV64, smt.BoolSort(), 4),
        (Z, MutableNode, 4),
        (smt.BitVecSort(32), Z, 4),
        (BV8, BV8, 4),
        (MutableNode, BV16, 4),
        (MutableNode, MutableNode, None),
        (kd.OptionSort(BV8), Z, 4),
    ],
    ids=str,
)
def test_mutable_arrays_match_z3(domain, range_, bits):
    # z3 shares versions, so old ones are read and written after newer ones.
    rng = random.Random(0)
    j = smt.Const("j", domain)
    is_datatype = isinstance(domain, smt.DatatypeSortRef)
    width = 64 if is_datatype or domain == Z else domain.size()
    # a few keys far apart, a few next to each other, and some never stored
    numbers = {-1, 0, 1, *(rng.randrange(1 << width) for _ in range(6))}
    numbers |= {n + 1 for n in numbers}
    keys = [(n + (1 << width - 1)) % (1 << width) - (1 << width - 1) for n in numbers]
    stored = keys[:-2]
    if is_datatype:
        j = smt.Int("j")  # the key is made from it, since only scalars can be passed
        stored = keys = keys[:9]
        literals = [_key(domain, smt.IntVal(n)) for n in keys]
    else:
        literals = [
            smt.IntVal(n) if domain == Z else smt.BitVecVal(n, domain) for n in keys
        ]
    var = _key(domain, j) if is_datatype else j
    sort = smt.ArraySort(domain, range_)

    for _ in range(10):
        versions = [
            smt.K(domain, _literal(range_, rng.getrandbits(40))),
            smt.K(domain, _literal(range_, 0)),
        ]
        total = smt.BitVecVal(0, 64)  # of every read
        for _ in range(30):
            old = versions[-1] if rng.random() < 0.6 else rng.choice(versions)
            key = rng.choice([var, *literals[: len(stored)]])
            versions.append(smt.Store(old, key, _literal(range_, rng.getrandbits(40))))
            read = rng.choice(versions)[rng.choice([var, *literals])]
            total = 3 * total + _bits(read)
        f = WasmFunction([j], total, mutable=[sort] if bits is None else {sort: bits})
        for n, literal in zip(stored[:4], literals):
            literal = smt.IntVal(n) if is_datatype else literal
            want = smt.simplify(smt.substitute(total, (j, literal)))
            assert f(n) == want.as_signed_long()


def test_mutable_elements_are_read_in_parts():
    k, x = smt.Ints("k x")
    App = MutableNode.App(x, kd.OptionSort(BV16).Some(9))
    a = smt.Store(smt.Store(smt.K(Z, MutableNode.Empty), 1, App), 2, MutableNode.Var(5))
    a = smt.Store(
        a, 3, smt.If(x > 0, App, MutableNode.App(8, kd.OptionSort(BV16).None_))
    )
    e = a[k]
    terms = [
        e.op,
        e.child.val,
        smt.ZeroExt(8, e.v),
        smt.If(e.is_App, e.op, smt.If(e.is_Var, smt.BV2Int(e.v), -1)),
        # the element is overwritten between two reads of it
        smt.If(e.is_App, smt.Store(a, k, MutableNode.Empty)[k].op + e.op, 0),
        smt.If(
            e.is_App, smt.If(smt.Store(a, k, MutableNode.Empty)[k].is_App, 0, e.op), 0
        ),
        # part of it is built, or all of it, before or after reading a field
        smt.If(smt.And(e.is_App, e.child == kd.OptionSort(BV16).Some(9)), e.op, 7),
        smt.If(e == App, e.op, smt.If(e.is_App, e.op + 1, 3)),
        smt.If(smt.And(e.is_App, e == App), smt.Store(a, 4, e)[4].op, 3),
    ]
    for term in terms:
        f = WasmFunction([k, x], term, mutable=[a.sort()])
        for i, n in itertools.product(range(5), [-2, 6]):
            want = smt.simplify(
                smt.substitute(term, (k, smt.IntVal(i)), (x, smt.IntVal(n)))
            )
            if smt.is_int_value(want) or smt.is_bv_value(want):
                want = want.as_long() if smt.is_int(want) else want.as_signed_long()
                assert f(i, n) == want, (term, i, n)
            else:  # an accessor of another constructor: z3 leaves it unspecified
                with pytest.raises(WasmTrap):
                    f(i, n)
    # no struct is built to store a constructor or read a field
    empty = smt.K(Z, MutableNode.Empty)
    v = smt.Store(empty, k, MutableNode.Var(5))[x].v
    f = WasmFunction([k, x], v, mutable=[a.sort()])
    assert f(3, 3) == 5
    assert "struct.new" not in f.wat[f.wat.index("(func $entry_main") :]


def test_mutable_hash_table_traps_only_when_full():
    n = smt.Int("n")
    a = smt.Array("a", Z, Z)
    fill = smt.Function("mutable_fill", a.sort(), Z, a.sort())
    fill = kd.define(
        "mutable_fill",
        [a, n],
        smt.If(n <= 0, a, fill(smt.Store(a, 1000 * n, n), n - 1)),
        decreases=n,
    )
    filled = fill(smt.K(Z, 7), n)
    last = WasmFunction([n], filled[1000 * n], mutable={a.sort(): 3})
    missing = WasmFunction([n], filled[5], mutable={a.sort(): 3})
    assert last(8) == 8
    assert missing(7) == 7
    for f, k in [(last, 9), (missing, 8)]:
        with pytest.raises(WasmTrap):
            f(k)
    # the one key that looks like a free slot
    x = smt.BitVec("x", 64)
    b = smt.K(BV64, smt.IntVal(7))
    assert WasmFunction([x], b[x], mutable=[b.sort()])(-(1 << 63)) == 7
    stored = WasmFunction([x], smt.Store(b, x, 8)[x], mutable=[b.sort()])
    assert stored(1 - (1 << 63)) == 8
    with pytest.raises(WasmTrap):
        stored(-(1 << 63))


def test_mutable_array_versions_are_kept_for_256_writes():
    a = smt.Array("a", BV8, BV16)
    n = smt.BitVec("n", 16)
    writes = smt.Function("mutable_writes", a.sort(), BV16, a.sort())
    writes = kd.define(
        "mutable_writes",
        [a, n],
        smt.If(n == 0, a, writes(smt.Store(a, smt.Extract(7, 0, n), n), n - 1)),
        decreases=n,
    )
    start = smt.Store(smt.K(BV8, smt.BitVecVal(5, 16)), 1, 6)
    after = writes(start, n)[1]  # runs before the reads and write of ``start``
    read = WasmFunction([n], smt.Concat(after, start[1]), mutable=[a.sort()])
    fork = WasmFunction(
        [n], smt.Concat(after, smt.Store(start, 2, 9)[1]), mutable=[a.sort()]
    )
    for f in (read, fork):
        assert f(256) == 1 << 16 | 6
        with pytest.raises(WasmTrap):
            f(257)


def test_mutable_empty_arrays_can_be_shared():
    # {} is one term, so many dicts start as the same array. It is never lost.
    empty = smt.K(Z, smt.IntVal(7))
    a, k, n = smt.Array("a", Z, Z), *smt.Ints("k n")
    count = smt.Function("mutable_count", a.sort(), Z, a.sort())
    count = kd.define(
        "mutable_count",
        [a, n],
        smt.If(n <= 0, a, count(smt.Store(a, n, n), n - 1)),
        decreases=n,
    )
    b = smt.Store(empty, 5, count(empty, n)[k])
    c = smt.Store(b, 6, 60)  # b is a copy, so this one copies what b has written
    d = smt.Store(b, 8, 80)
    f = WasmFunction([n, k], d[k] * 10**8 + c[k] * 10**4 + b[k], mutable=[a.sort()])
    for size, key in itertools.product([3, 1000], [3, 5, 6, 8, 2000]):
        in_b = {5: key if key <= size else 7}
        want = [in_b | {8: 80}, in_b | {6: 60}, in_b]
        x, y, z = (array.get(key, 7) for array in want)
        assert f(size, key) == x * 10**8 + y * 10**4 + z


def test_mutable_arrays_inside_other_values():
    n = smt.BitVec("n", 8)
    a = smt.Store(smt.K(BV8, n), 1, 6)
    newer = smt.Store(a, 1, 7)
    Pair = kd.Struct("MutablePair", ("old", a.sort()), ("new", a.sort()))
    pair = Pair(a, newer)
    arrays = smt.Unit(newer) + smt.Unit(a)
    ones = smt.Unit(smt.BitVecVal(1, 8)) + smt.Unit(n)
    for term, want in [
        (smt.Concat(pair.new[1], pair.old[1]), 7 << 8 | 6),
        (smt.Concat(arrays[0][1], arrays[1][1]), 7 << 8 | 6),
        (smt.Concat(smt.SeqMap(a, ones)[0], smt.SeqMap(newer, ones)[1]), 6 << 8 | 9),
        (smt.If(pair == Pair(a, newer), n, 0), 9),
    ]:
        assert WasmFunction([n], term, mutable=[a.sort()])(9) == want


def test_mutable_rejects_what_it_cannot_hold():
    x = smt.BitVec("x", 8)
    for sort in [
        BV8,
        smt.ArraySort(BV8, BV8, BV8),
        smt.ArraySort(smt.Float32(), BV8),
        smt.ArraySort(kd.OptionSort(smt.Float32()), BV8),
        smt.ArraySort(smt.sort_of(list[int]), BV8),
        smt.ArraySort(BV8, smt.SeqSort(BV8)),
        smt.ArraySort(BV8, kd.OptionSort(smt.StringSort())),
        smt.ArraySort(BV8, smt.sort_of(list[int])),
    ]:
        with pytest.raises(NotImplementedError, match="mutable"):
            WasmFunction([x], x, mutable=[sort])
    with pytest.raises(NotImplementedError, match="4 GiB"):
        a = smt.K(Z, smt.IntVal(0))
        WasmFunction([x], a[0], mutable={a.sort(): 29})
    double = smt.Lambda(x, 2 * x)
    with pytest.raises(NotImplementedError, match="build it with K and Store"):
        WasmFunction([x], double[x], mutable=[double.sort()])
