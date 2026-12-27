"""Differential tests: compiled wasm against z3's own evaluation.

The compiler is trusted by ``native_decide``, so every operation is checked at
widths around the i32/i64 boundaries, on edge values where z3 and wasm disagree
natively (division by zero, INT_MIN / -1, shifts past the width).
"""

import random
import subprocess
import sys
import threading
import time

import pytest
import wasmtime

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import (
    WasmFunction,
    WasmTrap,
    new_engine,
    native_decide,
)
from kdrag.contrib.wasm._compile import bit_width, compile_module
from kdrag.contrib.wasm.stepper import Stepper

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


def test_nested_sequences():
    inner = [
        seq_of([smt.IntVal(v) for v in xs], smt.IntSort()) for xs in ([1], [], [1, 2])
    ]
    outer = seq_of(inner, inner[0].sort())
    other = seq_of(inner[::-1], inner[0].sort())
    assert WasmFunction([], outer == outer)() is True
    assert WasmFunction([], outer == other)() is False
    assert WasmFunction([], smt.Length(outer[2]))() == 2


def test_strings_are_not_compiled():
    with pytest.raises(NotImplementedError):
        WasmFunction([], smt.Length(smt.StringVal("ab")))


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


def test_multi_index_arrays_are_not_compiled():
    x, y = smt.Ints("x y")
    with pytest.raises(NotImplementedError, match="multi-index"):
        WasmFunction([], smt.Lambda([x, y], x + y)[1, 2])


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


# Stepper: a transition system that writes its arrays in place.

B3 = smt.BitVecSort(3)
sa, sb = smt.Array("a", B3, smt.IntSort()), smt.Array("b", B3, smt.IntSort())
si, sj = smt.Consts("i j", B3)
sn, sflag = smt.Int("n"), smt.Bool("flag")
_x = smt.Int("x")
bump = kd.define("bump", [sa, si, _x], smt.Store(sa, si, sa[si] + _x))


def stepper_system():
    ai, aj = sa[si], sa[sj]
    # a: a guarded swap (the second write reads the old a[i]), then a write under flag
    swap = smt.If(ai > aj, smt.Store(smt.Store(sa, si, aj), sj, ai), sa)
    step = {
        sa: smt.If(sflag, smt.Store(swap, sj + 1, sb[si] + sn), swap),
        # b: through a definition, with reads of versions of b being written,
        # then b[i] twice: the later write wins
        sb: smt.Store(
            smt.Store(
                bump(
                    sb,
                    si + 1,
                    smt.Store(sb, si, 100)[si + 1] + smt.Store(sb, sj, 7)[si],
                ),
                si,
                5 * sn,
            ),
            si,
            2 * sb[si] + 1,
        ),
        si: si + 1,
        sj: si * 3 + 1,
        sn: sn + aj,
        sflag: sn % 2 == 0,
    }
    zero = smt.K(B3, smt.IntVal(0))
    init = {sa: zero, sb: zero, si: smt.BitVecVal(0, 3), sj: smt.BitVecVal(5, 3)}
    return init | {sn: smt.IntVal(1), sflag: smt.BoolVal(True)}, step


@pytest.mark.parametrize("seed", range(3))
def test_stepper_matches_z3(seed):
    rng = random.Random(seed)
    init, step = stepper_system()
    m = Stepper(init, step)
    # z3 runs the same steps: substitute the old values, unfold, simplify
    state = dict(init)
    for k in range(8):
        for var in (sa, sb):
            x = rng.randrange(-9, 9)
            m.write(var, k, x)
            state[var] = smt.Store(state[var], k, x)
    for _ in range(10):
        assert m.run(1) == 1
        old = list(state.items())
        state = state | {
            v: kd.rewrite.full_simp(smt.substitute(t, *old)) for v, t in step.items()
        }
        for var in (sa, sb):
            want = [kd.rewrite.full_simp(state[var][k]) for k in range(8)]
            assert [m.read(var, k) for k in range(8)] == [w.py_value() for w in want]
        for var in (si, sj, sn, sflag):
            assert m.read(var) == state[var].py_value()


def test_stepper_sorts():
    W = 6
    K = smt.BitVecSort(W)
    a = smt.Array("a", K, smt.IntSort())
    i, n = smt.Const("i", K), smt.Const("n", K)
    cur, nxt = a[i], a[i + 1]
    last = i + 1 == n - 1
    # bubble sort, one compare-and-swap a step; each pass ends one place earlier
    m = Stepper(
        {a: smt.K(K, smt.IntVal(0)), i: smt.BitVecVal(0, W), n: smt.BitVecVal(63, W)},
        {
            a: smt.If(cur > nxt, smt.Store(smt.Store(a, i, nxt), i + 1, cur), a),
            i: smt.If(last, smt.BitVecVal(0, W), i + 1),
            n: smt.If(last, n - 1, n),
        },
        halt=smt.ULE(n, 1),
    )
    xs = [random.randrange(-100, 100) for _ in range(63)]
    for k, x in enumerate(xs):
        m.write(a, k, x)
    steps = m.run(10**6)
    assert steps == len(xs) * (len(xs) - 1) // 2 and m.run(10) == 0
    assert [m.read(a, k) for k in range(len(xs))] == sorted(xs)


def test_stepper_records():
    U8 = smt.BitVecSort(8)
    Cpu = kd.Struct("stepper_cpu", ("pc", B3), ("mem", smt.ArraySort(B3, U8)))
    Machine = kd.Struct("stepper_machine", ("cpu", Cpu), ("steps", smt.IntSort()))
    s = smt.Const("s", Machine)
    c = s.cpu
    # a definition over the whole record: mem[pc] := mem[pc - 1] + 1, but
    # from pc 3 jump to 5
    write = Cpu(c.pc + 1, smt.Store(c.mem, c.pc, c.mem[c.pc - 1] + 1))
    jump = Cpu(c.pc + 2, c.mem)
    tick = kd.define(
        "stepper_tick", [s], Machine(smt.If(c.pc == 3, jump, write), s.steps + 1)
    )
    mem0 = smt.Store(smt.K(B3, smt.BitVecVal(0, 8)), 7, smt.BitVecVal(40, 8))
    m = Stepper(
        {s: Machine(Cpu(smt.BitVecVal(0, 3), mem0), smt.IntVal(0))},
        {s: tick(s)},
        halt=c.pc == 7,
    )
    assert m.run(100) == 6
    assert [m.read(c.mem, k) for k in range(8)] == [41, 42, 43, 0, 0, 1, 2, 40]
    assert m.read(s.steps) == 6 and m.read(c.pc) == 7


def test_stepper_cases():
    pc, x = smt.Const("pc", B3), smt.Int("x")
    mem = smt.Array("mem", B3, smt.IntSort())
    cases = {
        0: {x: x + 1, pc: smt.BitVecVal(1, 3)},
        1: {
            mem: smt.Store(mem, si, 7 * x),
            si: si + 1,
            pc: smt.If(x < 4, smt.BitVecVal(0, 3), smt.BitVecVal(6, 3)),
        },
        6: {pc: smt.BitVecVal(5, 3)},  # 5 has no case: run stops
    }
    init = {pc: smt.BitVecVal(0, 3), x: smt.IntVal(0), si: smt.BitVecVal(0, 3)}
    init[mem] = smt.K(B3, smt.IntVal(-1))
    m = Stepper(init, on=pc, cases=cases)
    # the same machine as one step
    step = {
        v: smt.If(
            pc == 0,
            cases[0].get(v, v),
            smt.If(pc == 1, cases[1].get(v, v), cases[6].get(v, v)),
        )
        for v in (pc, x, mem, si)
    }
    one = Stepper(init, step, halt=pc == 5)
    assert m.run(100) == one.run(100) == 9
    for var in (pc, x, si):
        assert m.read(var) == one.read(var)
    assert [m.read(mem, k) for k in range(8)] == [one.read(mem, k) for k in range(8)]
    assert [m.read(mem, k) for k in range(5)] == [7, 14, 21, 28, -1]
    with pytest.raises(ValueError, match="two cases"):
        Stepper(init, on=pc, cases={0: {}, 8: {}})
    with pytest.raises(TypeError, match="not a BitVec variable"):
        Stepper(init, on=x, cases=cases)
    with pytest.raises(TypeError, match="give step, or on and cases"):
        Stepper(init, step, on=pc, cases=cases)


def test_stepper_shares_write_ports():
    from kdrag.contrib.wasm.stepper import _writes

    c, d = smt.Bools("c d")
    one = smt.Store(sa, si, 1)
    t = smt.If(c, smt.Store(one, sj, 2), smt.If(d, one, smt.Store(sa, sj, 3)))
    # at most two writes on any path: two ports, not four writes
    assert len(_writes(sa, t)) == 2


def test_stepper_rejects():
    init, step = stepper_system()
    with pytest.raises(ValueError, match="not writes to a"):
        Stepper(init, step | {sa: sb})
    with pytest.raises(ValueError, match="other than as a"):
        Stepper(init, step | {sflag: sa == sb})
    with pytest.raises(TypeError, match="not a variable"):
        Stepper(init, step | {smt.Int("m"): sn})
    xs = smt.Const("xs", smt.SeqSort(smt.IntSort()))
    with pytest.raises(TypeError, match="scalar, record or array"):
        Stepper(init | {xs: smt.Empty(xs.sort())}, step)


def test_branches_reuse_locals():
    # wasm allows 50,000 locals; a big case split has a shared subterm per case
    x = smt.BitVec("x", 16)
    leaves = [((x * k) ^ (x * k + 1)) + x * k for k in range(1000)]

    def tree(lo, hi):
        if hi - lo == 1:
            return leaves[lo]
        mid = (lo + hi) // 2
        return smt.If(smt.ULT(x, mid), tree(lo, mid), tree(mid, hi))

    f = WasmFunction([x], tree(0, 1000))
    assert f.wat.count("(local $t") == 1
    assert f(7) == ((7 * 7) ^ (7 * 7 + 1)) + 49


def test_modules_keep_only_called_helpers():
    x, y = smt.BitVecs("x y", 8)
    f = WasmFunction([x, y], smt.UDiv(x, y) + 1)
    assert "$udiv.i32" in f.wat and "$int." not in f.wat
    assert f(7, 2) == 4 and f(7, 0) == 0


def test_stepper_big_arrays():
    # 64-bit indices are paged, BitVec(32) -> Int is held directly
    B64 = smt.BitVecSort(64)
    m8 = smt.Array("m8", B64, smt.BitVecSort(8))
    m64 = smt.Array("m64", B64, B64)
    d = smt.Array("d", smt.BitVecSort(32), smt.IntSort())
    addr, acc = smt.Const("addr", B64), smt.Const("acc", smt.BitVecSort(8))
    top = smt.BitVecVal(2**64 - 1, 64)
    x = m8[addr ^ (1 << 40)] + m8[top]
    step = {
        m8: smt.Store(m8, addr, acc + x),
        m64: smt.Store(m64, ~addr, m64[addr] + smt.ZeroExt(56, acc)),
        d: smt.Store(d, smt.Extract(31, 0, addr), d[smt.Extract(31, 0, addr)] - 1),
        acc: acc + x,
        # pages that share a TLB entry, then far apart
        addr: smt.If(
            smt.Extract(0, 0, acc) == 1,
            addr + (1 << 20),
            addr * 6364136223846793005 + 1442695040888963407,
        ),
    }
    init = {
        m8: smt.Store(smt.K(B64, smt.BitVecVal(0x5A, 8)), top, smt.BitVecVal(3, 8)),
        m64: smt.K(B64, smt.BitVecVal(2**64 - 1, 64)),
        d: smt.K(smt.BitVecSort(32), smt.IntVal(7)),
        addr: smt.BitVecVal(2**63 - 5, 64),
        acc: smt.BitVecVal(1, 8),
    }
    m = Stepper(init, step)
    state = dict(init)
    for _ in range(60):
        assert m.run(1) == 1
        old = list(state.items())
        state = state | {
            v: smt.simplify(smt.substitute(t, *old)) for v, t in step.items()
        }
        a = state[addr].as_long()  # type: ignore
        for var, i in [
            (m8, a),
            (m8, a ^ (1 << 40)),
            (m64, a),
            (m64, 2**64 - 1 - a),
            (d, a % 2**32),
        ]:
            assert m.read(var, i) == smt.simplify(state[var][i]).py_value()
        assert m.read(acc) == state[acc].py_value()
    # load writes as write would, across pages
    m.load(m8, 2**64 - 5000, bytes(range(256)) * 19)
    assert [m.read(m8, 2**64 - 5000 + k) for k in (0, 4095, 4096, 4863)] == [
        0,
        255,
        0,
        255,
    ]
    assert m.read(m8, 2**64 - 5001) == smt.simplify(state[m8][2**64 - 5001]).py_value()
    m.load(d, 2**32 - 2, [-3, 4])
    assert [m.read(d, 2**32 - 2), m.read(d, 2**32 - 1), m.read(d, 0)] == [
        -3,
        4,
        m.read(d, 0),
    ]
    m.reset()
    assert m.read(m8, 2**64 - 5000) == 0x5A and m.read(m8, 2**64 - 1) == 3
    with pytest.raises(IndexError):
        m.load(d, 2**32 - 1, [1, 2])


def test_stepper_table_offset():
    # cases at the top of a 64-bit address space, through a table of 7
    pc, x = smt.Const("pc", smt.BitVecSort(64)), smt.Int("x")
    base = 2**64 - 8

    def at(k):
        return smt.BitVecVal(base + k, 64)

    cases = {
        base: {x: x + 1, pc: at(1)},
        base + 1: {pc: smt.If(x < 3, at(0), at(6))},
        base + 6: {x: x * 10, pc: at(-1)},
    }
    m = Stepper({pc: at(0), x: smt.IntVal(0)}, on=pc, cases=cases)
    assert m.run(100) == 7 and m.read(x) == 30 and m.read(pc) == base - 1
    assert "call_indirect" in m.wat
    for stop in (base + 5, base + 7):
        m.write(pc, stop)
        assert m.run(100) == 0


@pytest.mark.parametrize("bits", [12, 32, 64])
def test_stepper_words(bits):
    # Loads and stores of several bytes, against a model of the memory in Python.
    # They overlap in most steps, and some wrap around or are on two pages. With
    # 32 bits, a word that wraps around traps, and nothing else does.
    from kdrag.contrib.pcode2 import memory

    A, B64 = smt.BitVecSort(bits), smt.BitVecSort(64)
    m = smt.Array("m", A, smt.BitVecSort(8))
    at = [smt.Const(f"at{k}", A) for k in range(5)]
    x, y, out, late = (smt.Const(v, B64) for v in ("x", "y", "out", "late"))
    flag = smt.Bool("flag")

    def low(v, n):
        return smt.Extract(8 * n - 1, 0, v)

    def wide(v):
        return smt.ZeroExt(64 - v.size(), v) if v.size() < 64 else v

    rng = random.Random(bits)
    sizes = [(8, 8, 8), (8, 4, 2), (4, 8, 1), (2, 1, 8), (1, 2, 4), (4, 4, 4)]
    traps = 0
    for n0, n1, n2 in sizes:
        both = memory.write(memory.write(m, at[0], low(x, n0)), at[1], low(y, n1))
        after = smt.If(flag, both, memory.write(m, at[2], low(x, n2)))
        step = {
            m: after,
            out: wide(memory.read(m, at[3], n0)),
            late: wide(memory.read(after, at[4], n2)),
        }
        init = {v: smt.BitVecVal(0, v.size()) for v in (*at, x, y, out, late)}
        init |= {m: smt.K(A, smt.BitVecVal(0x5A, 8)), flag: smt.BoolVal(False)}
        s = Stepper(init, step)
        model = {}

        def load(a, n):
            each = [model.get((a + k) % 2**bits, 0x5A) for k in range(n)]
            return int.from_bytes(bytes(each), "little")

        def store(a, v, n):
            for k, b in enumerate((v % 2 ** (8 * n)).to_bytes(n, "little")):
                model[(a + k) % 2**bits] = b

        for _ in range(60):
            near = rng.choice([0, 4096, 2 ** (bits - 1), 2**bits - 4096])
            a = [(near + rng.randrange(-9, 9)) % 2**bits for _ in at]
            v, w, b = rng.getrandbits(64), rng.getrandbits(64), rng.random() < 0.7
            for var, value in [*zip(at, a), (x, v), (y, w), (flag, b)]:
                s.write(var, value)
            words = [(a[3], n0), (a[4], n2)]
            words += [(a[0], n0), (a[1], n1)] if b else [(a[2], n2)]
            if bits == 32 and any(i + n > 2**32 for i, n in words):
                try:
                    s.run(1)
                except WasmTrap:
                    traps += 1
                    s.reset()
                    model.clear()
                    continue
                # a word of which only some bytes are loaded, one by one
                s.reset()
                for i, x0 in model.items():
                    s.write(m, i, x0)
                for var, value in [*zip(at, a), (x, v), (y, w), (flag, b)]:
                    s.write(var, value)
            want = load(a[3], n0)
            if b:
                store(a[0], v, n0)
                store(a[1], w, n1)
            else:
                store(a[2], v, n2)
            assert s.run(1) == 1
            assert s.read(out) % 2**64 == want
            assert s.read(late) % 2**64 == load(a[4], n2)
            for k in range(-20, 20):
                assert s.read(m, (near + k) % 2**bits) % 256 == load(near + k, 1)
    assert (traps > 0) == (bits == 32)


def test_stepper_word_is_exact():
    # Only a definition that is the bytes in order is one load.
    from kdrag.contrib.pcode2 import memory
    from kdrag.contrib.wasm.stepper import _word

    A = smt.BitVecSort(64)
    m, a = smt.Array("m", A, smt.BitVecSort(8)), smt.Const("a", A)
    big_endian = kd.define("big_endian16", [m, a], smt.Concat(m[a], m[a + 1]))
    gap = kd.define("gap16", [m, a], smt.Concat(m[a + 2], m[a]))
    assert _word(memory.load(64, 2)) == ("load", 2)
    assert _word(memory.store(64, 8)) == ("store", 8)
    assert _word(big_endian) is None and _word(gap) is None


def test_stepper_slices():
    # Stopping after n steps or at halt is the same wherever the slices end.
    n = smt.BitVec("n", 64)
    s = Stepper({n: smt.BitVecVal(0, 64)}, {n: n + 1}, halt=n == 5000)
    assert s._sliced
    for size in (1, 7, 1000, 1024, 5000):
        s.reset()
        total = 0
        for k in (0, 1, 1023, 1024, 1025, 0, 900):
            s._slice = size
            assert s.run(k) == k
            total += k
            assert s.read(n) == total
        assert s.run(1 << 70) == 5000 - total and s.read(n) == 5000
        assert s.run(3) == 0


def test_stepper_timeout():
    n, stuck = smt.BitVec("n", 64), smt.Function("stuck64", *[smt.BitVecSort(64)] * 2)
    zero = smt.BitVecVal(0, 64)
    s = Stepper({n: zero}, {n: n + 1})
    start = time.perf_counter()
    with pytest.raises(WasmTrap, match="timeout after") as trap:
        s.run(1 << 62, timeout=0.2)
    assert 0.2 <= time.perf_counter() - start < 2
    # whole steps were taken, and it goes on from there
    done = int(str(trap.value).split()[2])
    assert s.read(n) == done > 0
    assert s.run(10) == 10 and s.read(n) == done + 10
    # a step that never ends is still stopped, also through another definition
    stuck = kd.define("stuck64", [n], stuck(n))
    calls = kd.define("calls_stuck64", [n], stuck(n) + 1)
    for f in (stuck, calls):
        s = Stepper({n: zero}, {n: smt.If(n == 3, f(n), n + 1)})
        assert not s._sliced and s.run(3) == 3
        with pytest.raises(WasmTrap):
            s.run(1, timeout=0.2)
    # comparing trees may take long, and lambdas may be anything
    P = kd.Inductive("TimedTree")
    P.declare("tip")
    P.declare("bin", ("left", P), ("right", P))
    P = P.create()
    t = smt.Const("t", P)
    size = kd.define("root64", [t], smt.If(t.is_tip, zero, zero + 1))
    s = Stepper({n: zero}, {n: n + size(P.bin(P.tip, P.tip))})
    assert not s._sliced and s.run(2) == 2 and s.read(n) == 2
    # arrays, and a definition that is not recursive, need no check
    a = smt.Array("a", smt.BitVecSort(64), smt.BitVecSort(8))
    s = Stepper(
        {a: smt.K(n.sort(), smt.BitVecVal(0, 8)), n: zero}, {a: smt.Store(a, n, 1)}
    )
    assert s._sliced
    twice = kd.define("twice64", [n], n + n)
    s = Stepper({n: zero + 1}, {n: twice(twice(n))})
    assert s._sliced and s.run(5) == 5 and s.read(n) == 4**5


def test_stepper_chained_cases():
    # Cases call each other, but run still stops after n steps, or without a case.
    pc, n = smt.BitVec("pc", 8), smt.BitVec("n", 32)
    cases = {
        0: {n: n + 1, pc: smt.If(n == 7, smt.BitVecVal(9, 8), smt.BitVecVal(1, 8))},
        1: {n: n + 2, pc: smt.BitVecVal(0, 8)},
    }
    s = Stepper({pc: smt.BitVecVal(0, 8), n: smt.BitVecVal(1, 32)}, on=pc, cases=cases)
    assert [s.run(k) for k in (0, 1, 2, 100)] == [0, 1, 2, 2]
    assert (s.read(pc), s.read(n)) == (9, 8)
    assert s.run(5) == 0
