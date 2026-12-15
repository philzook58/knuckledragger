"""Differential tests: compiled wasm against z3's own evaluation.

The compiler is trusted by ``native_decide``, so every operation is checked at
widths around the i32/i64 boundaries, on edge values where z3 and wasm disagree
natively (division by zero, INT_MIN / -1, shifts past the width).
"""

import random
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
from kdrag.contrib.wasm import simd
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


# SIMD: BitVec(128) is v128; intrinsics are definitions compiled to one instruction.


def test_intrinsics_match_definitions():
    # The instruction and the definition's body, evaluated by z3, agree. Bytes
    # near 0x00/0x7f/0x80/0xff and shifts near the lane width are where lane,
    # sign and wrap-around mistakes show.
    rng = random.Random(0)

    def arg(sort: smt.SortRef) -> smt.BitVecRef:
        if sort == simd.V128:
            edge = [0, 1, 0x7F, 0x80, 0xFF]
            value = sum(
                rng.choice(edge + [rng.randrange(256)]) << (8 * i) for i in range(16)
            )
        else:
            value = rng.choice([0, 1, 31, 32, 33, rng.randrange(2**32)])
        return smt.BitVecVal(value, sort.size())

    for f in simd.INTRINSICS:
        defn = kd.kernel.defns[f]
        for _ in range(40):
            args = [arg(a.sort()) for a in defn.args]
            expected = smt.simplify(smt.substitute(defn.body, *zip(defn.args, args)))
            assert WasmFunction([], f(*args) == expected)(), (f, args)


def test_simd_lanes():
    xs = [smt.BitVecVal(v, 32) for v in (1, 2, 3, 4)]
    v = simd.pack(xs)
    assert WasmFunction([], smt.Extract(31, 0, v))() == 1  # lane 0 is the low bits
    assert WasmFunction([], smt.And([x == y for x, y in zip(simd.lanes(v, 32), xs)]))()
    a, b, acc = smt.Consts("a b acc", simd.V128)
    n = smt.BitVec("n", 32)
    hsum = kd.define("hsum_wasm", [a], smt.Sum(simd.lanes(a, 32)))
    # Proofs unfold an intrinsic like any definition.
    l = kd.Lemma(smt.ForAll([a, b], hsum(simd.i32x4_add(a, b)) == hsum(a) + hsum(b)))
    _a, _b = l.fixes()
    l.unfold(hsum, simd.i32x4_add)  # z3 is slow with the definitions as equations
    l.auto()
    l.qed()
    # Four running sums in one v128: k, 2k, 3k, 4k for k = n down to 1.
    vsum = smt.Function("vsum_wasm", smt.BitVecSort(32), simd.V128, simd.V128)
    step = simd.pack([n, 2 * n, 3 * n, 4 * n])
    vsum = kd.define(
        "vsum_wasm",
        [n, acc],
        smt.If(n == 0, acc, vsum(n - 1, simd.i32x4_add(acc, step))),
    )
    native_decide(hsum(vsum(1000, smt.BitVecVal(0, 128))) == 10 * 1000 * 1001 // 2)


def test_v128_rejects_other_operations():
    one = smt.BitVecVal(1, 128)
    for term in [one + one == 2, smt.ULT(one, 2), smt.Extract(40, 9, one) == 0]:
        with pytest.raises(NotImplementedError):
            WasmFunction([], term)
    v = smt.Const("v", simd.V128)
    with pytest.raises(NotImplementedError, match="cannot cross the wasm boundary"):
        WasmFunction([v], v == v)
