"""The reference interpreter port: differential tests against wasmtime, and proofs.

The spec testsuite is the main check (see `contrib/wasm/PLAN.md` for how to run
it); these tests keep a small differential sample and the proof layer in CI.
"""

import math
import struct

import pytest
import wasmtime

import kdrag.smt as smt
from kdrag.contrib.wasm import verify
from kdrag.contrib.wasm.runtime import Machine, WasmTrap
from kdrag.contrib.wasm.syntax import Val

WAT = """
(module
  (memory 1)
  (data (i32.const 16) "\\01\\02\\03\\04\\fe")
  (table 4 funcref)
  (elem (i32.const 1) $double $square)
  (type $unary (func (param i32) (result i32)))
  (global $counter (mut i32) (i32.const 7))
  (func $double (type $unary) (i32.mul (local.get 0) (i32.const 2)))
  (func $square (type $unary) (i32.mul (local.get 0) (local.get 0)))
  (func $fac (export "fac") (param i64) (result i64)
    (if (result i64) (i64.eqz (local.get 0))
      (then (i64.const 1))
      (else (i64.mul (local.get 0) (call $fac (i64.sub (local.get 0) (i64.const 1)))))))
  (func (export "load") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "load8_s") (param i32) (result i32) (i32.load8_s (local.get 0)))
  (func (export "indirect") (param i32 i32) (result i32)
    (call_indirect (type $unary) (local.get 0) (local.get 1)))
  (func (export "bump") (result i32)
    (global.set $counter (i32.add (global.get $counter) (i32.const 1)))
    (global.get $counter))
  (func (export "div_s") (param i32 i32) (result i32) (i32.div_s (local.get 0) (local.get 1)))
  (func (export "rem_u") (param i64 i64) (result i64) (i64.rem_u (local.get 0) (local.get 1)))
  (func (export "store_load") (param i32 i64) (result i64)
    (i64.store offset=3 (local.get 0) (local.get 1))
    (i64.load offset=3 (local.get 0)))
  (func (export "grow") (param i32) (result i32) (memory.grow (local.get 0)))
  (func (export "pick") (param i32) (result i32)
    (block (block (block (br_table 0 1 2 (local.get 0)))
      (return (i32.const 10))) (return (i32.const 11))) (i32.const 12))
  (func (export "fill_sum") (param i32) (result i32)
    (memory.fill (i32.const 100) (i32.const 3) (local.get 0))
    (i32.add (i32.load8_u (i32.const 100)) (i32.load8_u (i32.const 103))))
  (func (export "fdiv") (param f64 f64) (result f64) (f64.div (local.get 0) (local.get 1)))
  (func (export "fmin") (param f32 f32) (result f32) (f32.min (local.get 0) (local.get 1)))
  (func (export "fnearest") (param f64) (result f64) (f64.nearest (local.get 0)))
  (func (export "trunc") (param f64) (result i32) (i32.trunc_f64_s (local.get 0)))
  (func (export "trunc_sat") (param f32) (result i64) (i64.trunc_sat_f32_u (local.get 0)))
  (func (export "convert") (param i64) (result f32) (f32.convert_i64_u (local.get 0))))
"""

CALLS = [
    ("fac", [5]),
    ("fac", [20]),
    ("load", [16]),
    ("load8_s", [20]),
    ("load", [65534]),
    ("indirect", [3, 1]),
    ("indirect", [3, 2]),
    ("indirect", [3, 0]),
    ("indirect", [3, 9]),
    ("bump", []),
    ("div_s", [7, -2]),
    ("div_s", [1, 0]),
    ("div_s", [-(2**31), -1]),
    ("rem_u", [-1, 7]),
    ("store_load", [8, -5]),
    ("grow", [1]),
    ("grow", [70000]),
    ("pick", [0]),
    ("pick", [2]),
    ("pick", [7]),
    ("fill_sum", [5]),
    ("fill_sum", [3]),
    ("fdiv", [1.0, 3.0]),
    ("fdiv", [-1.0, 0.0]),
    ("fmin", [-0.0, 0.0]),
    ("fmin", [1.5, -2.25]),
    ("fnearest", [2.5]),
    ("fnearest", [-3.5]),
    ("trunc", [-2.9]),
    ("trunc", [3e9]),
    ("trunc", [math.nan]),
    ("trunc_sat", [-5.0]),
    ("trunc_sat", [1e30]),
    ("convert", [2**64 - 1]),
]


def as_val(t: str, x) -> smt.ExprRef:
    if t == "i32":
        return Val.I32(smt.BitVecVal(x % 2**32, 32))
    if t == "i64":
        return Val.I64(smt.BitVecVal(x % 2**64, 64))
    if t == "f32":
        return Val.F32(
            smt.BitVecVal(int.from_bytes(struct.pack("<f", x), "little"), 32)
        )
    return Val.F64(smt.BitVecVal(int.from_bytes(struct.pack("<d", x), "little"), 64))


def from_val(v: smt.ExprRef):
    kind, bits = v.decl().name(), v.arg(0).as_long()
    if kind == "I32":
        return bits - 2**32 if bits >= 2**31 else bits
    if kind == "I64":
        return bits - 2**64 if bits >= 2**63 else bits
    if kind == "F32":
        return struct.unpack("<f", bits.to_bytes(4, "little"))[0]
    return struct.unpack("<d", bits.to_bytes(8, "little"))[0]


@pytest.fixture(scope="module")
def both():
    binary = bytes(wasmtime.wat2wasm(WAT))
    store = wasmtime.Store()
    theirs = wasmtime.Instance(store, wasmtime.Module(store.engine, binary), [])
    m = Machine()
    ours = m.instantiate(binary)
    return m, ours, store, theirs


def same(x, y) -> bool:
    if isinstance(x, float):
        return struct.pack("<d", x) == struct.pack("<d", y) or (
            math.isnan(x) and math.isnan(y)
        )
    return x == y


def test_matches_wasmtime(both):
    m, ours, store, theirs = both
    for name, args in CALLS:
        f = theirs.exports(store)[name]
        params = [str(t) for t in f.type(store).params]
        try:
            expected = f(store, *args)
        except wasmtime.Trap:
            expected = "trap"
        try:
            got = m.invoke(
                ours.exports[name][1], [as_val(t, x) for t, x in zip(params, args)]
            )
            got = from_val(got[0]) if got else None
        except WasmTrap:
            got = "trap"
        assert expected == "trap" and got == "trap" or same(expected, got), (
            name,
            args,
            got,
            expected,
        )


def test_trap_messages(both):
    m, ours, _, _ = both
    for name, args, message in [
        ("div_s", [1, 0], "integer divide by zero"),
        ("div_s", [-(2**31), -1], "integer overflow"),
        ("indirect", [3, 0], "uninitialized element"),
        ("indirect", [3, 9], "undefined element"),
        ("load", [-1], "out of bounds memory access"),
        ("trunc", [math.nan], "invalid conversion to integer"),
    ]:
        params = (
            ["i32", "i32"]
            if name in ("div_s", "indirect")
            else ["f64"]
            if name == "trunc"
            else ["i32"]
        )
        with pytest.raises(WasmTrap, match=message):
            m.invoke(
                ours.exports[name][1], [as_val(t, x) for t, x in zip(params, args)]
            )


def test_nan_payloads_follow_the_reference():
    """A NaN result keeps the quiet NaN input, else is the canonical NaN."""
    wat = """(module (func (export "add") (param f32 f32) (result f32) (f32.add (local.get 0) (local.get 1))))"""
    m = Machine()
    f = m.instantiate(bytes(wasmtime.wat2wasm(wat))).exports["add"][1]

    def bits(x):
        return Val.F32(smt.BitVecVal(x, 32))

    assert m.invoke(f, [bits(0x7FA0_0001), bits(0x3F80_0000)])[0].eq(
        bits(0x7FE0_0001)
    )  # made quiet
    inf, minus_inf = bits(0x7F80_0000), bits(0xFF80_0000)
    assert m.invoke(f, [inf, minus_inf])[0].eq(bits(0x7FC0_0000))


PROGRAMS = """
(module
  (func (export "add3") (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.add i32.const 3 i32.add)
  (func (export "triple") (param $n i32) (result i32) (local $i i32) (local $acc i32)
    (block $done
      (loop $top
        (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (local.set $acc (i32.add (local.get $acc) (i32.const 3)))
        (br $top)))
    (local.get $acc))
  (func (export "safe_div") (param i32 i32) (result i32)
    (i32.div_u (local.get 0) (local.get 1))))
"""


@pytest.fixture(scope="module")
def programs():
    m = Machine()
    inst = m.instantiate(bytes(wasmtime.wat2wasm(PROGRAMS)))
    return m, {k: v[1] for k, v in inst.exports.items()}


def test_prove_straight_line(programs):
    m, funcs = programs
    x, y = smt.BitVecs("x y", 32)
    pf = verify.prove_func(
        m,
        funcs["add3"],
        [Val.I32(x), Val.I32(y)],
        post=lambda r: r == Val.I32(x + y + 3),
    )
    assert (
        isinstance(pf.thm, smt.QuantifierRef) and pf.thm.num_vars() == 3
    )  # x, y, fuel


def test_prove_loop_invariant(programs):
    m, funcs = programs
    n = smt.BitVec("n", 32)
    verify.prove_func(
        m,
        funcs["triple"],
        [Val.I32(n)],
        post=lambda r: r == Val.I32(3 * n),
        invariants={0: lambda n_, i, acc: smt.And(smt.ULE(i, n), acc == 3 * i)},
    )


def test_wrong_invariant_is_rejected(programs):
    m, funcs = programs
    n = smt.BitVec("n", 32)
    with pytest.raises(ValueError, match="cannot show"):
        verify.prove_func(
            m,
            funcs["triple"],
            [Val.I32(n)],
            post=lambda r: r == Val.I32(3 * n),
            invariants={0: lambda n_, i, acc: smt.And(smt.ULE(i, n), acc == 2 * i)},
        )


def test_trap_needs_a_precondition(programs):
    m, funcs = programs
    x, y = smt.BitVecs("x y", 32)
    args = [Val.I32(x), Val.I32(y)]
    with pytest.raises(ValueError, match="halts with Trapping"):
        verify.prove_func(
            m, funcs["safe_div"], args, post=lambda r: r == Val.I32(smt.UDiv(x, y))
        )
    verify.prove_func(
        m,
        funcs["safe_div"],
        args,
        pre=y != 0,
        post=lambda r: r == Val.I32(smt.UDiv(x, y)),
    )
