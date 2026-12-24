"""SIMD intrinsics: knuckledragger definitions that compile to one wasm instruction.

A ``BitVec(128)`` is a wasm ``v128``. Lane ``i`` of width ``w`` is bits
``w*i`` to ``w*i + w - 1``: lane 0 is the low bits, as in wasm. Each intrinsic is
an ordinary definition named after its instruction, so proofs unfold it like any
other; the compiler emits the instruction instead of compiling the body. That the
two agree is checked by tests, not proved.
"""

from collections.abc import Callable

import kdrag as kd
import kdrag.smt as smt

V128 = smt.BitVecSort(128)


def lanes(v: smt.BitVecRef, width: int) -> list[smt.BitVecRef]:
    """The lanes of ``v``, lane 0 first."""
    return [
        smt.Extract(width * i + width - 1, width * i, v) for i in range(128 // width)
    ]


def pack(lanes: list[smt.BitVecRef]) -> smt.BitVecRef:
    """The ``v128`` with these lanes, lane 0 first."""
    return smt.Concat(*reversed(lanes))


def _lanewise(name: str, width: int, op: Callable) -> smt.FuncDeclRef:
    """``name(a, b)`` applies ``op`` to each pair of lanes."""
    a, b = smt.Consts("a b", V128)
    lanes_ = [op(x, y) for x, y in zip(lanes(a, width), lanes(b, width))]
    return kd.define(name, [a, b], pack(lanes_))


def _shift32(name: str, op: Callable) -> smt.FuncDeclRef:
    """``name(a, s)`` shifts each 32-bit lane by ``s`` modulo 32, as wasm does."""
    a, s = smt.Const("a", V128), smt.BitVec("s", 32)
    return kd.define(name, [a, s], pack([op(x, s & 31) for x in lanes(a, 32)]))


def _splat(name: str, width: int) -> smt.FuncDeclRef:
    """``name(x)``: every lane is ``x``."""
    x = smt.BitVec("x", width)
    return kd.define(name, [x], pack([x] * (128 // width)))


def _mask(cond: smt.BoolRef, width: int) -> smt.BitVecRef:
    """All ones if ``cond``, else zero."""
    return smt.If(cond, smt.BitVecVal(-1, width), smt.BitVecVal(0, width))


i8x16_add = _lanewise("i8x16.add", 8, lambda x, y: x + y)
i8x16_add_sat_u = _lanewise(
    "i8x16.add_sat_u",
    8,
    lambda x, y: smt.If(smt.ULT(x + y, x), smt.BitVecVal(255, 8), x + y),
)
i16x8_add = _lanewise("i16x8.add", 16, lambda x, y: x + y)
i32x4_add = _lanewise("i32x4.add", 32, lambda x, y: x + y)
i32x4_sub = _lanewise("i32x4.sub", 32, lambda x, y: x - y)
i32x4_mul = _lanewise("i32x4.mul", 32, lambda x, y: x * y)
i32x4_min_s = _lanewise("i32x4.min_s", 32, lambda x, y: smt.If(x <= y, x, y))
i32x4_eq = _lanewise("i32x4.eq", 32, lambda x, y: _mask(x == y, 32))
i64x2_add = _lanewise("i64x2.add", 64, lambda x, y: x + y)
i32x4_shl = _shift32("i32x4.shl", lambda x, n: x << n)
i32x4_shr_u = _shift32("i32x4.shr_u", smt.LShR)
i32x4_splat = _splat("i32x4.splat", 32)

# The wasm instruction each definition compiles to: its name.
INTRINSICS: dict[smt.FuncDeclRef, str] = {
    f: f.name()
    for f in [
        i8x16_add,
        i8x16_add_sat_u,
        i16x8_add,
        i32x4_add,
        i32x4_sub,
        i32x4_mul,
        i32x4_min_s,
        i32x4_eq,
        i64x2_add,
        i32x4_shl,
        i32x4_shr_u,
        i32x4_splat,
    ]
}
