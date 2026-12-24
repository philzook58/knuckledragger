"""Tests for the optimizations listed at the top of ``kdrag.contrib.wasm._compile``."""

import kdrag as kd
import kdrag.smt as smt
import pytest
from kdrag.contrib.wasm import WasmFunction, WasmTrap, native_decide

from .test_wasm import seq_of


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


def test_sequence_literals():
    x, i = smt.Ints("x i")
    a, b, c = smt.Unit(x), smt.Unit(x * x + 1), smt.Unit(smt.If(x > 0, x, -x))
    tail = smt.Concat(b, c)
    opaque = smt.SubSeq(tail, 0, x)
    for term in [
        smt.Concat(a, b, c),
        smt.Concat(smt.Concat(a, b), smt.Concat(c, a)),
        smt.Concat(b, b, b),  # one shared Unit
        smt.Concat(smt.Concat(a, tail), tail),  # a shared inner Concat
        smt.Concat(a, b, opaque),  # not a literal
        smt.Concat(opaque, a, b),
        smt.Concat(a, smt.Empty(tail.sort()), b),
    ]:
        length, nth = WasmFunction([x], smt.Length(term)), WasmFunction([x, i], term[i])
        for v in (-2, 0, 3):
            expected = smt.simplify(smt.substitute(term, (x, smt.IntVal(v))))
            size = smt.simplify(smt.Length(expected)).as_long()
            assert length(v) == size
            assert [nth(v, k) for k in range(size)] == [
                smt.simplify(expected[k]).as_long() for k in range(size)
            ], (term, v)

    # One allocation and no copies. A shared element is still computed once.
    wat = WasmFunction([x], smt.Concat(b, b, b)[x]).wat
    main = wat[wat.index('(export "main")') :]
    assert "array.new_fixed $" in main and "call $concat" not in main
    assert main.count("call $int.mul") == 1

    # Nested deeper than the Python stack allows for other terms.
    long = seq_of([x + k for k in range(2000)], smt.IntSort())
    assert WasmFunction([x, i], long[i])(5, 1999) == 2004
