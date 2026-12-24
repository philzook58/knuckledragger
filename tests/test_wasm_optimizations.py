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


def test_equations_replace_definitions():
    n = smt.Int("n")
    f = kd.define("eq_slow_wasm", [n], smt.If(n <= 0, 0, n + 0))
    g = smt.Function("eq_rec_wasm", smt.IntSort(), smt.IntSort())
    g = kd.define("eq_rec_wasm", [n], smt.If(n <= 0, 0, g(n - 1) + 1))
    fast = kd.prove(smt.ForAll([n], f(n) == smt.If(n <= 0, 0, n)), by=[f.defn])
    pf = native_decide(f(5) == 5, equations=[fast])
    assert pf.reason[3:] == [fast]
    # An equation that only restates the function runs forever, never answers wrongly.
    loop = kd.prove(smt.ForAll([n], g(n) == g(n)))
    with pytest.raises(WasmTrap):
        WasmFunction([n], g(n), equations=[loop])(3, timeout=0.2)
    with pytest.raises(ValueError):  # which one would win depends on the order
        WasmFunction([n], g(n), equations=[g.defn, loop])
    with pytest.raises(TypeError):
        WasmFunction([n], g(n), equations=[g(n) == g(n)])  # type: ignore[list-item]
    # Only ForAll(xs, f(xs) == e), with xs the binders in order.
    m = smt.Int("m")
    h = smt.Function("eq_two_wasm", smt.IntSort(), smt.IntSort(), smt.IntSort())
    h = kd.define("eq_two_wasm", [n, m], n + m)
    bad = [
        kd.prove(
            smt.ForAll([n], g(n + 1) == smt.If(n + 1 <= 0, 0, g(n) + 1)), by=[g.defn]
        ),
        kd.prove(smt.ForAll([n], h(n, n) == 2 * n), by=[h.defn]),
        kd.prove(smt.ForAll([n, m], h(m, n) == n + m), by=[h.defn]),
        kd.prove(smt.ForAll([n, m], g(n) == g(n) + 0 * m)),
        kd.prove(smt.ForAll([n, m], n + m == m + n)),
        kd.prove(
            smt.ForAll([n], smt.Implies(n > 0, g(n) == g(n - 1) + 1)), by=[g.defn]
        ),
        kd.prove(smt.Exists([n], g(n) == 0), by=[g.defn(smt.IntVal(0))]),
    ]
    for pf in bad:
        with pytest.raises(ValueError):
            WasmFunction([n], g(n), equations=[pf])


def test_equation_for_undefined_function():
    """McCarthy's 91 function: `define` rejects the nested recursion, so take a
    choice function and prove the recursive equation for it."""
    n, y = smt.Ints("n y")
    (m91,), chosen = kd.tactics.choose_fun(
        [n], smt.Exists([y], y == smt.If(n > 100, n - 10, 91))
    )
    eq = kd.prove(
        smt.ForAll([n], m91(n) == smt.If(n > 100, n - 10, m91(m91(n + 11)))),
        by=[chosen],
    )
    assert m91 not in kd.kernel.defns
    f = WasmFunction([n], m91(n), equations=[eq])
    assert [f(k) for k in [-5, 87, 100, 101, 200]] == [91, 91, 91, 91, 190]
    with pytest.raises(NotImplementedError):
        WasmFunction([n], m91(n))
