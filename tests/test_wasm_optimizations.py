"""Tests for the optimizations listed at the top of ``kdrag.contrib.wasm._compile``."""

import random

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import WasmFunction, WasmTrap, native_decide
from kdrag.contrib.wasm.flat import bitset, flat_array

from .test_wasm import IntList, int_list, seq_of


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


# Flat arrays: persistent arrays by rerooting.

U8, U16 = smt.BitVecSort(8), smt.BitVecSort(16)


@pytest.mark.parametrize("sort", [U8, smt.BoolSort(), smt.IntSort()], ids=str)
def test_flat_arrays_match_z3(sort):
    # Old versions stay readable and writable after newer ones are written in
    # place: z3 shares them, so they are read after later writes run.
    rng = random.Random(0)
    F = flat_array(U16, sort)

    def addr() -> smt.BitVecRef:
        return smt.BitVecVal(rng.choice([0, 1, 0xFFFF, rng.randrange(1 << 16)]), 16)

    def value() -> smt.ExprRef:
        n = rng.randrange(256)
        if sort == smt.BoolSort():
            return smt.BoolVal(n % 2 == 0)
        return smt.IntVal((n - 128) << 40) if sort == smt.IntSort() else sort.cast(n)

    for _ in range(15):
        first = value()
        versions = [(F.const(first), smt.K(U16, first))]
        reads = []
        for _ in range(20):
            # 40% of the writes are to an old version
            a, model = versions[-1] if rng.random() < 0.6 else rng.choice(versions)
            k, v = addr(), value()
            versions.append((F.set(a, k, v), smt.Store(model, k, v)))
            a, model = rng.choice(versions)
            k = addr()
            reads.append(F.get(a, k) == smt.simplify(model[k]))
        assert WasmFunction([], smt.And(reads))()
        (a, model_a), (b, model_b) = rng.choice(versions), rng.choice(versions)
        solver = smt.Solver()
        solver.add(model_a != model_b)
        assert WasmFunction([], a == b)() == (solver.check() == smt.unsat)
    a = F.const(first)
    changed = F.set(a, 1, value())
    assert WasmFunction([], F.set(changed, 1, first) == a)()


def test_flat_arrays_write_in_place():
    # 655,350 read-modify-writes threading one array take a few hundredths of
    # a second in place; copying 64 KiB per write takes seconds.
    F = flat_array(U16, U8)
    m = smt.Const("m", F.sort)
    i, n = smt.BitVec("i", 16), smt.BitVec("n", 32)
    acc = smt.BitVec("acc", 32)
    bump = smt.Function("bump_wasm", F.sort, U16, F.sort)
    step = F.set(m, i, F.get(m, i) + smt.Extract(7, 0, i))
    bump = kd.define("bump_wasm", [m, i], smt.If(i == 0xFFFF, m, bump(step, i + 1)))
    passes = smt.Function("passes_wasm", F.sort, n.sort(), F.sort)
    passes = kd.define(
        "passes_wasm", [m, n], smt.If(n == 0, m, passes(bump(m, 0), n - 1))
    )
    total = smt.Function("total_wasm", F.sort, U16, acc.sort(), acc.sort())
    total = kd.define(
        "total_wasm",
        [m, i, acc],
        smt.If(i == 0xFFFF, acc, total(m, i + 1, acc + smt.ZeroExt(24, F.get(m, i)))),
    )
    expected = sum((10 * (j & 0xFF)) & 0xFF for j in range(0xFFFF))
    ran = native_decide(total(passes(F.const(0), 10), 0, 0) == expected, timeout=1)
    # the operations the compiler replaced are among the definitions it relied on
    assert all(f.defn in ran.reason for f in (F.const, F.get, F.set))


def test_flat_arrays_are_opaque():
    F = flat_array(U16, U8)
    a = F.const(0)
    x = smt.BitVec("x", 16)
    inside = F.sort.mk(smt.Lambda([x], smt.Extract(7, 0, x)))
    for term in (a.arr[3], F.get(inside, 3)):
        with pytest.raises(NotImplementedError, match="const, get, set and =="):
            WasmFunction([], term)
    with pytest.raises(NotImplementedError, match="at most 31 bits"):
        flat_array(smt.BitVecSort(32), U8)
    with pytest.raises(NotImplementedError, match="hold Bool, Int or BitVec"):
        flat_array(U16, F.sort)


def test_records_hold_flat_arrays():
    F = flat_array(U16, U8)
    R = kd.Struct("flat_record", ("mem", F.sort), ("n", U8))
    r = R(F.set(F.const(0), 1, 7), smt.BitVecVal(2, 8))
    assert WasmFunction([], F.get(r.mem, 1) + r.n)() == 9


@pytest.mark.parametrize("width", [1, 6, 7, 20])
def test_bitset_matches_python(width):
    rng = random.Random(width)
    B = bitset(width)
    k = smt.BitVec("k", width)
    model = {rng.getrandbits(width) for _ in range(20)}
    s = B.empty
    for x in model:
        s = B.add(s, smt.BitVecVal(x, width))
    mem = WasmFunction([k], B.mem(s, k))
    near = {x ^ (1 << b) for x in model for b in (0, 5, 6) if b < width}
    assert all(mem(x) == (x in model) for x in model | near)


def test_newtypes_are_their_field():
    # A one-field, one-constructor datatype is held as its field: no struct
    Addr = kd.Struct("Addr", ("addr", smt.BitVecSort(16)))
    Wrap = kd.Struct("Wrap", ("inner", Addr))  # a newtype of a newtype
    Box = kd.Struct("Box", ("items", IntList))  # of a heap sort
    Flag = kd.Struct("Flag", ("on", smt.BoolSort()))
    AddrList = kd.Inductive("AddrList")
    AddrList.declare("ANil")
    AddrList.declare("ACons", ("ahd", Wrap), ("atl", AddrList))
    AddrList = AddrList.create()
    x, y = smt.BitVecs("x y", 16)
    a, b = Addr(x), Addr(y + 1)
    w = Wrap(smt.If(smt.ULT(x, y), a, b))
    box = Box(int_list([smt.BV2Int(x), 2]))
    xs = AddrList.ACons(w, AddrList.ACons(Wrap(b), AddrList.ANil))
    seq = smt.Unit(w) + smt.Unit(Wrap(a))
    terms = [
        Addr.addr(w.inner) + 1,
        smt.If(a == b, x, y),
        smt.If(w == Wrap(a), x, y),
        Addr.addr(a.update_field(Addr.addr, x * 3)),
        smt.If(Addr.is_Addr(a), x, y),
        smt.If(Flag.on(Flag(smt.UGT(x, y))), x, y),
        smt.Int2BV(IntList.head(box.items), 16),
        smt.If(box == Box(int_list([smt.BV2Int(y), 2])), x, y),
        Wrap.inner(AddrList.ahd(AddrList.atl(xs))).addr,
        smt.If(xs == AddrList.ACons(w, AddrList.ACons(Wrap(b), AddrList.ANil)), x, y),
        smt.If(seq[1] == Wrap(a), Addr.addr(seq[0].inner), y),
        smt.If(seq == smt.Unit(Wrap(b)) + smt.Unit(Wrap(a)), x, y),
        smt.Store(smt.K(smt.BitVecSort(16), a), x, b)[y].addr,
    ]
    for term in terms:
        function = WasmFunction([x, y], term)
        for name in ("Addr", "Wrap", "Box", "Flag"):
            assert f"(type ${name} " not in function.wat, (name, term)
        for p, q in [(2, 3), (7, 6), (5, 4), (0xFFFF, 0)]:
            want = smt.simplify(
                smt.substitute(
                    term, (x, smt.BitVecVal(p, 16)), (y, smt.BitVecVal(q, 16))
                )
            )
            assert function(p, q) == want.as_long(), (term, p, q)


def test_newtypes_of_other_representations():
    # Newtypes of a float and a char need their helpers and equality; a newtype
    # of a flat array is that array; a flat array is not itself a newtype.
    F32, F = smt.Float32(), flat_array(smt.BitVecSort(8), smt.IntSort())
    Real32 = kd.Struct("NtF32", ("val", F32))
    Letter = kd.Struct("NtChar", ("val", smt.CharSort()))
    Mem = kd.Struct("NtFlat", ("mem", F.sort))
    nan, pz, nz = smt.fpNaN(F32), smt.fpPlusZero(F32), smt.fpMinusZero(F32)
    a = smt.Unit(Letter(smt.CharVal("a")))
    m = Mem(F.set(F.const(1), 3, 4))
    assert native_decide(Real32(nan) == Real32(nan))
    assert native_decide(Real32(pz) != Real32(nz))
    assert native_decide(smt.Contains(a + a, a))
    assert WasmFunction([], F.get(m.mem, 3) + F.get(m.mem, 4))() == 5
    assert native_decide(m == Mem(F.set(F.const(1), 3, 4)))
