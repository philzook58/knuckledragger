"""Tests for the optimizations listed at the top of ``kdrag.contrib.wasm._compile``."""

import random

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import WasmFunction, WasmTrap, native_decide, simd
from kdrag.contrib.wasm.flat import bitset, flat_array
from kdrag.contrib.wasm.stepper import Stepper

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


# Flat arrays: persistent arrays as diffs.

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


def test_v128_in_heap_values():
    v, w = smt.BitVecVal(1 << 100, 128), smt.BitVecVal(5, 128)
    R = kd.Struct("SimdRecord", ("v", simd.V128), ("n", smt.IntSort()))
    seq = smt.Unit(v) + smt.Unit(w)
    table = smt.Store(smt.K(simd.V128, smt.IntVal(0)), v, 3)
    for goal in [
        R(v, 1) != R(w, 1),
        seq == smt.Unit(v) + smt.Unit(w),
        smt.And(table[v] == 3, table[w] == 0),
    ]:
        assert native_decide(goal)


def test_intrinsics_are_reasons():
    one = smt.BitVecVal(1, 128)
    pf = native_decide(simd.i32x4_add(one, one) == smt.BitVecVal(2, 128))
    axioms = [r.thm for r in pf.reason if isinstance(r, kd.Proof)]
    assert any(simd.i32x4_add.defn.thm.eq(thm) for thm in axioms)


def test_sequences_share_buffers():
    # Random programs that reuse old versions, so that appends to one buffer branch.
    rng = random.Random(0)
    sort = smt.SeqSort(smt.IntSort())
    for _ in range(60):
        terms, lists = [smt.Empty(sort), smt.Unit(smt.IntVal(7))], [[], [7]]
        for _ in range(14):
            # half the time one of the last versions, so that chains get long
            recent = rng.random() < 0.5
            a = len(terms) - 1 - rng.randrange(2) if recent else rng.randrange(len(terms))
            b = rng.randrange(len(terms))
            match rng.choice(["push", "push_front", "push", "concat", "extract"]):
                case "push":
                    x = rng.randrange(9)
                    new = smt.Concat(terms[a], smt.Unit(smt.IntVal(x))), lists[a] + [x]
                case "push_front":
                    x = rng.randrange(9)
                    new = smt.Concat(smt.Unit(smt.IntVal(x)), terms[a]), [x] + lists[a]
                case "concat":
                    new = smt.Concat(terms[a], terms[b]), lists[a] + lists[b]
                case _:
                    i, n = rng.randrange(4), rng.randrange(6)
                    new = smt.SubSeq(terms[a], i, n), lists[a][i : i + n]
            if len(new[1]) <= 40:
                terms.append(new[0])
                lists.append(new[1])
        # Compared only after every version was built.
        expected = [
            smt.Concat(*[smt.Empty(sort)] * 2, *[smt.Unit(smt.IntVal(x)) for x in xs])
            for xs in lists
        ]
        checks = [t == e for t, e in zip(terms, expected)]
        checks += [smt.Length(t) == len(xs) for t, xs in zip(terms, lists)]
        assert WasmFunction([], smt.And(*checks))()


def test_appending_is_linear():
    n, i, acc = smt.Int("n"), smt.Int("i"), smt.Const("acc", smt.SeqSort(smt.IntSort()))
    squares = smt.Function("squares", n.sort(), n.sort(), acc.sort(), acc.sort())
    squares = kd.define(
        "squares",
        [n, i, acc],
        smt.If(i >= n, acc, squares(n, i + 1, acc + smt.Unit(i * i))),
    )
    f = WasmFunction([n, i], squares(n, 0, smt.Empty(acc.sort()))[i])
    # 8 minutes if each append copied the sequence
    assert f(300_000, 299_999, timeout=10) == 299_999**2
    with pytest.raises(WasmTrap):  # past the end, though the buffer goes on
        f(3, 3)


def test_prepending_is_linear():
    n, i, acc = smt.Int("n"), smt.Int("i"), smt.Const("acc", smt.SeqSort(smt.IntSort()))
    count = smt.Function("count", n.sort(), acc.sort(), acc.sort())
    down = kd.define(
        "count", [n, acc], smt.If(n <= 0, acc, count(n - 1, smt.Unit(n) + acc))
    )
    f = WasmFunction([n, i], down(n, smt.Empty(acc.sort()))[i])
    assert f(300_000, 299_999, timeout=10) == 300_000
    # Both ends in turn: n, ..., 2, 1, -1, -2, ..., -n
    both = smt.Function("both", n.sort(), n.sort(), acc.sort(), acc.sort())
    step = smt.Unit(i) + acc + smt.Unit(-i)
    both = kd.define(
        "both",
        [n, i, acc],
        smt.If(i > n, acc, both(n, i + 1, step)),
        decreases=smt.If(i > n, smt.IntVal(0), n + 1 - i),
    )
    f = WasmFunction([n, i], both(n, 1, smt.Empty(acc.sort()))[i])
    assert f(200_000, 0, timeout=10) == 200_000
    assert f(200_000, 200_000, timeout=10) == -1
