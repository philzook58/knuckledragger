import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import WasmFunction
from kdrag.contrib.wasm.optimize import fold, inline, specialize


def test_worker_wrapper_removes_record():
    """A record threaded through a loop by a defined step: inline the step,
    then specialize on the record's fields."""
    k = smt.BitVec("k", 64)
    B = smt.BitVecSort(32)
    Regs = kd.Struct("OptRegs", ("a", B), ("b", B))
    r = smt.Const("r", Regs)
    step = kd.define("opt_regs_step", [r], Regs(r.a + r.b, r.b + 1))
    run = smt.Function("opt_regs_run", Regs, k.sort(), Regs)
    run = kd.define("opt_regs_run", [r, k], smt.If(k == 0, r, run(step(r), k - 1)))
    a, b = smt.BitVecs("a b", 32)
    eq = inline(run.defn, step)
    worker, eq = specialize(run, [Regs(a, b), k], [a, b, k], "opt_regs_run_w", eq=eq)
    entry = run(Regs(smt.BitVecVal(0, 32), smt.BitVecVal(1, 32)), k).a
    body, _ = fold(entry, worker)
    fast, slow = WasmFunction([k], body, equations=[eq]), WasmFunction([k], entry)
    # Only the worker was compiled, and it builds the record once, on exit.
    assert fast.definitions[0].ax is eq and len(fast.definitions) == 1
    assert fast.wat.count("struct.new") == 1
    for n in [0, 1, 7, 1000]:
        assert fast(n) == slow(n)


def test_zero_argument_workers():
    n = smt.Int("n")
    tri = smt.Function("opt_tri", smt.IntSort(), smt.IntSort())
    tri = kd.define("opt_tri", [n], smt.If(n <= 0, 0, n + tri(n - 1)))
    # A worker for a constant argument: its calls take no arguments.
    three, eq = specialize(tri, [smt.IntVal(3)], [], "opt_tri3")
    assert eq.thm.eq(three.decl() == 3 + tri(2))
    body, pf = fold(tri(3) * tri(3), three)
    assert body.eq(three.decl() * three.decl())
    assert WasmFunction([], body, equations=[eq])() == 36
    # A worker for a function of no arguments.
    c = kd.define("opt_c", [], tri(4))
    cw, eq = specialize(c, [], [], "opt_c_w")
    body, pf = fold(c() + 1, cw)
    assert body.eq(cw.decl() + 1)
    assert WasmFunction([], body, equations=[eq])() == 11
