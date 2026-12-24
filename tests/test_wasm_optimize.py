import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import WasmFunction
from kdrag.contrib.wasm.optimize import fold, inline, specialize


def test_specialize_removes_records_and_closures():
    k = smt.BitVec("k", 64)
    B = smt.BitVecSort(32)
    # A record threaded through a loop by a defined step: inline, then specialize.
    Regs = kd.Struct("OptRegs", ("a", B), ("b", B))
    r = smt.Const("r", Regs)
    step = kd.define("opt_regs_step", [r], Regs(r.a + r.b, r.b + 1))
    run = smt.Function("opt_regs_run", Regs, k.sort(), Regs)
    run = kd.define("opt_regs_run", [r, k], smt.If(k == 0, r, run(step(r), k - 1)))
    a, b = smt.BitVecs("a b", 32)
    worker, eq = specialize(
        run, [Regs(a, b), k], [a, b, k], "opt_regs_run_w", eq=inline(run.defn, step)
    )
    entry = run(Regs(smt.BitVecVal(0, 32), smt.BitVecVal(1, 32)), k).a
    body, _ = fold(entry, worker)
    fast = WasmFunction([k], body, equations=[eq])
    # Only the worker was compiled, and it builds the record once, on exit.
    assert fast.definitions == [eq] and fast.wat.count("struct.new") == 1
    # A lambda passed to a loop.
    x, acc = smt.BitVec("x", 64), smt.BitVec("acc", 64)
    F = smt.Array("F", x.sort(), x.sort())
    it = smt.Function("opt_iter", F.sort(), k.sort(), x.sort(), x.sort())
    it = kd.define("opt_iter", [F, k, acc], smt.If(k == 0, acc, it(F, k - 1, F[acc])))
    lam = smt.Lambda(x, x * 3 + 1)
    worker2, eq2 = specialize(it, [lam, k, acc], [k, acc], "opt_iter_lam")
    entry2 = it(lam, k, smt.BitVecVal(1, 64))
    body2, _ = fold(entry2, worker2)
    fast2 = WasmFunction([k], body2, equations=[eq2])
    assert fast2.definitions == [eq2] and "$apply" not in fast2.wat
    slow, slow2 = WasmFunction([k], entry), WasmFunction([k], entry2)
    for n in [0, 1, 7, 1000]:
        assert fast(n) == slow(n)
        assert fast2(n) == slow2(n)
