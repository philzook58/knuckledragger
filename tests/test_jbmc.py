"""Tests and Knuckledragger proofs for JBMC Java bytecode reflection."""

from __future__ import annotations

from pathlib import Path
import shutil
from typing import cast

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import jbmc
from kdrag.contrib.cbmc.proof import (
    PCInvariant,
    finish_meets_spec,
    prove_invariant,
)

cp = pytest.importorskip("cbmcpy")
if not hasattr(cp, "initialize_java_goto_model"):
    pytest.skip("cbmcpy lacks JBMC bindings", allow_module_level=True)

FIXTURES = Path(__file__).parent / "fixtures/jbmc"
SOURCE = FIXTURES / "JbmcReflect.java"


def concrete_trace(program: jbmc.Program, function: str, *args, world=None):
    """Find a concrete execution trace using the reflected block equations."""
    full = jbmc.java_function_name(function)
    state = smt.simplify(program.entry(full, *args, world=world))
    out, event = smt.Const("next", program.State), smt.Int("event")
    frames = {fn.constructor: fn for fn in program.functions.values()}
    trace: list[tuple[int | None, smt.ExprRef]] = [(None, state)]
    for _ in range(400):
        active = smt.simplify(program.State.frame(state))
        fn = frames[active.decl()]
        pc = smt.simplify(fn.pc(active)).as_long()
        if pc not in fn.blocks:
            return trace
        formula = fn.blocks[pc].step(state, event, out)
        while kd.utils.defined_decls(formula):
            formula = kd.rewrite.unfold(formula)
        solver = smt.Solver()
        solver.set(timeout=5000)
        goal = smt.Goal()
        goal.add(smt.simplify(formula))
        solver.add(smt.Tactic("snf")(goal)[0].as_expr())
        status = solver.check()
        if status == smt.unsat:
            return trace
        assert status == smt.sat, (fn.name, pc, solver.reason_unknown())
        model = solver.model()
        state = smt.simplify(model.eval(out, model_completion=True))
        trace.append((model.eval(event).as_long(), state))
    raise AssertionError("concrete trace exceeded test budget")


def run_concrete(program: jbmc.Program, function: str, *args, world=None):
    """Run to completion, assert no check fails, and return (signed_result, world)."""
    full = jbmc.java_function_name(function)
    trace = concrete_trace(program, full, *args, world=world)
    assert all(event == jbmc.OK_EVENT for event, _ in trace[1:]), [
        e for e, _ in trace[1:] if e != jbmc.OK_EVENT
    ]
    final = trace[-1][1]
    assert smt.is_true(smt.simplify(program.returned(full, final)))
    ret_slot = program.functions[full].return_value
    assert ret_slot is not None
    ret = smt.simplify(ret_slot(program.State.frame(final)))
    assert isinstance(ret, smt.BitVecNumRef)
    return ret.as_signed_long(), smt.simplify(program.State.world(final))


def test_jbmc_properties():
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function="JbmcReflect.div:(II)I",
    )
    props = jbmc.jbmc_properties(model, "JbmcReflect.div:(II)I")
    div_props = [
        p for p in props if "Denominator should be nonzero" in p["description"]
    ]
    assert div_props and any(p["status"] == "FAILURE" for p in div_props)

    add_model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function="JbmcReflect.add:(II)I",
    )
    add_props = jbmc.jbmc_properties(add_model, "JbmcReflect.add:(II)I")
    assert all(p["status"] == "SUCCESS" for p in add_props)


def test_concrete_arithmetic_and_calls():
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function="JbmcReflect.callHelper:(I)I",
    )
    prog = jbmc.reflect(
        model, entries=("JbmcReflect.add:(II)I", "JbmcReflect.callHelper:(I)I")
    )
    # Java int addition wraps cleanly in two's complement (no signed-overflow UB).
    max_int = smt.BitVecVal(0x7FFFFFFF, 32)
    one = smt.BitVecVal(1, 32)
    res, _ = run_concrete(prog, "JbmcReflect.add:(II)I", max_int, one)
    assert res == -(1 << 31)

    res2, _ = run_concrete(prog, "JbmcReflect.callHelper:(I)I", smt.BitVecVal(41, 32))
    assert res2 == 42


def test_concrete_arrays():
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function="JbmcReflect.makeAndSum:(I)I",
    )
    prog = jbmc.reflect(model, entries=("JbmcReflect.makeAndSum:(I)I",))
    for x in (0, 10, -5):
        res, _ = run_concrete(prog, "JbmcReflect.makeAndSum:(I)I", smt.BitVecVal(x, 32))
        assert res == 3 * x + 3


def test_concrete_objects_virtual_dispatch_and_instanceof():
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function="JbmcReflect.useBox:(IZ)I",
    )
    prog = jbmc.reflect(model, entries=("JbmcReflect.useBox:(IZ)I",))
    res_box, _ = run_concrete(
        prog, "JbmcReflect.useBox:(IZ)I", smt.BitVecVal(7, 32), smt.BitVecVal(0, 8)
    )
    assert res_box == 7

    res_dbl, _ = run_concrete(
        prog, "JbmcReflect.useBox:(IZ)I", smt.BitVecVal(7, 32), smt.BitVecVal(1, 8)
    )
    assert res_dbl == 15


def test_concrete_exceptions():
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function="JbmcReflect.catchDiv:(II)I",
        throw_runtime_exceptions=True,
    )
    prog = jbmc.reflect(model, entries=("JbmcReflect.catchDiv:(II)I",))
    res_zero, world_zero = run_concrete(
        prog,
        "JbmcReflect.catchDiv:(II)I",
        smt.BitVecVal(10, 32),
        smt.BitVecVal(0, 32),
    )
    assert res_zero == -1
    assert smt.is_true(smt.simplify(jbmc.no_exception(prog, world_zero)))

    res_ok, world_ok = run_concrete(
        prog,
        "JbmcReflect.catchDiv:(II)I",
        smt.BitVecVal(10, 32),
        smt.BitVecVal(2, 32),
    )
    assert res_ok == 5
    assert smt.is_true(smt.simplify(jbmc.no_exception(prog, world_ok)))


def test_prove_div_safe():
    """Prove JbmcReflect.div(a, b) never fails its divide-by-zero check when b != 0."""
    fn_name = "java::JbmcReflect.div:(II)I"
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function=fn_name,
    )
    prog = jbmc.reflect(model, entries=(fn_name,))
    f = prog.functions[fn_name]
    assert len(f.properties) == 1

    a, b = smt.BitVecs("a b", 32)

    # Exclude INT_MIN / -1 only for SMT's signed division edge comparison;
    # Java defines INT_MIN / -1 == INT_MIN whereas Z3's BVSDiv(INT_MIN, -1) == INT_MIN too.
    @kd.Theorem(
        smt.ForAll(
            [a, b],
            prog.meets_spec(
                fn_name,
                a,
                b,
                requires=cast(smt.BoolRef, b != 0),
                ensures=lambda r, _w: r == a / b,
            ),
        )
    )
    def div_ok(l):
        a, b = l.fixes()
        req = l.intro()

        def at_pc(state):
            frame = prog.State.frame(state)
            args = smt.And(
                f.locals[f"{fn_name}::a"](frame) == a,
                f.locals[f"{fn_name}::b"](frame) == b,
                b != 0,
            )
            assert f.return_value is not None
            done = smt.And(args, f.return_value(frame) == a / b)
            pcs = list(f.blocks)
            ret_block = [
                pc
                for pc, blk in f.blocks.items()
                if any(i.type == "SET_RETURN_VALUE" for i in blk.instructions)
            ][0]
            end_block = f.blocks[ret_block].successors[0]
            inv = {pc: args for pc in pcs}
            inv[end_block] = done
            inv[jbmc.RETURNED_PC] = done
            return inv

        inv: PCInvariant = prove_invariant(
            prog,
            prog.entry(fn_name, a, b),
            req,
            invariants={fn_name: at_pc},
            call_stacks={fn_name: lambda cs: smt.Length(cs) == 0},
        )
        finish_meets_spec(prog, l, inv, fn_name)

    assert isinstance(div_ok, kd.Proof)


def test_prove_count_up_loop_invariant():
    """Prove JbmcReflect.countUp(n) satisfies its Java assert and returns n for n >= 0."""
    fn_name = "java::JbmcReflect.countUp:(I)I"
    model = jbmc.goto_model(
        main_class="JbmcReflect",
        classpath=[FIXTURES],
        function=fn_name,
    )
    prog = jbmc.reflect(model, entries=(fn_name,))
    f = prog.functions[fn_name]
    (loop_head,) = f.loop_heads
    assert any("assertion" in p.comment for p in f.properties.values())

    # Identify key CFG positions from block structure rather than hardcoded PCs.
    call_clinit = next(
        blk.pc
        for blk in f.blocks.values()
        if blk.callee == "java::JbmcReflect.<clinit_wrapper>"
    )
    after_clinit = f.blocks[call_clinit].successors[0]
    # Branch on $assertionsDisabled -> (return_block, assert_cond_block)
    ret_block, assert_cond = f.blocks[after_clinit].successors
    # Branch on (i == n) -> (ret_block, error_block)
    assert f.blocks[assert_cond].successors[0] == ret_block
    end_block = f.blocks[ret_block].successors[0]
    loop_exit, loop_body = f.blocks[loop_head].successors
    assert loop_exit == call_clinit
    loop_back = f.blocks[loop_body].successors[0]
    init_block = next(
        pc
        for pc, blk in f.blocks.items()
        if blk.successors == (loop_head,) and pc != loop_back
    )
    entry_branch = f.blocks[f.entry_pc].successors[0]
    clinit_wrap_name = "java::JbmcReflect.<clinit_wrapper>"
    wrap_fn = prog.functions[clinit_wrap_name]
    wrap_return = wrap_fn.blocks[wrap_fn.entry_pc].successors[0]

    # Start in a world where JbmcReflect's static initializer has already run
    # (and assertions are enabled: $assertionsDisabled == 0).
    clinit_done_field = prog.globals["java::JbmcReflect::clinit_already_run"]
    assert isinstance(prog.zero_world, smt.DatatypeRef)
    initialized_world = prog.zero_world.update_field(
        clinit_done_field, smt.BoolVal(True)
    )

    n = smt.BitVec("n", 32)
    i_slot = next(v for k, v in f.locals.items() if k.endswith("::i"))
    n_slot = f.locals[f"{fn_name}::n"]

    @kd.Theorem(
        smt.ForAll(
            [n],
            prog.meets_spec(
                fn_name,
                n,
                world=initialized_world,
                requires=cast(smt.BoolRef, n >= 0),
                ensures=lambda r, _w: r == n,
            ),
        )
    )
    def count_up_ok(l):
        n = l.fix()
        req = l.intro()

        def at_pc(state):
            frame = prog.State.frame(state)
            world = prog.State.world(state)
            i = i_slot(frame)
            nv = n_slot(frame)
            base = smt.And(nv == n, n >= 0, clinit_done_field(world))
            in_loop = smt.And(base, i >= 0, i <= n)
            in_body = smt.And(base, i >= 0, i < n)
            after_inc = smt.And(base, i >= 1, i <= n)
            at_exit = smt.And(base, i == n)
            assert f.return_value is not None
            done = smt.And(at_exit, f.return_value(frame) == n)

            inv = {pc: smt.BoolVal(False) for pc in f.blocks}
            inv[f.entry_pc] = base
            inv[entry_branch] = base
            inv[init_block] = base
            inv[loop_head] = in_loop
            inv[loop_body] = in_body
            inv[loop_back] = after_inc
            inv[call_clinit] = at_exit
            inv[after_clinit] = at_exit
            inv[assert_cond] = at_exit
            inv[ret_block] = at_exit
            inv[end_block] = done
            inv[jbmc.RETURNED_PC] = done
            return inv

        def clinit_wrap_inv(state):
            world = prog.State.world(state)
            ready = clinit_done_field(world)
            inv = {pc: smt.BoolVal(False) for pc in wrap_fn.blocks}
            inv[wrap_fn.entry_pc] = ready
            inv[wrap_return] = ready
            inv[jbmc.RETURNED_PC] = ready
            return inv

        def wrap_stack(cs):
            top = cs[smt.Length(cs) - 1]
            return smt.And(
                smt.Length(cs) == 1,
                f.recognizer(top),
                f.pc(top) == call_clinit,
                n_slot(top) == n,
                n >= 0,
                i_slot(top) == n,
            )

        inv: PCInvariant = prove_invariant(
            prog,
            prog.entry(fn_name, n, world=initialized_world),
            req,
            invariants={fn_name: at_pc, clinit_wrap_name: clinit_wrap_inv},
            call_stacks={
                fn_name: lambda cs: smt.Length(cs) == 0,
                clinit_wrap_name: wrap_stack,
            },
        )
        finish_meets_spec(prog, l, inv, fn_name)

    assert isinstance(count_up_ok, kd.Proof)


@pytest.mark.skipif(shutil.which("javac") is None, reason="javac not installed")
def test_compile_java_end_to_end(tmp_path: Path):
    src = tmp_path / "Mini.java"
    src.write_text(
        "public class Mini { public static int twice(int x) { return x + x; } }\n"
    )
    out = jbmc.compile_java(src, outdir=tmp_path / "classes")
    model = jbmc.goto_model(
        main_class="Mini", classpath=[out], function="Mini.twice:(I)I"
    )
    prog = jbmc.reflect(model, entries=("Mini.twice:(I)I",))
    res, _ = run_concrete(prog, "Mini.twice:(I)I", smt.BitVecVal(21, 32))
    assert res == 42
