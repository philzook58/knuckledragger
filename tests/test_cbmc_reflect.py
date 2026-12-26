"""Proof and concrete regressions against the actual reflected equations."""

from pathlib import Path
import shutil
import subprocess
from typing import cast

import pytest
from z3 import Z3_OP_DT_UPDATE_FIELD

import kdrag as kd
from kdrag import smt
from kdrag.datatype import datatype_replace
from kdrag.contrib.cbmc import (
    RETURNED_PC,
    STANDARD_CHECKS,
    UnsupportedGoto,
    goto_model,
    reflect,
)

cp = pytest.importorskip("cbmcpy")
if not hasattr(cp, "code_contractst"):
    pytest.skip("cbmcpy is too old", allow_module_level=True)
SOURCE = Path(__file__).parent / "fixtures/cbmc_reflect.c"
CONTRACTS = SOURCE.with_name("cbmc_contract.c")


def cbmc_verdicts(model, function):
    from kdrag.contrib.cbmc import cbmc_properties

    try:
        return cbmc_properties(model, function)
    except FileNotFoundError:
        raise pytest.skip.Exception("no cbmc binary")


def load(entries, **kwargs):
    return reflect(goto_model(SOURCE, function=entries[0]), entries=entries, **kwargs)


@pytest.fixture(scope="module")
def program():
    return load(("count_up", "observe_loop", "call_case", "fails_before_assume"))


def concrete_trace(program, function, *args, world=None):
    """Find a concrete sequence of steps using the generated block equations."""
    state = smt.simplify(program.entry(function, *args, world=world))
    out, event = smt.Const("next", program.State), smt.Int("event")
    frames = {fn.constructor: fn for fn in program.functions.values()}
    trace = [(None, state)]
    for _ in range(300):
        active = smt.simplify(program.State.frame(state))
        fn = frames[active.decl()]
        pc = smt.simplify(fn.pc(active)).as_long()
        if pc not in fn.blocks:  # returned, or stopped out of object IDs
            return trace
        # Unfold the block and the memory operations it uses.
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
        m = solver.model()
        state = smt.simplify(m.eval(out, model_completion=True))
        trace.append((m.eval(event).as_long(), state))
    raise AssertionError("concrete trace exceeded the test budget")


def assert_result(program, name, state, expected):
    assert smt.is_true(smt.simplify(program.returned(name, state)))
    return_slot = program.functions[name].return_value
    assert smt.simplify(return_slot(program.State.frame(state))).as_long() == expected


def test_concrete_loop(program):
    for n in (0, 1, 4):
        trace = concrete_trace(program, "count_up", n)
        assert all(event == 0 for event, _ in trace[1:])
        assert_result(program, "count_up", trace[-1][1], n)


def test_pretty_function_includes_every_block(program):
    fn = program.functions["count_up"]
    display = fn.pretty()
    assert display.startswith(f"count_up (entry PC {fn.entry_pc})")
    for block in fn.blocks.values():
        assert f"PC {block.pc}  {block.name}" in display
        assert f"{block.name.rsplit('.', 1)[-1]}(before," in display
    assert "CFG successors:" in display
    assert "  assert(i == n);" in display
    assert display.count("  unsigned i = 0;") == 1
    # macOS <assert.h> lowers assert() through __assert_rtn, so the exact
    # GOTO text differs by platform; check the raw instructions are shown.
    raw = fn.pretty(show_goto=True)
    for block in fn.blocks.values():
        for i in block.instructions:
            assert i.text in raw
    assert "ASSERT" in raw and "ASSERT" not in display
    overview = fn.pretty(show_equations=False)
    assert "Check (failure event" in overview and "assertion i == n" in overview
    assert "(before," not in overview
    (site,) = fn.properties.values()
    # The assertion sits in the loop's exit block.
    selected = fn.pretty(pc=fn.block_at(site.location_number).pc)
    assert "assert(i == n)" in selected and "loop_head" not in selected
    caller = program.functions["call_case"].pretty(show_equations=False)
    assert "Calls update" in caller and "Resumes at: PC" in caller


def test_scalar_blocks_update_only_the_frame(program):
    fn = program.functions["count_up"]
    (head,) = fn.loop_heads
    (site,) = fn.properties.values()
    for pc in (head, fn.block_at(site.location_number).pc):
        declarations = kd.utils.decls(fn.blocks[pc].step.defn.thm)
        fields = {
            decl.params()[0]
            for decl in declarations
            if decl.kind() == Z3_OP_DT_UPDATE_FIELD
        }
        # Only the frame changes: never the world or the call stack.
        assert fields <= {program.State.frame, fn.pc, fn.return_value}
        assert program.World.mk not in declarations


def test_failure_survives_assumption(program):
    trace = concrete_trace(program, "fails_before_assume")
    labels = [event for event, _ in trace[1:] if event != 0]
    assert [program.properties[label].comment for label in labels] == ["first"]
    assert not smt.is_true(
        smt.simplify(program.returned("fails_before_assume", trace[-1][1]))
    )
    start = program.entry("fails_before_assume")

    def ensures(return_value, world):
        assert return_value is None
        return True

    contract = program.meets_spec("fails_before_assume", ensures=ensures)
    kd.prove(smt.Implies(smt.Not(program.no_fail(start)), smt.Not(contract)))


def test_object_capacity_is_a_distinct_event():
    program = load(("call_case",), object_bits=2)
    init = concrete_trace(program, "__CPROVER_initialize")[-1][1]
    first = concrete_trace(program, "call_case", 0, world=program.State.world(init))
    assert_result(program, "call_case", first[-1][1], 15)
    second = concrete_trace(
        program, "call_case", 0, world=program.State.world(first[-1][1])
    )
    assert [event for event, _ in second[1:] if event != 0] == [-1]
    assert not smt.is_true(smt.simplify(program.returned("call_case", second[-1][1])))


@pytest.mark.parametrize("compiler", ["gcc", "clang"])
@pytest.mark.parametrize("optimization", ["-O0", "-O2"])
def test_native_trace(program, tmp_path, compiler, optimization):
    cc = shutil.which(compiler)
    if cc is None:
        raise pytest.skip.Exception(f"{compiler} is unavailable")
    driver = tmp_path / "driver.c"
    driver.write_text(
        "#include <stdio.h>\n#include <stdlib.h>\n#include <limits.h>\n"
        f'#include "{SOURCE.resolve()}"\n'
        '_Static_assert(CHAR_BIT == 8 && sizeof(void *) == 8 && sizeof(unsigned) == 4, "ABI");\n'
        "int main(int argc, char **argv) {\n"
        "  unsigned arg = (unsigned)strtoul(argv[2], 0, 10);\n"
        "  unsigned ret = argv[1][0] == 'c' ? call_case(arg) : observe_loop(arg);\n"
        '  printf("%u %u %u %u %u %u %u %u\\n", ret, size, caller_after[0],\n'
        "         caller_after[1], observed[0], observed[1], observed[2], observed[3]);\n"
        "}\n"
    )
    native = tmp_path / "native"
    subprocess.run(
        [
            cc,
            "-std=c11",
            "-DNATIVE_DRIVER",
            optimization,
            str(driver),
            "-o",
            str(native),
        ],
        check=True,
    )
    assert program.pointer_bits == 64
    init = concrete_trace(program, "__CPROVER_initialize")[-1][1]
    assert smt.is_true(smt.simplify(program.returned("__CPROVER_initialize", init)))
    initial_world = program.State.world(init)
    for function, args in [("call_case", (0, 1)), ("observe_loop", (0, 1, 4, 7))]:
        for arg in args:
            expected = tuple(
                map(
                    int,
                    subprocess.check_output(
                        [native, function, str(arg)], text=True
                    ).split(),
                )
            )
            trace = concrete_trace(program, function, arg, world=initial_world)
            assert all(event == 0 for event, _ in trace[1:])
            final = trace[-1][1]
            assert_result(program, function, final, expected[0])
            world = program.State.world(final)
            size = program.globals["size"](world)
            writes = [
                *(program.globals["caller_after"](world)[i] for i in range(2)),
                *(program.globals["observed"](world)[i] for i in range(4)),
            ]
            assert (
                tuple(smt.simplify(x).as_long() for x in (size, *writes))
                == expected[1:]
            )


def test_cbmc_assertion_outcomes():
    # CBMC checks the same instrumented model that is reflected.
    model = goto_model(SOURCE, function="fails_before_assume")
    program = reflect(model, entries=("fails_before_assume",))
    results = cbmc_verdicts(model, "fails_before_assume")
    trace = concrete_trace(program, "fails_before_assume")
    failed = {program.properties[label].comment for label, _ in trace[1:] if label}
    assert failed == {r["description"] for r in results if r["status"] == "FAILURE"}
    assert {r["description"]: r["status"] for r in results}["unreachable"] == "SUCCESS"


def test_unsupported_call_has_location(tmp_path):
    source = tmp_path / "external.c"
    source.write_text("int missing(int); int entry(int x) { return missing(x); }\n")
    model = cp.initialize_goto_model([str(source)], {"function": "entry"})
    with pytest.raises(UnsupportedGoto, match=r"entry, GOTO .*external\.c:1.*missing"):
        reflect(model, entries=("entry",))


def test_handwritten_loop_invariant():
    from kdrag.contrib.cbmc.proof import PCInvariant, prove_invariant

    program = load(("count_up",))
    fn = program.functions["count_up"]
    (head,) = fn.loop_heads
    loop = fn.blocks[head]
    assert loop.name.startswith("count_up.loop_head_")
    assert str(loop.step.name()).endswith(loop.name)
    exit_, body = loop.successors
    (back,) = fn.blocks[body].successors
    (assertion,) = fn.properties.values()
    assert fn.block_at(assertion.location_number).pc == exit_
    n_slot, i_slot = (fn.locals[name] for name in ("count_up::n", "count_up::1::i"))

    def at_pc(state):
        frame = program.State.frame(state)
        n, i = n_slot(frame), i_slot(frame)
        # Every other PC (setup, return) has no invariant.
        return dict.fromkeys([*fn.blocks, RETURNED_PC], smt.BoolVal(True)) | {
            head: smt.ULE(i, n),
            back: smt.ULE(i, n),
            body: smt.ULT(i, n),
            exit_: i == n,
        }

    n = smt.BitVec("n", 32)
    safety = kd.Lemma(smt.ForAll([n], program.no_fail(program.entry(fn.name, n))))
    start = program.entry(fn.name, safety.fix())
    invariant: PCInvariant = prove_invariant(
        program,
        start,
        smt.BoolVal(True),
        invariants={fn.name: at_pc},
        call_stacks={fn.name: lambda calls: smt.Length(calls) == 0},
    )
    safety.unfold(program.no_fail)
    safety.intro()
    failure, _ = safety.obtain(0)
    before, event, after = cast(list[smt.ExprRef], failure)
    safety.auto(by=[invariant.reachable(before), invariant.step(before, event, after)])
    theorem = safety.qed()
    assert smt.is_quantifier(theorem.thm)


def test_linked_heap_trace():
    source = SOURCE.with_name("cbmc_heap.c")
    cp.config_set(["--no-malloc-may-fail"])
    try:
        model = cp.initialize_goto_model([str(source)], {"function": "heap_case"})
        cp.link_to_library(model)
        cp.goto_check_c(dict.fromkeys(STANDARD_CHECKS, True), model)
        program = reflect(model, entries=("heap_case",))
    finally:
        cp.config_set([])
    initial_world = program.State.world(
        concrete_trace(program, "__CPROVER_initialize")[-1][1]
    )
    trace = concrete_trace(program, "heap_case", 11, world=initial_world)
    assert all(event == 0 for event, _ in trace[1:])
    last = trace[-1][1]
    worlds = [smt.simplify(program.State.world(state)) for _, state in trace]
    assert any(
        smt.is_true(smt.simplify(program.World.live(world)[2])) for world in worlds
    )
    assert_result(program, "heap_case", last, 11)
    assert smt.is_false(smt.simplify(program.World.live(worlds[-1])[2]))


@pytest.mark.parametrize(
    ("name", "argument", "expected"),
    [
        ("aggregate_case", 10, 23),
        ("recursive_case", 4, 10),
        ("parameter_case", 3, 14),
    ],
)
def test_stack_and_aggregate_cases(name, argument, expected):
    program = load((name,))
    init = concrete_trace(program, "__CPROVER_initialize")[-1][1]
    trace = concrete_trace(program, name, argument, world=program.State.world(init))
    assert all(event == 0 for event, _ in trace[1:])
    assert_result(program, name, trace[-1][1], expected)


def enforce(name, *, with_model=False):
    """Instrument ``name`` with its C contract, as goto-instrument does."""
    model = goto_model(CONTRACTS, function=name, enforce=[name])
    program = reflect(model, entries=(name,))
    return (model, program) if with_model else program


@pytest.mark.parametrize(
    ("name", "pointers", "failures"),
    [
        ("bump", 1, []),
        ("bump_wrong_ensures", 1, ["Check ensures clause"]),
        ("bump_wrong_assigns", 2, ["Check that *q is assignable"]),
    ],
)
def test_enforced_c_contract(name, pointers, failures):
    model, program = enforce(name, with_model=True)
    World = program.World
    # Objects 2 and 3 are live four-byte objects; the int at object 2 is 41.
    world = program.zero_world
    assert isinstance(world, smt.DatatypeRef)
    world = datatype_replace(
        world,
        live=smt.Store(smt.Store(World.live(world), 2, True), 3, True),
        object_size=smt.Store(smt.Store(World.object_size(world), 2, 4), 3, 4),
        heap=smt.Store(World.heap(world), 2 << 56, 41),
        next_object=smt.BitVecVal(4, 8),
    )
    trace = concrete_trace(program, name, *[2 << 56, 3 << 56][:pointers], world=world)
    assert [
        program.properties[event].comment for event, _ in trace[1:] if event
    ] == failures
    final = trace[-1][1]
    assert smt.is_true(smt.simplify(program.returned(name, final)))
    assert smt.simplify(World.heap(program.State.world(final))[2 << 56]).as_long() == 42
    # CBMC, checking every input, finds exactly these contract violations.
    results = cbmc_verdicts(model, name)
    found = {r["description"] for r in results if r["status"] == "FAILURE"}
    assert found == set(failures)


@pytest.mark.parametrize(
    ("code", "arg", "expect_fail"),
    [
        (
            "#include <stdint.h>\n"
            "char f(uint64_t off) { char a[4] = {11, 22, 33, 44}; char *p = a + off; return *p; }\n",
            1 << 56,
            True,
        ),
        (
            "#include <stdint.h>\n"
            "int f(uint64_t off) { int a[4] = {10, 20, 30, 40}; int *p = a + off; return *p; }\n",
            1 << 54,
            True,
        ),
        (
            "#include <stdint.h>\n"
            "char f(int64_t off) { char a[4] = {11, 22, 33, 44}; char *p = a - off; return *p; }\n",
            1 << 63,
            True,
        ),
        (
            "#include <stdint.h>\n"
            "int f(int64_t off) { int a[4] = {10, 20, 30, 40}; int *p = &a[4] - off; return *p; }\n",
            1,
            False,
        ),
    ],
)
def test_pointer_offset_overflow_does_not_wrap(tmp_path, code, arg, expect_fail):
    source = tmp_path / "ptr_wrap.c"
    source.write_text(code)
    model = goto_model(source, function="f")
    program = reflect(model, entries=("f",))
    init = concrete_trace(program, "__CPROVER_initialize")[-1][1]
    trace = concrete_trace(program, "f", arg, world=program.State.world(init))
    failed_events = [event for event, _ in trace[1:] if event > 0]
    if expect_fail:
        assert failed_events
        assert any(
            "outside object bounds" in program.properties[e].comment
            for e in failed_events
        )
    else:
        assert not failed_events
        assert_result(program, "f", trace[-1][1], 40)


def test_escaping_parameter_pointer_fails_dead_object(tmp_path):
    source = tmp_path / "escape_param.c"
    source.write_text(
        "int *escape_param(int x) { return &x; }\n"
        "int caller(void) { int *p = escape_param(42); return *p; }\n"
    )
    model = goto_model(source, function="caller")
    program = reflect(model, entries=("caller",))
    init = concrete_trace(program, "__CPROVER_initialize")[-1][1]
    # Walk until the dereference block in caller and check a failing run exists.
    fn = program.functions["caller"]
    dead_checks = [
        e for e, prop in program.properties.items() if "dead object" in prop.comment
    ]
    assert dead_checks
    # Force the nondeterministic record_dead choice by asking Z3 for a failing trace.
    state = smt.simplify(program.entry("caller", world=program.State.world(init)))
    out, event = smt.Const("next", program.State), smt.Int("event")
    frames = {f.constructor: f for f in program.functions.values()}
    saw_dead_failure = False
    for _ in range(30):
        active = smt.simplify(program.State.frame(state))
        cur_fn = frames[active.decl()]
        pc = smt.simplify(cur_fn.pc(active)).as_long()
        if pc not in cur_fn.blocks:
            break
        formula = cur_fn.blocks[pc].step(state, event, out)
        while kd.utils.defined_decls(formula):
            formula = kd.rewrite.unfold(formula)
        goal = smt.Goal()
        goal.add(smt.simplify(formula))
        skolemized = smt.Tactic("snf")(goal)[0].as_expr()
        # Prefer a failing transition or recording the dead parameter when available.
        solver = smt.Solver()
        solver.set(timeout=5000)
        solver.add(skolemized)
        if cur_fn is fn and any(e in cur_fn.properties for e in dead_checks):
            solver.push()
            solver.add(smt.Or(*(event == e for e in dead_checks)))
            if solver.check() == smt.sat:
                saw_dead_failure = True
                break
            solver.pop()
        if (
            cur_fn.name == "escape_param"
            and cur_fn.blocks[pc].instructions
            and cur_fn.blocks[pc].instructions[-1].type == "END_FUNCTION"
        ):
            dead_glob = program.globals["__CPROVER_dead_object"]
            solver.push()
            solver.add(dead_glob(program.State.world(out)) != 0)
            assert solver.check() == smt.sat
            m = solver.model()
            state = smt.simplify(m.eval(out, model_completion=True))
            continue
        assert solver.check() == smt.sat
        m = solver.model()
        state = smt.simplify(m.eval(out, model_completion=True))
    assert saw_dead_failure


def test_forall_contract_and_shadowing(tmp_path):
    source = tmp_path / "forall_contract.c"
    source.write_text(
        "int first_zero(int *a, int n)\n"
        "__CPROVER_requires(n >= 0 && n < 4)\n"
        "__CPROVER_requires(__CPROVER_r_ok(a, (unsigned long)n * sizeof(int)))\n"
        "__CPROVER_requires(__CPROVER_forall { int i; (0 <= i && i < n) ==> a[i] == 0 })\n"
        "{\n"
        "    int i = 7;\n"
        "    return n > 0 ? a[0] + i - 7 : 0;\n"
        "}\n"
    )
    model = goto_model(source, function="first_zero", enforce=["first_zero"])
    program = reflect(model, entries=("first_zero",))
    World = program.World
    world = program.zero_world
    assert isinstance(world, smt.DatatypeRef)
    world = datatype_replace(
        world,
        live=smt.Store(World.live(world), 2, True),
        object_size=smt.Store(World.object_size(world), 2, 16),
        next_object=smt.BitVecVal(3, 8),
    )
    trace = concrete_trace(program, "first_zero", 2 << 56, 2, world=world)
    assert all(event == 0 for event, _ in trace[1:])
    assert_result(program, "first_zero", trace[-1][1], 0)


def test_lowering_cast_and_array_index_unit(tmp_path):
    from kdrag.contrib.cbmc._reflect import _Reflector

    source = tmp_path / "simple.c"
    source.write_text(
        "int f(int *p, int x) { int a[4] = {0}; return *p + a[x & 3]; }\n"
    )
    model = goto_model(source, function="f")
    cp.rewrite_rw_ok(model)
    model.goto_functions.compute_location_numbers()
    ref = _Reflector(model, ("f",), "cast_test", 8)
    ref.setup_sorts()
    low = ref.lowering

    int_ty = cp.typet(cp.ID_integer)
    s32 = cp.signedbv_typet(32)
    u128 = cp.unsignedbv_typet(128)
    ptr_ty = ref.functions["f"].variables["f::p"]
    arr_ty = ref.functions["f"].variables["f::1::a"]
    bool_ty = cp.typet(cp.ID_bool)

    # Int -> BV, Int -> Int, Bool -> Int, BV -> Int
    k = smt.Int("k")
    assert low.cast(k, int_ty, s32).sort() == smt.BitVecSort(32)
    assert low.cast(k, int_ty, int_ty).eq(k)
    assert smt.simplify(low.cast(smt.BoolVal(True), bool_ty, int_ty)).as_long() == 1
    assert smt.simplify(low.cast(smt.BitVecVal(-1, 32), s32, int_ty)).as_long() == -1

    # Signed int -> pointer zero-extends (matching CBMC bv_pointers)
    cast_ptr = smt.simplify(low.cast(smt.BitVecVal(-1, 32), s32, ptr_ty))
    assert smt.simplify(low.pointer_object(cast_ptr)).as_long() == 0

    # Array bounds checked before truncation; signed narrow indices sign-extended
    assert smt.is_false(
        smt.simplify(low.array_bound(arr_ty, smt.BitVecVal(1 << 64, 128), u128))
    )
    idx = smt.simplify(low.index(arr_ty, smt.BitVecVal(-1, 32), s32))
    assert idx.as_signed_long() == -1


def test_prove_invariant_allows_omitted_unreachable_pc(tmp_path):
    from kdrag.contrib.cbmc.proof import PCInvariant, finish_meets_spec, prove_invariant

    source = tmp_path / "dead_branch.c"
    source.write_text("int f(int x) { if (0) { return 99; } return x; }\n")
    model = goto_model(source, function="f")
    program = reflect(model, entries=("f",))
    fn = program.functions["f"]
    # Find the unreachable block assigning/returning 99 and omit it.
    unreachable = {
        pc
        for pc, blk in fn.blocks.items()
        if any("99" in insn.text for insn in blk.instructions)
    }
    assert unreachable
    # Also omit any block reachable only from the unreachable branch.
    reachable = {fn.entry_pc}
    queue = [fn.entry_pc]
    while queue:
        cur = queue.pop()
        blk = fn.blocks[cur]
        for nxt in blk.successors:
            if nxt not in reachable and nxt not in unreachable:
                # Skip taken edge of `IF false THEN GOTO ...` or `IF ¬true THEN GOTO ...`
                if blk.instructions and blk.instructions[-1].type == "GOTO":
                    if nxt in unreachable:
                        continue
                reachable.add(nxt)
                queue.append(nxt)
    # Remove any goto block that directly follows the dead return 99 block.
    dead_all = set(unreachable)
    for pc in list(unreachable):
        for nxt in fn.blocks[pc].successors:
            if nxt != max(fn.blocks):
                dead_all.add(nxt)
    keep_pcs = [pc for pc in fn.blocks if pc not in dead_all]

    x_slot = fn.locals["f::x"]
    x = smt.BitVec("x", 32)
    goal = kd.Lemma(
        smt.ForAll([x], program.meets_spec("f", x, ensures=lambda r, w: r == x))
    )
    x = goal.fix()
    req = goal.intro()

    def at_pc(state):
        frame = program.State.frame(state)
        is_x = x_slot(frame) == x
        assert fn.return_value is not None
        done = smt.And(is_x, fn.return_value(frame) == x)
        end_pc = max(fn.blocks)
        ret_goto = [pc for pc in keep_pcs if end_pc in fn.blocks[pc].successors]
        return {
            **{pc: is_x for pc in keep_pcs},
            **{pc: done for pc in ret_goto},
            end_pc: done,
            RETURNED_PC: done,
        }

    inv: PCInvariant = prove_invariant(
        program,
        program.entry("f", x),
        req,
        invariants={"f": at_pc},
        call_stacks={"f": lambda stack: smt.Length(stack) == 0},
    )
    finish_meets_spec(program, goal, inv, "f")
    goal.qed()


def test_cbmc_properties_raises_on_error(tmp_path):
    from kdrag.contrib.cbmc import cbmc_properties

    source = tmp_path / "ok.c"
    source.write_text("int foo(void) { return 1; }\n")
    model = goto_model(source, function="foo")
    with pytest.raises(RuntimeError, match="cbmc failed"):
        cbmc_properties(model, "nonexistent_function")


def test_signed_left_shift_with_default_checks(tmp_path):
    source = tmp_path / "shift.c"
    source.write_text("int shl(int x, int s) { return x << s; }\n")
    model = goto_model(source, function="shl")
    program = reflect(model, entries=("shl",))
    ok_trace = concrete_trace(program, "shl", 1, 3)
    assert all(event == 0 for event, _ in ok_trace[1:])
    assert_result(program, "shl", ok_trace[-1][1], 8)
    bad_trace = concrete_trace(program, "shl", 1, 31)
    assert any(event > 0 for event, _ in bad_trace[1:])


def test_no_stop_and_preblock_stopped_frame(tmp_path):
    source = tmp_path / "alloc_loop.c"
    source.write_text(
        "int f(void) {\n"
        "    int y = 5;\n"
        "    int x = 1;\n"
        "    int *p = &x;\n"
        "    y = 9;\n"
        "    return *p + y;\n"
        "}\n"
    )
    model = goto_model(source, function="f")
    program = reflect(model, entries=("f",), object_bits=2)
    # Start with next_object == 0 (exhausted) so allocation immediately stops.
    assert isinstance(program.zero_world, smt.DatatypeRef)
    exhausted = datatype_replace(program.zero_world, next_object=smt.BitVecVal(0, 2))
    trace = concrete_trace(program, "f", world=exhausted)
    assert [event for event, _ in trace[1:] if event != 0] == [-1]
    fn = program.functions["f"]
    y_slot = fn.locals["f::1::y"]
    # Stopped state must not leak post-allocation write `y = 9`.
    assert smt.simplify(y_slot(program.State.frame(trace[-1][1]))).as_long() != 9
    # Program exposes no_stop definition.
    assert program.no_stop.arity() == 1


def test_labels_c_loop_invariants_and_prove_wp(tmp_path):
    from kdrag.contrib.cbmc.proof import prove_wp

    # 1. Loop-free C function with signed-overflow check: zero invariants needed
    abs_c = tmp_path / "abs_i32.c"
    abs_c.write_text("int abs_i32(int x) { if (x < 0) return -x; return x; }\n")
    p_abs = reflect(goto_model(abs_c, function="abs_i32"), entries=("abs_i32",))
    x = smt.BitVec("x", 32)

    def abs_post(r, _world):
        assert isinstance(r, smt.BitVecRef)
        return smt.And(r >= 0, smt.Or(r == x, r == -x))

    pf_abs = prove_wp(
        p_abs,
        "abs_i32",
        [x],
        requires=x > smt.BitVecVal(-(2**31), 32),
        ensures=abs_post,
    )
    assert isinstance(pf_abs, kd.Proof)

    # 2. C labels + __CPROVER_loop_invariant reflected automatically
    cnt_c = tmp_path / "count_up.c"
    cnt_c.write_text(
        "unsigned int count_up(unsigned int n) {\n"
        "    unsigned int i = 0;\n"
        "loop_start:\n"
        "    while (i < n)\n"
        "    __CPROVER_loop_invariant(i <= n)\n"
        "    {\n"
        "        i = i + 1;\n"
        "    }\n"
        "done_lbl:\n"
        "    return i;\n"
        "}\n"
    )
    p_cnt = reflect(goto_model(cnt_c, function="count_up"), entries=("count_up",))
    fn = p_cnt.functions["count_up"]
    assert "loop_start" in fn.labels and "done_lbl" in fn.labels
    assert fn.labels["loop_start"] in fn.loop_heads
    assert fn.labels["loop_start"] in fn.loop_invariants

    n = smt.BitVec("n", 32)
    # 2a. Zero Python invariants: uses __CPROVER_loop_invariant(i <= n) from C!
    pf_c_inv = prove_wp(
        p_cnt,
        "count_up",
        [n],
        requires=smt.ULT(n, 100),
        ensures=lambda r, w: r == n,
    )
    assert isinstance(pf_c_inv, kd.Proof)

    # 2b. Explicit loop invariant keyed by C label name instead of PC integer
    pf_lbl = prove_wp(
        p_cnt,
        "count_up",
        [n],
        requires=smt.ULT(n, 100),
        ensures=lambda r, w: r == n,
        loop_invariants={
            "loop_start": lambda s: smt.ULE(
                fn.locals["count_up::1::i"](p_cnt.State.frame(s)), n
            )
        },
    )
    assert isinstance(pf_lbl, kd.Proof)

    with pytest.raises(ValueError, match="is not a loop head"):
        prove_wp(
            p_cnt,
            "count_up",
            [n],
            loop_invariants={"done_lbl": lambda s: smt.BoolVal(True)},
        )

    with pytest.raises(ValueError, match="multiple invariants"):
        prove_wp(
            p_cnt,
            "count_up",
            [n],
            loop_invariants={
                "loop_start": lambda s: smt.BoolVal(True),
                fn.labels["loop_start"]: lambda s: smt.BoolVal(True),
            },
        )


def test_prove_wp_void_and_mid_block_label(tmp_path):
    from kdrag.contrib.cbmc.proof import prove_wp

    source = tmp_path / "label.c"
    source.write_text(
        "unsigned result;\n"
        "void f(void) {\n"
        "    unsigned x = 1;\n"
        "    unsigned *p = &x;\n"
        "again: result = *p + 2;\n"
        "}\n"
    )
    model = goto_model(source, function="f")
    program = reflect(model, entries=("f",))
    fn = program.functions["f"]
    assert fn.blocks[fn.labels["again"]].instructions[0].line == 5
    assert isinstance(
        prove_wp(
            program,
            "f",
            [],
            ensures=lambda r, w: r is None and program.globals["result"](w) == 3,
        ),
        kd.Proof,
    )
