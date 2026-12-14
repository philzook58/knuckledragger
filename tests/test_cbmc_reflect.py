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
