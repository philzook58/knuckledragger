"""Proof and concrete regressions against the actual reflected equations."""

import json
from pathlib import Path
import shutil
import subprocess
from typing import cast

import pytest
from z3 import Z3_OP_DT_UPDATE_FIELD

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import UnsupportedGoto, reflect

cp = pytest.importorskip("cbmcpy")
SOURCE = Path(__file__).parent / "fixtures/cbmc_reflect.c"


def load(entries, **kwargs):
    model = cp.initialize_goto_model([str(SOURCE)], {"function": entries[0]})
    cp.goto_check_c({"pointer-check": True, "bounds-check": True}, model)
    return reflect(model, entries=entries, **kwargs)


@pytest.fixture(scope="module")
def program():
    return load(("count_up", "observe_loop", "call_case", "fails_before_assume"))


def concrete_trace(program, function, *args, world=None):
    """Find a concrete sequence of steps using the generated block equations."""
    state = smt.simplify(program.entry(function, *args, world=world))
    out, event = smt.Const("next", program.State), smt.Int("event")
    frames = {f.constructor: f for f in program.functions.values()}
    blocks = program.blocks_by_pc
    trace = [(None, state)]
    for _ in range(300):
        active = smt.simplify(program.State.active(state))
        f = frames[active.decl()]
        pc = smt.simplify(f.pc(active)).as_long()
        if pc <= 0:
            return trace
        formula = kd.rewrite.unfold(blocks[pc].relation(state, event, out))
        solver = smt.Solver()
        solver.set(timeout=5000)
        goal = smt.Goal()
        goal.add(smt.simplify(formula))
        solver.add(smt.Tactic("snf")(goal)[0].as_expr())
        status = solver.check()
        if status == smt.unsat:
            return trace
        assert status == smt.sat, (f.name, pc, solver.reason_unknown())
        m = solver.model()
        state = smt.simplify(m.eval(out, model_completion=True))
        trace.append((m.eval(event).as_long(), state))
    raise AssertionError("concrete trace exceeded the test budget")


def assert_result(program, name, state, expected):
    assert smt.is_true(smt.simplify(program.returned(name, state)))
    return_slot = program.functions[name].result
    assert smt.simplify(return_slot(program.State.active(state))).as_long() == expected


def test_concrete_loop(program):
    for n in (0, 1, 4):
        trace = concrete_trace(program, "count_up", n)
        assert all(event == 0 for event, _ in trace[1:])
        assert_result(program, "count_up", trace[-1][1], n)


def test_pretty_function_includes_every_block(program):
    f = program.functions["count_up"]
    display = f.pretty()
    assert display.startswith(f"count_up (entry PC {f.entry_pc})")
    for block in f.blocks.values():
        assert f"PC {block.pc}  {block.name}" in display
        assert f"{block.name.rsplit('.', 1)[-1]}(before," in display
    assert "CFG successors:" in display
    assert "  assert(i == n);" in display
    assert display.count("  unsigned i = 0;") == 1
    assert "ASSERT count_up::1::i" not in display
    assert "ASSERT count_up::1::i" in f.pretty(show_goto=True)
    overview = f.pretty(show_equations=False)
    assert "Check (failure event" in overview and "assertion i == n" in overview
    assert "(before," not in overview
    (site,) = f.assertions.values()
    selected = f.pretty(pc=f.blocks[site.location].pc)
    assert "assert_l" in selected and "loop_head" not in selected
    caller = program.functions["call_case"].pretty(show_equations=False)
    assert "Calls update" in caller and "Resumes at: PC" in caller


def test_scalar_blocks_update_only_the_pc(program):
    f = program.functions["count_up"]
    (head,) = f.loop_heads
    (site,) = f.assertions.values()
    for location in (head, site.location):
        declarations = kd.utils.decls(f.blocks[location].relation.defn.thm)
        fields = {
            decl.params()[0]
            for decl in declarations
            if decl.kind() == Z3_OP_DT_UPDATE_FIELD
        }
        assert fields == {program.State.active, f.pc}
        assert program.World.mk not in declarations


def test_failure_survives_assumption(program):
    trace = concrete_trace(program, "fails_before_assume")
    labels = [event for event, _ in trace[1:] if event != 0]
    assert [program.assertions[label].comment for label in labels] == ["first"]
    assert not smt.is_true(
        smt.simplify(program.returned("fails_before_assume", trace[-1][1]))
    )


def test_object_capacity_is_a_distinct_event():
    p = load(("call_case",), object_bits=2)
    init = concrete_trace(p, "__CPROVER_initialize")[-1][1]
    first = concrete_trace(p, "call_case", 0, world=p.State.world(init))
    assert_result(p, "call_case", first[-1][1], 15)
    second = concrete_trace(p, "call_case", 0, world=p.State.world(first[-1][1]))
    assert [event for event, _ in second[1:] if event != 0] == [-1]
    assert not smt.is_true(smt.simplify(p.returned("call_case", second[-1][1])))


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


def test_cbmc_assertion_outcomes(program):
    exe = shutil.which("cbmc")
    if exe is None or "6.11.0" not in subprocess.check_output(
        [exe, "--version"], text=True
    ):
        raise pytest.skip.Exception("requires CBMC 6.11.0")
    result = subprocess.run(
        [exe, str(SOURCE), "--function", "fails_before_assume", "--json-ui"],
        check=False,
        capture_output=True,
        text=True,
    )
    properties = {
        p["description"]: p["status"]
        for msg in json.loads(result.stdout)
        for p in msg.get("result", [])
    }
    trace = concrete_trace(program, "fails_before_assume")
    failed = {program.assertions[label].comment for label, _ in trace[1:] if label}
    assert result.returncode == 10
    assert failed == {
        desc for desc, status in properties.items() if status == "FAILURE"
    }
    assert properties["unreachable"] == "SUCCESS"


def test_unsupported_call_has_location(tmp_path):
    source = tmp_path / "external.c"
    source.write_text("int missing(int); int entry(int x) { return missing(x); }\n")
    model = cp.initialize_goto_model([str(source)], {"function": "entry"})
    with pytest.raises(UnsupportedGoto, match=r"entry, GOTO .*external\.c:1.*missing"):
        reflect(model, entries=("entry",))


def test_handwritten_loop_invariant():
    from kdrag.theories.int import induct_nat

    p = load(("count_up",))
    f = p.functions["count_up"]
    (head_location,) = f.loop_heads
    loop = f.blocks[head_location]
    assert loop.name.startswith("count_up.loop_head_")
    assert str(loop.relation.name()).endswith(loop.name)
    head = loop.pc
    exit_, body = loop.successor_pcs
    (back,) = p.blocks_by_pc[body].successor_pcs
    (assertion_site,) = f.assertions.values()
    assertion = f.blocks[assertion_site.location].pc
    n_slot, i_slot = (f.locals[name] for name in ("count_up::n", "count_up::1::i"))

    def invariant(state):
        frame = p.State.active(state)
        pc = f.pc(frame)
        n, i = n_slot(frame), i_slot(frame)
        return smt.And(
            f.recognizer(frame),
            smt.Length(p.State.callers(state)) == 0,
            smt.Implies(smt.Or(pc == head, pc == back), smt.ULE(i, n)),
            smt.Implies(pc == body, smt.ULT(i, n)),
            smt.Implies(smt.Or(pc == exit_, pc == assertion), i == n),
        )

    n = smt.BitVec("n", 32)
    safety = kd.Lemma(smt.ForAll([n], p.no_bad(p.entry(f.name, n))))
    start = p.entry(f.name, safety.fix())
    init = kd.prove(invariant(start))
    s, t = smt.Consts("s t", p.State)
    e = smt.Int("e")

    # Establish the invariant and exclude failure at each block definition.
    def preserves(relation):
        return smt.Implies(
            smt.And(invariant(s), relation(s, e, t)), smt.And(e == 0, invariant(t))
        )

    step_goal = kd.Lemma(smt.ForAll([s, e, t], preserves(p.step)))
    s, e, t = step_goal.fixes()
    local = [
        kd.prove(preserves(b.relation), unfold=[b.relation])
        for function in p.functions.values()
        for b in function.blocks.values()
    ]
    step_goal.auto(by=local, unfold=[p.step])
    step = step_goal.qed()

    # The induction is on the position in one arbitrary valid trace.
    trace = smt.Const("trace", smt.SeqSort(p.State))
    assert isinstance(trace, smt.SeqRef)
    last_goal = kd.Lemma(
        smt.ForAll(
            [trace],
            smt.Implies(
                smt.And(p.trace(trace), trace[0] == start),
                invariant(trace[smt.Length(trace) - 1]),
            ),
        )
    )
    trace = last_goal.fix()
    assert isinstance(trace, smt.SeqRef)
    length = smt.Length(trace)
    prefix = smt.And(p.trace(trace), trace[0] == start)

    def at(j):
        return smt.Implies(smt.And(prefix, j < length), invariant(trace[j]))

    base = kd.prove(at(smt.IntVal(0)), by=init)
    induction = induct_nat(length - 1, at)
    advance_goal = kd.Lemma(induction.thm.arg(0).arg(1))
    i = advance_goal.fix()
    adjacent = kd.prove(
        smt.Implies(
            smt.And(p.trace(trace), i >= 0, i + 1 < length),
            smt.Exists([e], p.step(trace[i], e, trace[i + 1])),
        ),
        unfold=[p.trace],
    )
    advance_goal.auto(by=[adjacent, step])
    advance = advance_goal.qed()
    nonempty = kd.prove(smt.Implies(p.trace(trace), length > 0), unfold=[p.trace])
    # Induction ranges over nonnegative indices. Prove the conclusion under
    # the valid-trace premise, which is what gives us a nonnegative last index.
    last_goal.auto(by=[induction, base, advance, nonempty])
    last = last_goal.qed()
    bridge = kd.Lemma(smt.ForAll([s], smt.Implies(p.reach(start, s), invariant(s))))
    bridge.fix()
    bridge.intro()
    bridge.unfold(p.reach, at=0)
    witness, _ = bridge.obtain(0)
    assert isinstance(witness, smt.SeqRef)
    bridge.auto(by=[last(witness)])
    reachable = bridge.qed()

    safety.unfold(p.no_bad)
    safety.intro()
    failure, _ = safety.obtain(0)
    assert isinstance(failure, list)
    before, event, after = cast(list[smt.ExprRef], failure)
    safety.auto(by=[reachable(before), step(before, event, after)])
    theorem = safety.qed()
    assert smt.is_quantifier(theorem.thm)


def test_linked_heap_trace():
    source = SOURCE.with_name("cbmc_heap.c")
    cp.config_set(["--no-malloc-may-fail"])
    try:
        model = cp.initialize_goto_model([str(source)], {"function": "heap_case"})
        cp.link_to_library(model)
        cp.goto_check_c({"pointer-check": True, "bounds-check": True}, model)
        p = reflect(model, entries=("heap_case",))
    finally:
        cp.config_set([])
    world = p.State.world(concrete_trace(p, "__CPROVER_initialize")[-1][1])
    trace = concrete_trace(p, "heap_case", 11, world=world)
    assert all(event == 0 for event, _ in trace[1:])
    last = trace[-1][1]
    worlds = [smt.simplify(p.State.world(state)) for _, state in trace]
    assert any(smt.is_true(smt.simplify(p.World.live(w)[2])) for w in worlds)
    assert_result(p, "heap_case", last, 11)
    assert smt.is_false(smt.simplify(p.World.live(worlds[-1])[2]))


@pytest.mark.parametrize(
    ("name", "argument", "expected"),
    [
        ("aggregate_case", 10, 23),
        ("recursive_case", 4, 10),
        ("parameter_case", 3, 14),
    ],
)
def test_stack_and_aggregate_cases(name, argument, expected):
    p = load((name,))
    init = concrete_trace(p, "__CPROVER_initialize")[-1][1]
    trace = concrete_trace(p, name, argument, world=p.State.world(init))
    assert all(event == 0 for event, _ in trace[1:])
    assert_result(p, name, trace[-1][1], expected)
