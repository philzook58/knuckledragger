import shutil
from pathlib import Path

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import yosys


def test_relational_smt_bindings():
    text = """
(declare-datatype |toggle_s| ((mk (|toggle_is| Bool) (q Bool))))
(define-fun |toggle_h| ((s |toggle_s|)) Bool true)
(define-fun |toggle_i| ((s |toggle_s|)) Bool (not (q s)))
(define-fun |toggle_t| ((s |toggle_s|) (n |toggle_s|)) Bool (= (q n) (not (q s))))
(define-fun |toggle_a| ((s |toggle_s|)) Bool true)
(define-fun |toggle_u| ((s |toggle_s|)) Bool true)
(define-fun |toggle_n q| ((s |toggle_s|)) Bool (q s))
"""
    design = yosys.VerilogModuleRel.from_smt2("toggle", ["q"], text)
    before, after = smt.Consts("before after", design.state_sort)
    q = design.wires["q"]
    kd.prove(
        smt.ForAll(
            [before, after],
            design.initial(before),
            design.step(before, after),
            smt.And(smt.Not(q(before)), q(after), smt.Not(design.init(after))),
        ),
        unfold=1,
    )
    solver = smt.Solver()
    solver.add(
        kd.rewrite.unfold(smt.And(design.initial(before), design.step(before, after)))
    )
    assert solver.check() == smt.sat


@pytest.mark.slow
def test_relational_hierarchy_and_reset(tmp_path: Path):
    if shutil.which("yosys") is None and shutil.which("yowasp-yosys") is None:
        pytest.skip("requires yosys or yowasp-yosys")
    child_dir = tmp_path / "submodules"
    child_dir.mkdir()
    child = child_dir / "reset flop.sv"
    child.write_text(
        """
module reset_flop(input clk, notreset, d, output reg q);
    initial q = 1;
    always @(posedge clk or negedge notreset)
        if (!notreset) q <= 0;
        else q <= d;
endmodule
""",
        encoding="utf-8",
    )
    source = tmp_path / "top level.sv"
    source.write_text(
        """
module top(input clk, notreset, d, output q);
    reset_flop u(clk, notreset, d, q);
endmodule
""",
        encoding="utf-8",
    )
    design = yosys.VerilogModuleRel.from_file(
        "top", ["notreset", "d", "q"], source, child
    )
    before, after = smt.Consts("before after", design.state_sort)
    notreset, d, q = (design.wires[name] for name in ("notreset", "d", "q"))
    kd.prove(
        smt.ForAll(before, design.initial(before), notreset(before), q(before)),
        unfold=1,
    )
    kd.prove(
        smt.ForAll(
            [before, after],
            design.step(before, after),
            smt.Not(notreset(before)),
            smt.Not(q(after)),
        ),
        unfold=1,
    )
    running = smt.And(design.step(before, after), notreset(before), notreset(after))
    kd.prove(smt.ForAll([before, after], running, q(after) == d(before)), unfold=1)
    solver = smt.Solver()
    solver.add(kd.rewrite.unfold(running))
    assert solver.check() == smt.sat

    exported = tmp_path / "design.smt2"
    exported.write_text(
        yosys.read_yosys_relational(source, child, top="top"), encoding="utf-8"
    )
    top, modules = yosys.smt_metadata(exported)
    assert top == "top" and modules["top"].cells["u"] == "reset_flop"


@pytest.mark.slow
def test_relational_imports_have_independent_state_sorts(tmp_path: Path):
    if shutil.which("yosys") is None and shutil.which("yowasp-yosys") is None:
        pytest.skip("requires yosys or yowasp-yosys")
    source = tmp_path / "counter.v"
    source.write_text(
        "module counter(input clk, output reg q);\n"
        "    initial q = 0;\n"
        "    always @(posedge clk) q <= ~q;\n"
        "endmodule\n",
        encoding="utf-8",
    )
    first = yosys.VerilogModuleRel.from_file("counter", ["q"], source)
    repeated = yosys.VerilogModuleRel.from_file("counter", ["q"], source)
    first_constructor = first.state_sort.constructor(0)

    source.write_text(
        "module counter(input clk, output reg [1:0] q);\n"
        "    initial q = 0;\n"
        "    always @(posedge clk) q <= q + 2'd1;\n"
        "endmodule\n",
        encoding="utf-8",
    )
    wider = yosys.VerilogModuleRel.from_file("counter", ["q"], source)

    assert not first.state_sort.eq(repeated.state_sort)
    assert not first.state_sort.eq(wider.state_sort)
    assert first.state_sort.constructor(0).eq(first_constructor)
    assert first.wires["q"].name().endswith(".wire.q")

    solver = smt.Solver()
    for design, expected in ((first, True), (repeated, True), (wider, 1)):
        before, after = (
            smt.FreshConst(design.state_sort),
            smt.FreshConst(design.state_sort),
        )
        solver.add(
            kd.rewrite.unfold(
                smt.And(design.initial(before), design.step(before, after))
            )
        )
        solver.add(kd.rewrite.unfold(design.wires["q"](after)) == expected)
    assert solver.check() == smt.sat
    assert smt.parse_smt2_string(solver.to_smt2())
