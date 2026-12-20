import shutil
from pathlib import Path

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import yosys


@pytest.mark.slow
def test_functional_counter_with_width_reduction(tmp_path: Path):
    if shutil.which("yosys") is None and shutil.which("yowasp-yosys") is None:
        pytest.skip("requires yosys or yowasp-yosys")
    child = tmp_path / "counter cell.sv"
    child.write_text(
        """
(* keep_hierarchy *)
module counter_cell(input clk, load, input [3:0] data, output reg [3:0] q);
    always @(posedge clk)
        q <= load ? data : q + 1;
endmodule
""",
        encoding="utf-8",
    )
    source = tmp_path / "counter top.sv"
    source.write_text(
        """
module counter_top(input clk, load, input [3:0] data, output [3:0] q);
    counter_cell u(clk, load, data, q);
endmodule
""",
        encoding="utf-8",
    )
    model = yosys.VerilogModule.from_file("counter_top", source, child)
    reimported = yosys.VerilogModule.from_file("counter_top", source, child)
    assert reimported.trans_fun.eq(model.trans_fun)
    inputs = smt.Const("inputs", model.input_sort)
    state = smt.Const("state", model.state_sort)
    first = model.trans_fun(inputs, state)
    second = model.trans_fun(inputs, first.second)
    assert first.first.sort() == model.output_sort
    kd.prove(
        smt.ForAll(
            [inputs, state],
            inputs.counter_top_Inputs_load == 0,
            second.first.counter_top_Outputs_q == first.first.counter_top_Outputs_q + 1,
        ),
        unfold=1,
    )


@pytest.mark.slow
def test_functional_module_named_result(tmp_path: Path):
    if shutil.which("yosys") is None and shutil.which("yowasp-yosys") is None:
        pytest.skip("requires yosys or yowasp-yosys")
    source = tmp_path / "result.v"
    source.write_text(
        "module result(input a, output b); assign b = a; endmodule\n",
        encoding="utf-8",
    )
    model = yosys.VerilogModule.from_file("result", source)
    inputs = smt.Const("inputs", model.input_sort)
    state = smt.Const("state", model.state_sort)
    kd.prove(
        smt.ForAll(
            [inputs, state],
            model.trans_fun(inputs, state).first.result_Outputs_b
            == inputs.result_Inputs_a,
        ),
        unfold=1,
    )


@pytest.mark.slow
def test_functional_rejects_live_undriven_wire(tmp_path: Path):
    if shutil.which("yosys") is None and shutil.which("yowasp-yosys") is None:
        pytest.skip("requires yosys or yowasp-yosys")
    source = tmp_path / "undriven.v"
    source.write_text(
        "module undriven(output y); wire floating; assign y = floating; endmodule\n",
        encoding="utf-8",
    )
    with pytest.raises(RuntimeError, match="no driver"):
        yosys.VerilogModule.from_file("undriven", source)


@pytest.mark.slow
def test_functional_rejects_multiple_clocks(tmp_path: Path):
    if shutil.which("yosys") is None and shutil.which("yowasp-yosys") is None:
        pytest.skip("requires yosys or yowasp-yosys")
    source = tmp_path / "multi.v"
    source.write_text(
        """\
(* keep_hierarchy *)
module first(input clk, d, output reg q);
    always @(posedge clk) q <= d;
endmodule
module multi(input a, b, d, output p, output reg q);
    first u(a, d, p);
    always @(posedge b) q <= d;
endmodule
""",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="one shared input clock with one edge"):
        yosys.VerilogModule.from_file("multi", source)
