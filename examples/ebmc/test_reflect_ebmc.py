from pathlib import Path

import cbmcpy as cp

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import ebmc


def test_reflect_ebmc_frames(tmp_path: Path):
    source = tmp_path / "lookup.sv"
    source.write_text(
        """\
module lookup(input clk, input [3:0] values, input [2:0] idx, output reg q);
    wire selected = values[idx];
    initial q = 0;
    always @(posedge clk) q <= selected;
endmodule
""",
        encoding="utf-8",
    )
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="lookup"))
    before, after = smt.Consts("before after", model.Frame)
    q = model.signals["lookup.q"]
    idx = model.signals["lookup.idx"]
    values = model.signals["lookup.values"]
    kd.prove(
        smt.ForAll(before, model.init(before), smt.Not(q(before))),
        unfold=[model.init],
    )
    kd.prove(
        smt.ForAll(
            [before, after],
            model.step(before, after),
            idx(before) == 2,
            q(after) == (smt.Extract(2, 2, values(before)) == 1),
        ),
        unfold=[model.step],
    )

    # An out-of-range selection can supply either Boolean value.
    solver = smt.Solver()
    solver.add(kd.rewrite.unfold(model.step(before, after)), idx(before) == 7)
    assert solver.check(q(after)) == smt.sat
    assert solver.check(smt.Not(q(after))) == smt.sat
