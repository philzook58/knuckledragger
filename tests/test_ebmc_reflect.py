from pathlib import Path

import cbmcpy as cp
import pytest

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


def test_reflect_signed_dynamic_bit_select(tmp_path: Path):
    source = tmp_path / "signed_select.sv"
    source.write_text(
        """\
module lookup(input signed [1:0] idx, input [2:0] bits, output wire selected);
    assign selected = bits[idx];
endmodule
""",
        encoding="utf-8",
    )
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="lookup"))
    frame = smt.FreshConst(model.Frame)
    idx = model.signals["lookup.idx"](frame)
    bits = model.signals["lookup.bits"](frame)
    selected = model.signals["lookup.selected"](frame)
    solver = smt.Solver()
    solver.add(kd.rewrite.unfold(model.invar(frame)), bits == 0b010)

    # -2 is out of range, even though its two-bit encoding also encodes 2.
    assert solver.check(idx == -2, selected) == smt.sat
    assert solver.check(idx == -2, smt.Not(selected)) == smt.sat
    assert solver.check(idx == 1, selected) == smt.sat
    assert solver.check(idx == 1, smt.Not(selected)) == smt.unsat


def test_reflect_bool_xor_singleton_concat_and_slices(tmp_path: Path):
    source = tmp_path / "ops.sv"
    source.write_text(
        """\
module ops(
    input a,
    input b,
    input [3:0] x,
    output wire xored,
    output wire [0:0] one_bool,
    output wire [3:0] one_vec,
    output wire [2:0] hi,
    output wire bit2
);
    assign xored = a ^ b;
    assign one_bool = {a};
    assign one_vec = {x};
    assign hi = x[3:1];
    assign bit2 = x[2:2];
endmodule
""",
        encoding="utf-8",
    )
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="ops"))
    frame = smt.FreshConst(model.Frame)
    a = model.signals["ops.a"](frame)
    b = model.signals["ops.b"](frame)
    x = model.signals["ops.x"](frame)
    kd.prove(
        smt.ForAll(
            frame,
            model.invar(frame),
            smt.And(
                model.signals["ops.xored"](frame) == smt.Xor(a, b),
                model.signals["ops.one_bool"](frame)
                == smt.If(a, smt.BitVecVal(1, 1), smt.BitVecVal(0, 1)),
                model.signals["ops.one_vec"](frame) == x,
                model.signals["ops.hi"](frame) == smt.Extract(3, 1, x),
                model.signals["ops.bit2"](frame) == (smt.Extract(2, 2, x) == 1),
            ),
        ),
        unfold=[model.invar],
    )


def test_reflect_signed_and_unsigned_arithmetic(tmp_path: Path):
    source = tmp_path / "arith.sv"
    source.write_text(
        """\
module arith(
    input [3:0] a, input [3:0] b, input signed [3:0] x, input signed [3:0] y,
    output wire ult, output wire slt,
    output wire [3:0] udiv, output wire signed [3:0] sdiv,
    output wire signed [3:0] srem
);
    assign ult = a < b;
    assign slt = x < y;
    assign udiv = a / b;
    assign sdiv = x / y;
    assign srem = x % y;
endmodule
""",
        encoding="utf-8",
    )
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="arith"))
    frame = smt.FreshConst(model.Frame)
    a, b, x, y, ult, slt, udiv, sdiv, srem = (
        model.signals[f"arith.{name}"](frame)
        for name in "a b x y ult slt udiv sdiv srem".split()
    )
    solver = smt.Solver()
    solver.add(kd.rewrite.unfold(model.invar(frame)))
    # 1001 is 9 or -7, and 0010 is 2.
    values = [a == 9, b == 2, x == -7, y == 2]
    results = [smt.Not(ult), slt, udiv == 4, sdiv == -3, srem == -1]
    assert solver.check(*values) == smt.sat
    assert solver.check(*values, smt.Not(smt.And(*results))) == smt.unsat
    # Division by zero can give any value.
    assert solver.check(b == 0, udiv == 0) == smt.sat
    assert solver.check(b == 0, udiv == 15) == smt.sat


def test_reflect_independent_frames_and_invalid_constants(tmp_path: Path):
    source = tmp_path / "inv.sv"
    source.write_text(
        "module inv(input a, output wire b); assign b = ~a; endmodule\n",
        encoding="utf-8",
    )
    system = cp.get_transition_system([str(source)], top="inv")
    first = ebmc.reflect(system)
    second = ebmc.reflect(system)
    assert not first.Frame.eq(second.Frame)

    f1 = smt.FreshConst(first.Frame)
    f2 = smt.FreshConst(second.Frame)
    solver = smt.Solver()
    solver.add(
        f1 == first.Frame.constructor(0)(True, False),
        f2 == second.Frame.constructor(0)(False, True),
        kd.rewrite.unfold(first.invar(f1)),
        kd.rewrite.unfold(second.invar(f2)),
    )
    assert solver.check() == smt.sat
    reparsed = smt.Solver()
    reparsed.add(smt.parse_smt2_string(solver.to_smt2()))
    assert reparsed.check() == smt.sat

    lower = ebmc._Lowering(cp)
    with pytest.raises(NotImplementedError):
        lower.term(cp.constant_exprt("unknown", cp.bool_typet()))
