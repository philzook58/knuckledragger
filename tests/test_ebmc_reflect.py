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


def test_reflect_memory_and_word_operators(tmp_path: Path):
    source = tmp_path / "ram.v"
    source.write_text("""
module ram(input clk, we, input [1:0] a, input [7:0] d, input [8:0] n,
           output [7:0] left, right, product, less, output [15:0] twice,
           output any, selected);
  reg [7:0] mem [0:3]; reg [7:0] q; reg [3:0] seen;
  assign left = d << n, right = d >> n, product = d * 8'd3, less = d - 8'd1;
  assign twice = {2{d}}, any = |d, selected = d[a];
  always @(posedge clk) begin
    q <= mem[a];
    if (we) begin mem[a] <= d; seen[a] <= 1; end
  end
endmodule
""")
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="ram"))
    assert model.Frame.constructor(0).arity() == len(model.signals)
    x, y = smt.Consts("x y", model.Frame)
    now, then = ({k: f(s) for k, f in model.signals.items()} for s in (x, y))

    def at(frame, name):
        return frame[f"ram.{name}"]

    a, d, n = (at(now, name) for name in ("a", "d", "n"))
    mem, seen, we = (at(now, name) for name in ("mem", "seen", "we"))
    shift = smt.Extract(7, 0, n)
    large_shift = smt.UGE(n, 8)
    bit = smt.BitVecVal(1, 4) << smt.ZeroExt(2, a)
    selected = smt.Or(*(smt.And(a == i, smt.Extract(i, i, d) == 1) for i in range(4)))
    kd.prove(
        smt.ForAll(
            [x, y],
            model.step(x, y),
            smt.And(
                at(then, "q") == mem[a],
                at(then, "mem") == smt.If(we, smt.Store(mem, a, d), mem),
                at(then, "seen") == smt.If(we, seen | bit, seen),
                at(now, "left") == smt.If(large_shift, smt.BitVecVal(0, 8), d << shift),
                at(now, "right")
                == smt.If(large_shift, smt.BitVecVal(0, 8), smt.LShR(d, shift)),
                at(now, "product") == d * 3,
                at(now, "less") == d - 1,
                at(now, "twice") == smt.Concat(d, d),
                at(now, "any") == (d != 0),
                at(now, "selected") == selected,
            ),
        ),
        unfold=[model.step],
    )


@pytest.mark.parametrize("bounds", ["0:3", "3:0"])
def test_reflect_signed_memory_bounds(tmp_path: Path, bounds: str):
    source = tmp_path / "ram.v"
    source.write_text(f"""
module ram(input clk, input signed [3:0] i, input [7:0] d, output reg [7:0] q);
  reg [7:0] mem [{bounds}];
  always @(posedge clk) begin
    q <= mem[i];
    mem[i] <= d;
  end
endmodule
""")
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="ram"))
    x, y = smt.Consts("x y", model.Frame)
    i, d, mem, q = (model.signals[f"ram.{name}"] for name in ("i", "d", "mem", "q"))
    valid = smt.And(i(x) >= 0, i(x) < 4)
    addr = smt.Extract(1, 0, i(x))
    if bounds == "3:0":
        addr = 3 - addr
    kd.prove(
        smt.ForAll(
            [x, y],
            model.step(x, y),
            smt.And(
                q(y) == smt.If(valid, mem(x)[addr], smt.BitVecVal(0, 8)),
                mem(y) == smt.If(valid, smt.Store(mem(x), addr, d(x)), mem(x)),
            ),
        ),
        unfold=[model.step],
    )
    solver = smt.Solver()
    solver.add(kd.rewrite.unfold(model.step(x, y)))
    for index in (-1, 0, 3, 4):
        assert solver.check(i(x) == index) == smt.sat


def test_reflect_constant_and_conditional_memory_addresses(tmp_path: Path):
    source = tmp_path / "ram.v"
    source.write_text("""
module ram(input clk, c, we, input signed [1:0] i, input [7:0] d);
  reg [7:0] mem [0:3];
  always @(posedge clk)
    if (we) mem[2] <= d;
    else mem[c ? $unsigned(i) : 2'd1] <= d;
endmodule
""")
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="ram"))
    x, y = smt.Consts("x y", model.Frame)
    c, we, i, d, mem = (
        model.signals[f"ram.{name}"] for name in ("c", "we", "i", "d", "mem")
    )
    addr = smt.If(we(x), smt.BitVecVal(2, 2), smt.If(c(x), i(x), smt.BitVecVal(1, 2)))
    kd.prove(
        smt.ForAll([x, y], model.step(x, y), mem(y) == smt.Store(mem(x), addr, d(x))),
        unfold=[model.step],
    )


def test_reflect_single_bit_operands(tmp_path: Path):
    source = tmp_path / "bits.v"
    source.write_text("""
module bits(input clk, c, d, output [7:0] repeated, output lt, ge, le);
  reg [1:0] seen;
  assign repeated = {8{c}}, lt = c < d, ge = c >= d, le = c <= d;
  always @(posedge clk) seen[c] <= d;
endmodule
""")
    model = ebmc.reflect(cp.get_transition_system([str(source)], top="bits"))
    x, y = smt.Consts("x y", model.Frame)
    c, d, repeated, lt, ge, le, seen = (
        model.signals[f"bits.{name}"]
        for name in ("c", "d", "repeated", "lt", "ge", "le", "seen")
    )
    data = smt.If(d(x), smt.BitVecVal(1, 1), smt.BitVecVal(0, 1))
    kd.prove(
        smt.ForAll(
            [x, y],
            model.step(x, y),
            smt.And(
                repeated(x) == smt.If(c(x), smt.BitVecVal(255, 8), smt.BitVecVal(0, 8)),
                lt(x) == smt.And(smt.Not(c(x)), d(x)),
                ge(x) == smt.Or(c(x), smt.Not(d(x))),
                le(x) == smt.Or(smt.Not(c(x)), d(x)),
                seen(y)
                == smt.If(
                    c(x),
                    smt.Concat(data, smt.Extract(0, 0, seen(x))),
                    smt.Concat(smt.Extract(1, 1, seen(x)), data),
                ),
            ),
        ),
        unfold=[model.step],
    )


@pytest.mark.parametrize("op", ["+", "-", "*"])
def test_reflect_refuses_arithmetic_without_a_width(tmp_path: Path, op: str):
    source = tmp_path / "carry.v"
    source.write_text(f"""
module carry(input [7:0] a, b, input c, output [11:0] o);
  assign o = (a[3] {op} b[2]) << c;
endmodule
""")
    with pytest.raises(NotImplementedError, match="of type bool"):
        ebmc.reflect(cp.get_transition_system([str(source)], top="carry"))
