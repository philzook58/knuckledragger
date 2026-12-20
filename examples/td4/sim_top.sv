`timescale 1ns/1ps
module td4_sim (
    input clk, notreset,
    input [7:0] insn,
    input [3:0] inp,
    output [16:0] behavioral, chips
);
    td4_cpu_high high_cpu (
        .clk(clk), .notreset(notreset), .insn(insn), .inp(inp),
        .A(behavioral[16:13]), .B(behavioral[12:9]),
        .pc(behavioral[8:5]), .outp(behavioral[4:1])
    );
    assign behavioral[0] = high_cpu.carry;

    td4_cpu_low low_cpu (
        .clk(clk), .notreset(notreset), .insn(insn), .inp(inp),
        .A(chips[16:13]), .B(chips[12:9]), .pc(chips[8:5]), .outp(chips[4:1])
    );
    assign chips[0] = low_cpu.prev_carry;
endmodule
