
`timescale 1ns/1ps

module counter_74HC161(
    input [3:0] abcd,
    input enable,
    input notreset,
    input notld,
    input clk,
    output reg [3:0] qabcd
);

always @(posedge clk or negedge notreset)
begin
  if (!notreset)
    qabcd <= 4'b0000;  // Reset counter
  else if (!notld)
    qabcd <= abcd;     // Load input value
  else if (enable)
    qabcd <= qabcd + 1;  // Increment counter
  else
    qabcd <= qabcd;     // Hold counter
end

endmodule


module adder_74HC283(
    input [3:0] a,
    input [3:0] b,
    input cin,
    output [3:0] s,
    output cout
);

    assign {cout, s} = a + b + cin;

endmodule


module data_select_74HC153(
    input [3:0] a,
    input [3:0] b,
    input [1:0] sel,
    output [1:0] y
);

    assign y[0] = a[sel];
    assign y[1] = b[sel];

endmodule

module command_decoder(
    input notcarry,
    input [7:0] d,
    output [3:0] l,
    output sel_a
);

    // It is unlikely I got this right. Well. Seems ok so far
    wire s3 =  d[4] | d[7];
    wire s6 = d[4] | notcarry;
    wire s12 = !d[6];
    assign l[0] = d[7] | d[6];
    assign l[1] = s12 | d[7];
    assign l[2] = !(d[7] & s12);
    assign l[3] = !(s6 & d[7] & d[6]);
    assign sel_a = s3;
endmodule

module td4_cpu_low(
    input clk,
    input notreset,   // reset signal
    input [7:0] insn, // instruction
    input [3:0] inp,  // input switches
    output reg [3:0] A,
    output reg [3:0] B,
    output reg [3:0] pc,
    output reg [3:0] outp
);

    wire [3:0] alu_out;
    wire [3:0] notload;
    wire cout;
    wire [3:0] imm; // immediate data
    wire sel_a;
    wire sel_b = insn[5];

    wire [3:0] opa;
    wire [3:0] opb = insn[3:0];

    assign imm = insn[3:0];

    adder_74HC283 alu(
        .a(opa),
        .b(opb),
        .cin(1'b0),
        .s(alu_out),
        .cout(cout)
    );

    data_select_74HC153 mux1(
        .a({1'b0, inp[0], B[0], A[0]}),
        .b({1'b0, inp[1], B[1], A[1]}),
        .sel({sel_b, sel_a}),
        .y(opa[1:0])
    );

    data_select_74HC153 mux2(
        .a({1'b0, inp[2], B[2], A[2]}),
        .b({1'b0, inp[3], B[3], A[3]}),
        .sel({sel_b, sel_a}),
        .y(opa[3:2])
    );

    reg prev_carry;

    always @(posedge clk or negedge notreset)
    begin
        if (!notreset)
            prev_carry <= 1'b0;
        else
            prev_carry <= cout;
    end

    command_decoder cmd(
        .notcarry(!prev_carry),
        .d(insn),
        .l(notload),
        .sel_a(sel_a)
    );


    counter_74HC161 a_counter(
        .abcd(alu_out),
        .notreset(notreset),
        .enable(1'b0),
        .notld(notload[0]),
        .clk(clk),
        .qabcd(A)
    );

    counter_74HC161 b_counter(
        .abcd(alu_out),
        .notreset(notreset),
        .enable(1'b0),
        .notld(notload[1]),
        .clk(clk),
        .qabcd(B)
    );

    counter_74HC161 out_counter(
        .abcd(alu_out),
        .notreset(notreset),
        .enable(1'b0),
        .notld(notload[2]),
        .clk(clk),
        .qabcd(outp)
    );

    counter_74HC161 pc_counter(
        .abcd(alu_out),
        .notreset(notreset),
        .enable(1'b1),
        .notld(notload[3]),
        .clk(clk),
        .qabcd(pc)
    );

endmodule
