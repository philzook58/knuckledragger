`timescale 1ns/1ps
module td4_cpu_high (
    input clk,
    input notreset,
    input [7:0] insn, // Program ROM (16 instructions)
    input [3:0] inp,            // Input switches
    output reg [3:0] outp,      // Output LEDs
    output reg [3:0] A,         // Register A
    output reg [3:0] B,         // Register B
    output reg [3:0] pc        // Program Counter
);
    reg carry;

    // Instruction opcodes
    parameter ADD_A_IM = 4'b0000, MOV_A_B = 4'b0001, IN_A = 4'b0010, MOV_A_IM = 4'b0011;
    parameter MOV_B_A = 4'b0100, ADD_B_IM = 4'b0101, IN_B = 4'b0110, MOV_B_IM = 4'b0111;
    parameter OUT_B = 4'b1001, OUT_IM = 4'b1011, JNC_IM = 4'b1110, JMP_IM = 4'b1111;





    always @(posedge clk or negedge notreset) begin
        if (!notreset) begin
            A <= 4'b0000;
            B <= 4'b0000;
            pc <= 4'b0000;
            carry <= 1'b0;
            outp <= 4'b0000;
        end else begin
            case (insn[7:4])
                ADD_A_IM:  {carry, A} <= A + insn[3:0];  // Add immediate to A
                MOV_A_B:   {carry, A} <= B + insn[3:0];            // ACTUALLY add immedate also
                IN_A:      {carry, A} <= inp + insn[3:0];                     // Read input to A
                MOV_A_IM:  {carry, A} <= insn[3:0];               // Move immediate to A
                MOV_B_A:   {carry, B} <= A + insn[3:0];                       // Move A to B
                ADD_B_IM:  {carry, B} <= B + insn[3:0];  // Add immediate to B
                IN_B:      {carry, B} <= inp + insn[3:0];                     // Read input to B
                MOV_B_IM:  {carry, B} <= insn[3:0];               // Move immediate to B
                OUT_B:     {carry, outp} <= B + insn[3:0];                    // Output B to LEDs
                OUT_IM:    {carry, outp} <= insn[3:0];            // Output immediate to LEDs
            endcase

            // Control Flow (PC updates)
            case (insn[7:4])
                JNC_IM:
                    begin
                        pc <= (!carry) ? insn[3:0] : pc + 1; // Jump if no carry
                        carry <= 1'b0;
                    end
                JMP_IM:
                    begin
                        pc <= insn[3:0];                     // Unconditional jump
                        carry <= 1'b0;
                    end
                default:   pc <= pc + 1;                        // Increment PC normally
            endcase
        end
    end
endmodule
