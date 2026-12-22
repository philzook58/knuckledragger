"""
The Hack CPU of nand2tetris as an interpreter written in Python.

The registers are bitvectors in a struct and the RAM is an array, so the interpreter builds terms and
runs in WebAssembly, but does not run as Python.
"""

import kdrag as kd
from kdrag import Theorem, prove, smt
from kdrag.contrib.reflect2 import reflect, store
from kdrag.contrib.wasm import WasmFunction
from kdrag.smt import ForAll, If

Word = smt.BitVecSort(16)
Memory = smt.ArraySort(Word, Word)
CPU = kd.Struct("HackCPU", ("a", Word), ("d", Word), ("pc", Word), ("ram", Memory))


@reflect(Word, Word, Word, Word)
def alu(control, x, y):
    """The six control bits are zx, nx, zy, ny, f and no."""
    if control & 0b100000 != 0:
        x = 0
    if control & 0b010000 != 0:
        x = ~x
    if control & 0b001000 != 0:
        y = 0
    if control & 0b000100 != 0:
        y = ~y
    out = x + y if control & 0b000010 != 0 else x & y
    if control & 0b000001 != 0:
        out = ~out
    return out


@reflect(Word, Word, smt.BoolSort())
def jumps(jump, out):
    """The three jump bits ask for a negative, a zero and a positive output."""
    return (
        (jump & 0b100 != 0 and out < 0)
        or (jump & 0b010 != 0 and out == 0)
        or (jump & 0b001 != 0 and out > 0)
    )


@reflect(Memory, CPU, CPU)
def step(rom, s):
    insn = rom[s.pc]
    if insn >= 0:  # the top bit is clear: @value
        return s._replace(a=insn, pc=s.pc + 1)
    # 111accccccdddjjj. Every part reads the registers as they were before the instruction.
    y = s.ram[s.a] if insn & 0x1000 != 0 else s.a
    out = alu((insn >> 6) & 0b111111, s.d, y)
    return CPU(
        out if insn & 0b100000 != 0 else s.a,
        out if insn & 0b010000 != 0 else s.d,
        s.a if jumps(insn & 0b111, out) else s.pc + 1,
        store(s.ram, s.a, out) if insn & 0b001000 != 0 else s.ram,
    )


@reflect(Memory, CPU, smt.IntSort(), CPU)
def run(rom, s, n):
    for _ in range(n, 0, -1):
        s = step(rom, s)
    return s


# The ALU computes the functions in the book's table.
x, y = smt.BitVecs("x y", 16)
COMP = {
    0b101010: smt.BitVecVal(0, 16),
    0b111111: smt.BitVecVal(1, 16),
    0b111010: smt.BitVecVal(-1, 16),
    0b001100: x,
    0b110000: y,
    0b001101: ~x,
    0b110001: ~y,
    0b001111: -x,
    0b110011: -y,
    0b011111: x + 1,
    0b110111: y + 1,
    0b001110: x - 1,
    0b110010: y - 1,
    0b000010: x + y,
    0b010011: x - y,
    0b000111: y - x,
    0b000000: x & y,
    0b010101: x | y,
}
alu_correct = {
    control: prove(ForAll([x, y], alu(control, x, y) == f), by=[alu.defn])
    for control, f in COMP.items()
}


def assemble(name: str, *insns: int) -> smt.ExprRef:
    rom = smt.K(Word, smt.BitVecVal(0, 16))
    for i, insn in enumerate(insns):
        rom = store(rom, i, insn)
    return kd.define_const(name, rom)


# The book's Max.asm, RAM[2] = max(RAM[0], RAM[1])
MAX = assemble(
    "hack_max",
    0x0000,  # @R0
    0xFC10,  # D=M
    0x0001,  # @R1
    0xF4D0,  # D=D-M
    0x000A,  # @10
    0xE301,  # D;JGT
    0x0001,  # @R1
    0xFC10,  # D=M
    0x000C,  # @12
    0xEA87,  # 0;JMP
    0x0000,  # @R0
    0xFC10,  # D=M
    0x0002,  # @R2
    0xE308,  # M=D
    0x000E,  # @14
    0xEA87,  # 0;JMP
)

a, d = smt.BitVecs("a d", 16)
ram = smt.Const("ram", Memory)


def at(pc: int, ram) -> smt.DatatypeRef:
    return CPU(a, d, smt.BitVecVal(pc, 16), ram)


def execute(l, n: int):
    """Unfold n steps. From a known program counter each leaves a CPU(...) and no choices."""
    for _ in range(n):
        l.unfold(run.loops[0], MAX)
        l.unfold(step)
        l.unfold(alu, jumps)
        l.simp()


@Theorem(ForAll([a, d, ram], run(MAX, at(10, ram), 8).ram[2] == ram[0]))
def max_first(l):
    """The branch that copies R0."""
    l.fixes()
    l.unfold(run)
    execute(l, 8)
    l.auto(by=[run.loops[0].defn])


@Theorem(ForAll([a, d, ram], run(MAX, at(6, ram), 8).ram[2] == ram[1]))
def max_second(l):
    """The branch that copies R1."""
    l.fixes()
    l.unfold(run)
    execute(l, 8)
    l.auto(by=[run.loops[0].defn])


@Theorem(
    ForAll(
        [a, d, ram],
        ram[0] >= 0,
        ram[1] >= 0,
        run(MAX, at(0, ram), 14).ram[2] == If(ram[0] > ram[1], ram[0], ram[1]),
    )
)
def max_correct(l):
    """Max.asm is correct on nonnegative inputs, from any registers and memory."""
    a, d, ram = l.fixes()
    l.intros()
    l.unfold(run)
    # Six steps lead to the jump, which picks one of the two branches.
    execute(l, 6)
    diff = ram[0] - ram[1]
    first = max_first(smt.BitVecVal(10, 16), diff, ram)
    second = max_second(smt.BitVecVal(10, 16), diff, ram)
    l.auto(by=[first, second, run.defn, MAX.defn])


def run_max(r0: int, r1: int) -> int:
    """
    Run Max.asm in WebAssembly.

    >>> run_max(3, 5), run_max(5, 3)
    (5, 5)

    The theorem needs its hypotheses. `D=D-M` overflows here, and the answer is -30000.

    >>> run_max(30000, -30000)
    35536
    """
    zero = smt.BitVecVal(0, 16)
    memory = store(store(smt.K(Word, zero), 0, x), 1, y)
    result = run.decl(MAX, CPU(zero, zero, zero, memory), 14).ram[2]
    return WasmFunction([x, y], result)(r0, r1)
