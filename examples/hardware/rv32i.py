"""
What a RISC-V program does: the 37 instructions of RV32I that compute, jump, load and store.

`step` runs one instruction. Everything about the pipeline in `pipeline.py` is proved against it, so it is the file to read.
Not here: traps, so odd addresses and unknown instructions are not as in the manual, and `fence`, `ecall` and `ebreak`.
"""

from collections.abc import Callable
from dataclasses import dataclass
from typing import Annotated

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import reflect

type Word = Annotated[int, smt.BitVecSort(32)]  # signed, so `<` and `>>` are too
type Reg = Annotated[int, smt.BitVecSort(5)]
type Place = Annotated[int, smt.BitVecSort(30)]  # the number of a word in memory
type Regs = Callable[[Reg], Word]
type Mem = Callable[[Place], Word]

LUI, AUIPC, JAL, JALR, BRANCH = 0x37, 0x17, 0x6F, 0x67, 0x63
LOAD, STORE, IMM, OP = 0x03, 0x23, 0x13, 0x33

# ---- what reflect2 can not say ----

x, y = smt.BitVecs("x y", 32)
regs, mem = smt.Const("regs", smt.sort_of(Regs)), smt.Const("mem", smt.sort_of(Mem))
r, p = smt.BitVec("r", 5), smt.BitVec("p", 30)

reg_of = kd.define("reg_of", [x], smt.Extract(4, 0, x))
place = kd.define("place", [x], smt.Extract(31, 2, x))
below = kd.define("below", [x, y], smt.ULT(x, y))
shift_right = kd.define("shift_right", [x, y], smt.LShR(x, y))
set_reg = kd.define("set_reg", [regs, r, x], smt.Store(regs, r, x))
set_word = kd.define("set_word", [mem, p, x], smt.Store(mem, p, x))

# ---- the parts of an instruction ----


@reflect
def opcode(insn: Word) -> Word:
    return insn & 0x7F


@reflect
def funct3(insn: Word) -> Word:
    return (insn >> 12) & 7


@reflect
def rd(insn: Word) -> Reg:
    return reg_of(insn >> 7)


@reflect
def rs1(insn: Word) -> Reg:
    return reg_of(insn >> 15)


@reflect
def rs2(insn: Word) -> Reg:
    return reg_of(insn >> 20)


@reflect
def writes(insn: Word) -> bool:
    """Does it write a register? Register 0 is always 0"""
    return opcode(insn) != BRANCH and opcode(insn) != STORE and rd(insn) != 0


@reflect
def imm(insn: Word) -> Word:
    """The constant in it. Its bits are in another place for each kind of instruction"""
    op, sign = opcode(insn), insn >> 31
    if op == LUI or op == AUIPC:
        return insn & -4096
    if op == JAL:
        return (sign << 20) | (insn & 0xFF000) | ((insn >> 9) & 0x800) | ((insn >> 20) & 0x7FE)
    if op == BRANCH:
        return (sign << 12) | ((insn << 4) & 0x800) | ((insn >> 20) & 0x7E0) | ((insn >> 7) & 0x1E)
    if op == STORE:
        return ((insn >> 25) << 5) | ((insn >> 7) & 0x1F)
    return insn >> 20


# ---- what it does, from its two operands ----


@reflect
def alu(f3: Word, alt: bool, x: Word, y: Word) -> Word:
    match f3:
        case 0:
            return x - y if alt else x + y
        case 1:
            return x << (y & 31)
        case 2:
            return 1 if x < y else 0
        case 3:
            return 1 if below(x, y) else 0
        case 4:
            return x ^ y
        case 5:
            return x >> (y & 31) if alt else shift_right(x, y & 31)
        case 6:
            return x | y
    return x & y


@reflect
def result(insn: Word, pc: Word, a: Word, b: Word) -> Word:
    """What goes to `rd`, for all but loads"""
    op, f3 = opcode(insn), funct3(insn)
    if op == LUI:
        return imm(insn)
    if op == AUIPC:
        return pc + imm(insn)
    if op == JAL or op == JALR:
        return pc + 4
    alt = insn & 0x40000000 != 0 and (op == OP or f3 == 5)  # SUB, SRA, SRAI
    return alu(f3, alt, a, b if op == OP else imm(insn))


@reflect
def taken(f3: Word, a: Word, b: Word) -> bool:
    """BEQ, BNE, BLT, BGE, BLTU, BGEU"""
    yes = a == b if f3 < 4 else a < b if f3 < 6 else below(a, b)
    return yes == (f3 & 1 == 0)


@reflect
def next_pc(insn: Word, pc: Word, a: Word, b: Word) -> Word:
    op = opcode(insn)
    if op == JALR:
        return (a + imm(insn)) & -2
    if op == JAL or (op == BRANCH and taken(funct3(insn), a, b)):
        return pc + imm(insn)
    return pc + 4


# ---- memory is words. A byte or half is somewhere in one ----


@reflect
def offset(at: Word) -> Word:
    """Where in the word, in bits"""
    return (at & 3) << 3


@reflect
def loaded(insn: Word, at: Word, word: Word) -> Word:
    """LB, LH, LBU, LHU, LW"""
    got = shift_right(word, offset(at))
    match funct3(insn):
        case 0:
            return (got << 24) >> 24
        case 1:
            return (got << 16) >> 16
        case 4:
            return got & 0xFF
        case 5:
            return got & 0xFFFF
    return got


@reflect
def mask(insn: Word, at: Word) -> Word:
    """SB, SH, SW: the bits of the word that it writes"""
    f3 = funct3(insn)
    low: Word = 0xFF if f3 == 0 else 0xFFFF if f3 == 1 else -1
    return low << offset(at)


@reflect
def stored(mem: Mem, at: Word, mask: Word, data: Word) -> Mem:
    return set_word(mem, place(at), (mem(place(at)) & ~mask) | (data & mask))


# ---- the program running ----


@dataclass(frozen=True)
class Arch:
    pc: Word
    regs: Regs
    mem: Mem


@reflect
def step(rom: Mem, s: Arch) -> Arch:
    insn = rom(place(s.pc))
    a, b = s.regs(rs1(insn)), s.regs(rs2(insn))
    at = a + imm(insn)
    value = loaded(insn, at, s.mem(place(at))) if opcode(insn) == LOAD else result(insn, s.pc, a, b)
    regs = set_reg(s.regs, rd(insn), value) if writes(insn) else s.regs
    mem = stored(s.mem, at, mask(insn, at), b << offset(at)) if opcode(insn) == STORE else s.mem
    return Arch(next_pc(insn, s.pc, a, b), regs, mem)
