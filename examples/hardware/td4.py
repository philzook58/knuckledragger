"""
The TD4, a 4-bit CPU, in two steps: `fetch` and `execute`.

The order of the two in a cycle decides the hardware. `execute(fetch(s))` does a whole instruction in one clock.
`fetch(execute(s))` is a pipeline: it executes one instruction while it fetches the next.
Both are proved from the same two facts about the steps.
"""

from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import Annotated

from examples.hardware.hardware import (
    Module,
    follows,
    implements,
    reflect_yosys,
    verilog,
)

import kdrag as kd
from examples.reflect2 import td4 as python_td4
from kdrag import smt
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import And, ForAll, If, Not

type Nibble = Annotated[int, smt.BitVecSort(4)]
type Byte = Annotated[int, smt.BitVecSort(8)]
type Rom = Callable[[Nibble], Byte]


@dataclass(frozen=True)
class Regs:
    a: Nibble
    b: Nibble
    pc: Nibble
    out: Nibble
    carry: bool


@dataclass(frozen=True)
class Cpu:
    regs: Regs
    insn: Byte
    full: bool


x, y = smt.BitVec("x", 4), smt.BitVec("y", 8)
# reflect2 has no conversions between widths
wide = kd.define("wide", [x], smt.ZeroExt(4, x))
low = kd.define("low", [y], smt.Extract(3, 0, y))

# ---- one instruction. All but a jump go through the one adder ----


@reflect
def td4(r: Regs, insn: Byte, switches: Nibble) -> Regs:
    op, im = (insn >> 4) & 15, insn & 15
    source = (
        wide(r.a)
        if op & 3 == 0
        else wide(r.b)
        if op & 3 == 1
        else wide(switches)
        if op & 3 == 2
        else 0
    )
    total = source + im
    result, carry = low(total), total >= 16
    next = replace(r, pc=r.pc + 1, carry=False)
    match op:
        case 0 | 1 | 2 | 3:  # ADD A; MOV A, B; IN A; MOV A
            return replace(next, a=result, carry=carry)
        case 4 | 5 | 6 | 7:  # MOV B, A; ADD B; IN B; MOV B
            return replace(next, b=result, carry=carry)
        case 9 | 11:  # OUT B; OUT
            return replace(next, out=result, carry=carry)
        case 14:  # JNC
            return next if r.carry else replace(next, pc=low(im))
        case 15:  # JMP
            return replace(next, pc=low(im))
    return replace(next, carry=r.carry)


# ---- the steps. A step that can not run now does nothing ----


@reflect
def fetch(s: Cpu, insn: Byte) -> Cpu:
    if s.full:
        return s
    return replace(s, insn=insn, full=True)


@reflect
def execute(s: Cpu, switches: Nibble) -> Cpu:
    if not s.full:
        return s
    return replace(s, regs=td4(s.regs, s.insn, switches), full=False)


# ---- two cycles, next to a program ----


@reflect
def single(rom: Rom, switches: Nibble, s: Cpu) -> Cpu:
    s = fetch(s, rom(s.regs.pc))
    return execute(s, switches)


@reflect
def pipeline(rom: Rom, switches: Nibble, s: Cpu) -> Cpu:
    s = execute(s, switches)
    return fetch(s, rom(s.regs.pc))


# ---- the spec is the program running, one instruction at a time ----


@reflect
def spec(rom: Rom, switches: Nibble, r: Regs) -> Regs:
    return td4(r, rom(r.pc), switches)


@reflect
def inv(rom: Rom, s: Cpu) -> bool:
    return not s.full or s.insn == rom(s.regs.pc)


# ---- the hardware. The program is outside: `addr` goes out, and `insn` comes back in the same clock ----


@dataclass(frozen=True)
class Out:
    leds: Nibble
    addr: Nibble


@reflect
def single_cpu(s: Cpu, switches: Nibble, insn: Byte) -> tuple[Out, Cpu]:
    return Out(s.regs.out, s.regs.pc), execute(fetch(s, insn), switches)


@reflect
def pipeline_cpu(s: Cpu, switches: Nibble, insn: Byte) -> tuple[Out, Cpu]:
    after = execute(s, switches)
    return Out(s.regs.out, after.regs.pc), fetch(after, insn)


# ---- proofs ----

s, r, rom = (
    smt.Const("s", smt.sort_of(Cpu)),
    smt.Const("r", smt.sort_of(Regs)),
    smt.Const("rom", smt.sort_of(Rom)),
)
switches, insn = smt.BitVec("switches", 4), smt.BitVec("insn", 8)


def as_python(r):
    return python_td4.StateSort(
        *[smt.BV2Int(f) for f in [r.a, r.b, r.pc, r.out]], r.carry
    )


same = as_python(td4(r, insn, switches)) == python_td4.step(
    as_python(r), smt.BV2Int(insn), smt.BV2Int(switches)
)
opcodes = [
    kd.prove(ForAll([r, insn, switches], smt.Extract(7, 4, insn) == op, same), unfold=2)
    for op in range(16)
]
td4_ok = follows(
    ForAll([r, insn, switches], same), lambda *xs: [case(*xs) for case in opcodes]
)
"""It is the same CPU as the interpreter written with ints."""

fetched, executed = fetch(s, rom[s.regs.pc]), execute(s, switches)
fetch_ok = kd.prove(
    ForAll(
        [rom, s],
        inv(rom, s),
        And(inv(rom, fetched), fetched.full, fetched.regs == s.regs),
    ),
    unfold=[fetch.decl, inv.decl],
)
execute_ok = kd.prove(
    ForAll([rom, switches, s], inv(rom, s),
           And(inv(rom, executed), Not(executed.full),
               executed.regs == If(s.full, spec(rom, switches, s.regs), s.regs))),
    unfold=[execute.decl, inv.decl, spec.decl],
)  # fmt: skip


def one_instruction(cycle, full, facts):
    """Each cycle does exactly one instruction. Between two cycles, `s.full` is always `full`."""
    after = cycle(rom, switches, s)
    return follows(
        ForAll([rom, switches, s], inv(rom, s), s.full == full,
               And(inv(rom, after), after.full == full, after.regs == spec(rom, switches, s.regs))),
        facts,
    )  # fmt: skip


single_ok = one_instruction(single, False, lambda rom, switches, s: [
    single.defn(rom, switches, s), fetch_ok(rom, s), execute_ok(rom, switches, fetch(s, rom[s.regs.pc]))])  # fmt: skip
pipeline_ok = one_instruction(pipeline, True, lambda rom, switches, s: [
    pipeline.defn(rom, switches, s), execute_ok(rom, switches, s), fetch_ok(rom, execute(s, switches))])  # fmt: skip


def with_program(cpu, cycle):
    """Next to a program that answers, the hardware does `cycle`."""
    result = cpu(s, switches, insn)
    return kd.prove(
        ForAll(
            [rom, switches, insn, s],
            insn == rom[result[0].addr],
            result[1] == cycle(rom, switches, s),
        ),
        by=[cpu.defn, cycle.defn],
    )


single_cpu_ok, pipeline_cpu_ok = (
    with_program(single_cpu, single),
    with_program(pipeline_cpu, pipeline),
)

START = Cpu(Regs(0, 0, 0, 0, False), 0, False)
SINGLE, PIPELINE = Module(single_cpu, START), Module(pipeline_cpu, START)

if __name__ == "__main__":
    for m in [SINGLE, PIPELINE]:
        text = verilog(m)
        print(text)
        implements(reflect_yosys(m, text), m)
        print("Yosys agrees on", m.name)
