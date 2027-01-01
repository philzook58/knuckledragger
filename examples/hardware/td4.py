"""
The TD4, a 4-bit CPU, in two steps: `fetch` and `execute`.

The order of the two in a cycle decides the hardware. `execute(fetch(s))` does a whole instruction in one clock.
`fetch(execute(s))` is a pipeline: it executes one instruction while it fetches the next.
Both are proved from the same two facts about the steps.
"""

from kdrag.all import *

from examples.hardware.hardware import Module, follows, read_back, verilog
from examples.reflect2 import td4 as python_td4

Nibble, Byte = smt.BitVecSort(4), smt.BitVecSort(8)
bits = smt.Extract

Regs = kd.Struct(
    "Regs",
    ("a", Nibble),
    ("b", Nibble),
    ("pc", Nibble),
    ("out", Nibble),
    ("carry", smt.BoolSort()),
)
Cpu = kd.Struct("Cpu", ("regs", Regs), ("insn", Byte), ("full", smt.BoolSort()))
r = smt.Const("r", Regs)
s, s1, after_fetch, after_execute = smt.Consts("s s1 after_fetch after_execute", Cpu)
switches, leds, addr = smt.BitVecs("switches leds addr", 4)
insn = smt.BitVec("insn", 8)

# ---- one instruction. All but a jump go through the one adder ----


def instruction():
    op, im = bits(7, 4, insn), bits(3, 0, insn)
    which = bits(1, 0, op)
    total = im + If(which == 0, r.a, If(which == 1, r.b, If(which == 2, switches, 0)))
    to_a, to_b, to_out = bits(3, 2, op) == 0, bits(3, 2, op) == 1, Or(op == 9, op == 11)
    jump = Or(op == 15, And(op == 14, Not(r.carry)))
    return Regs(
        If(to_a, total, r.a),
        If(to_b, total, r.b),
        If(jump, im, r.pc + 1),
        If(to_out, total, r.out),
        If(
            Or(to_a, to_b, to_out), smt.ULT(total, im), And(r.carry, op != 14, op != 15)
        ),
    )


td4 = kd.define("td4", [r, insn, switches], instruction())

nat = smt.BV2Int


def as_python(r):
    return python_td4.StateSort(nat(r.a), nat(r.b), nat(r.pc), nat(r.out), r.carry)


td4_ok = kd.prove(
    ForAll([r, insn, switches],
           as_python(td4(r, insn, switches)) == python_td4.step(as_python(r), nat(insn), nat(switches))),
    unfold=1, timeout=5000,
)  # fmt: skip
"""It is the same CPU as the interpreter written in Python."""

# ---- the steps. A step that can not run now does nothing ----

fetched = s._replace(insn=insn, full=True)
executed = s._replace(regs=td4(s.regs, s.insn, switches), full=False)

fetch = kd.define("fetch", [s, insn], If(s.full, s, fetched))
execute = kd.define("execute", [s, switches], If(s.full, executed, s))

# ---- the spec is the program running, one instruction at a time ----

rom = smt.Const("rom", smt.ArraySort(Nibble, Byte))
spec = kd.define("spec", [rom, switches, r], td4(r, rom[r.pc], switches))
inv = kd.define("inv", [rom, s], Implies(s.full, s.insn == rom[s.regs.pc]))

# ---- what each step does ----

s_fetch, s_execute = fetch(s, rom[s.regs.pc]), execute(s, switches)
fetch_ok = kd.prove(
    ForAll(
        [rom, s],
        inv(rom, s),
        And(inv(rom, s_fetch), s_fetch.full, s_fetch.regs == s.regs),
    ),
    unfold=[fetch, inv],
)
execute_ok = kd.prove(
    ForAll([rom, switches, s], inv(rom, s),
           And(inv(rom, s_execute), Not(s_execute.full),
               s_execute.regs == If(s.full, spec(rom, switches, s.regs), s.regs))),
    unfold=[execute, inv, spec],
)  # fmt: skip

# ---- two cycles, each proved without opening the steps ----

single = kd.define("single", [rom, switches, s], execute(s_fetch, switches))
pipeline = kd.define(
    "pipeline", [rom, switches, s], fetch(s_execute, rom[s_execute.regs.pc])
)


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

# ---- the hardware. The program is outside: `addr` goes out, and `insn` comes back in the same clock ----

ports = [switches, insn, leds, addr, s, s1]
single_cpu = kd.define("single_cpu", ports, smt.Exists([after_fetch], And(
    leds == s.regs.out,
    addr == s.regs.pc,
    after_fetch == fetch(s, insn),
    s1 == execute(after_fetch, switches))))  # fmt: skip
pipeline_cpu = kd.define("pipeline_cpu", ports, smt.Exists([after_execute], And(
    leds == s.regs.out,
    after_execute == execute(s, switches),
    addr == after_execute.regs.pc,
    s1 == fetch(after_execute, insn))))  # fmt: skip


def with_program(cpu, cycle):
    """Next to a program that answers, the hardware does `cycle`."""
    return kd.prove(
        ForAll(
            [rom, *ports], cpu(*ports), insn == rom[addr], s1 == cycle(rom, switches, s)
        ),
        by=[cpu.defn, cycle.defn],
    )


single_cpu_ok, pipeline_cpu_ok = (
    with_program(single_cpu, single),
    with_program(pipeline_cpu, pipeline),
)

start = Cpu(
    Regs(*[smt.BitVecVal(0, 4)] * 4, smt.BoolVal(False)),
    smt.BitVecVal(0, 8),
    smt.BoolVal(False),
)
SINGLE, PIPELINE = [
    Module(cpu, [switches, insn], [leds, addr], s, s1, start)
    for cpu in [single_cpu, pipeline_cpu]
]

if __name__ == "__main__":
    print(pipeline_ok)
    print(verilog(PIPELINE))
    for m in [SINGLE, PIPELINE]:
        read_back(m)
        print(m.rel, "read back")
