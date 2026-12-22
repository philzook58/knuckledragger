"""
The TD4, a 4-bit CPU with sixteen bytes of ROM, as an interpreter written in Python.

The state is a tuple of ints, so the interpreter runs as Python, as a term, and in WebAssembly:

>>> COUNT = [0x51, 0x90, 0xF0]  # ADD B, 1; OUT B; JMP 0
>>> run(COUNT, RESET, 0, 9)
(0, 3, 0, 3, False)
>>> run.agrees(COUNT, RESET, 0, 9)
True
"""

import kdrag as kd
from kdrag import Theorem, smt
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import And, ForAll, Not

Int, Bool = smt.IntSort(), smt.BoolSort()
Program = smt.SeqSort(Int)
State = kd.TupleSort(Int, Int, Int, Int, Bool)
"""The registers A and B, the program counter, the output port and the carry flag."""

RESET = (0, 0, 0, 0, False)


@reflect(State, Int, Int, State)
def step(state, insn, switches):
    """The high nibble of an instruction is the opcode. The low nibble is added even by a move, IN or OUT."""
    a, b, pc, out, carry = state
    op, imm = insn // 16, insn % 16
    next_pc = (pc + 1) % 16
    match op:
        case 14:  # JNC
            return a, b, next_pc if carry else imm, out, False
        case 15:  # JMP
            return a, b, imm, out, False
    source = a if op % 4 == 0 else b if op % 4 == 1 else switches if op % 4 == 2 else 0
    total = source + imm
    result, overflow = total % 16, total >= 16
    match op:
        case 0 | 1 | 2 | 3:  # ADD A; MOV A, B; IN A; MOV A
            return result, b, next_pc, out, overflow
        case 4 | 5 | 6 | 7:  # MOV B, A; ADD B; IN B; MOV B
            return a, result, next_pc, out, overflow
        case 9 | 11:  # OUT B; OUT
            return a, b, next_pc, result, overflow
    # The other opcodes are undocumented. Here they do nothing.
    return a, b, next_pc, out, carry


@reflect(Program, State, Int, Int, State)
def run(program, state, switches, n):
    """`n` steps with the switches held."""
    for _ in range(n):
        state = step(state, program[state[2]], switches)
    return state


s = smt.Const("s", State)
insn, switches = smt.Ints("insn switches")


def is_nibble(x):
    return And(x >= 0, x < 16)


def is_state(s):
    return And(*[is_nibble(s[i]) for i in range(4)])


@Theorem(
    ForAll(
        [s, insn, switches],
        is_state(s),
        is_nibble(switches),
        And(insn >= 0, insn < 256),
        is_state(step(s, insn, switches)),
    )
)
def step_is_state(l):
    """The registers stay four bits wide."""
    l.fixes()
    l.auto(by=[step.defn])


a, b, out = smt.Ints("a b out")
carry = smt.Bool("carry")
ECHO = [0x60, 0x90, 0xF0]  # IN B; OUT B; JMP 0


@Theorem(
    ForAll(
        [a, b, out, carry, switches],
        is_nibble(switches),
        run(
            smt.Concat(*[smt.Unit(smt.IntVal(i)) for i in ECHO]),
            State(a, b, smt.IntVal(0), out, carry),
            switches,
            3,
        )
        == State(a, switches, smt.IntVal(0), switches, smt.BoolVal(False)),
    )
)
def echo_correct(l):
    """From any registers, a round of ECHO copies the switches to the output."""
    l.fixes()
    l.intros()
    l.unfold(run)
    for _ in range(4):
        l.unfold(run.loops[0])
        l.simp()
        l.unfold(step)
        l.simp()
    l.auto()
