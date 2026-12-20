"""A concrete TD4 interpreter for the twelve documented opcodes.

The hardware adds the low instruction nibble even on register moves and
input/output instructions. Jump instructions clear carry and JNC tests
the carry from the previous instruction.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass

Nibble = int
Byte = int


@dataclass(frozen=True)
class State:
    a: Nibble = 0
    b: Nibble = 0
    pc: Nibble = 0
    out: Nibble = 0
    carry: bool = False


def opcode(insn: Byte) -> Nibble:
    return insn >> 4


def nibble(value: int) -> Nibble:
    return value & 0xF


def add_nibbles(left: Nibble, right: Nibble) -> int:
    return left + right


def legal_opcode(insn: Byte) -> bool:
    op = opcode(insn)
    return (op & 8) == 0 or op == 9 or op == 11 or op == 14 or op == 15


def step(state: State, insn: Byte, switches: Nibble) -> State:
    op = opcode(insn)
    immediate = nibble(insn)
    pc = nibble(state.pc + 1)
    a, b, out, carry = state.a, state.b, state.out, state.carry

    if (op & 8) == 0 or op == 9 or op == 11:
        source = op & 3
        operand = (
            a if source == 0 else b if source == 1 else switches if source == 2 else 0
        )
        total = add_nibbles(operand, immediate)
        result = nibble(total)
        carry = (total & 16) != 0
        if (op & 8) != 0:
            out = result
        elif (op & 4) != 0:
            b = result
        else:
            a = result
    elif op == 14:
        pc = pc if carry else immediate
        carry = False
    elif op == 15:
        pc = immediate
        carry = False
    else:
        # Reserved opcodes are excluded from programs checked against hardware.
        pass
    return State(a, b, pc, out, carry)


def run(
    program: Sequence[Byte], inputs: Iterable[Nibble], *, initial: State = State()
) -> list[State]:
    """Fetch and execute one ROM instruction per switch sample."""
    if len(program) > 16 or any(not 0 <= insn <= 0xFF for insn in program):
        raise ValueError("TD4 ROM holds up to sixteen byte instructions")
    if any(
        not 0 <= word <= 0xF for word in (initial.a, initial.b, initial.pc, initial.out)
    ):
        raise ValueError("TD4 registers are four bits")
    trace = [initial]
    for switches in inputs:
        state = trace[-1]
        if not 0 <= state.pc < len(program):
            raise ValueError(f"no instruction at address {state.pc:#x}")
        insn = program[state.pc]
        if not legal_opcode(insn):
            raise ValueError(f"undocumented opcode {opcode(insn):#x} at {state.pc:#x}")
        if not 0 <= switches <= 0xF:
            raise ValueError("TD4 inputs are four bits")
        trace.append(step(state, insn, switches))
    return trace
