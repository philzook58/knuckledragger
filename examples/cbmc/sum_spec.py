"""Byte-range definitions used by the sum_two contract."""

import kdrag as kd
from kdrag.contrib.cbmc import Program
from kdrag.contrib.cbmc.memory import valid_byte_range
from kdrag.smt import And, BitVec, Const, Extract, FuncDeclRef, Function, If, ZeroExt


def sum_definitions(program: Program) -> tuple[FuncDeclRef, FuncDeclRef]:
    memory = Const("memory", program.World)
    p = BitVec("p", 64)
    n = BitVec("n", 32)
    name = f"{program.State}.byte_sum"

    # The recursive branch strictly decreases the unsigned count.
    byte_sum = Function(name, program.World, p.sort(), n.sort(), n.sort())
    byte_sum = kd.define(
        name,
        [memory, p, n],
        If(
            n == 0,
            0,
            byte_sum(memory, p, n - 1)
            + ZeroExt(24, program.World.bytes(memory)[p + ZeroExt(32, n - 1)]),
        ),
    )
    valid_bytes = kd.kernel.define_simple(
        f"{program.State}.valid_bytes",
        [memory, p, n],
        And(
            Extract(55, 0, p) == 0,
            valid_byte_range(program, memory, p, ZeroExt(32, n)),
        ),
    )
    return byte_sum, valid_bytes
