"""The byte sum used by the sum_two contract."""

import kdrag as kd
from kdrag.contrib.cbmc import Program
from kdrag.smt import BitVec, Const, FuncDeclRef, Function, If, ZeroExt


def define_byte_sum(program: Program) -> FuncDeclRef:
    """``byte_sum(world, p, n)``: the bytes ``p[0..n)`` summed modulo ``2**32``."""
    world = Const("world", program.World)
    p = BitVec("p", 64)
    n = BitVec("n", 32)
    name = f"{program.State}.byte_sum"
    # The recursive branch strictly decreases the unsigned count.
    byte_sum = Function(name, program.World, p.sort(), n.sort(), n.sort())
    return kd.define(
        name,
        [world, p, n],
        If(
            n == 0,
            0,
            byte_sum(world, p, n - 1)
            + ZeroExt(24, program.World.heap(world)[p + ZeroExt(32, n - 1)]),
        ),
    )
