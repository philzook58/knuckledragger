"""Contract for summing two byte ranges."""

from pathlib import Path

import cbmcpy
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import reflect
from kdrag.contrib.cbmc.memory import valid_byte_range

source = Path(__file__).with_name("sum_bytes.c")
goto = cbmcpy.initialize_goto_model([str(source)], {"function": "example"})
cbmcpy.goto_check_c({"pointer-check": True, "bounds-check": True}, goto)
program = reflect(goto, entries=("sum_two",))

p, q = smt.BitVecs("p q", 64)
n, m = smt.BitVecs("n m", 32)
memory = smt.Const("memory", program.World)


def byte_at(world, ptr, i):
    # valid_bytes requires a base pointer. The index fits in the offset.
    address = smt.Concat(smt.Extract(63, 56, ptr), smt.ZeroExt(24, i))
    return smt.ZeroExt(24, program.World.bytes(world)[address])


# The recursive branch strictly decreases the unsigned count.
total = smt.RecFunction(
    f"{program.State}.byte_sum.rec", program.World, p.sort(), n.sort(), n.sort()
)
smt.RecAddDefinition(
    total,
    [memory, p, n],
    smt.If(n == 0, 0, total(memory, p, n - 1) + byte_at(memory, p, n - 1)),
)
byte_sum = kd.kernel.define_simple(
    f"{program.State}.byte_sum", [memory, p, n], total(memory, p, n)
)
valid_bytes = kd.kernel.define_simple(
    f"{program.State}.valid_bytes",
    [memory, p, n],
    smt.And(
        smt.Extract(55, 0, p) == 0,
        valid_byte_range(program, memory, p, smt.ZeroExt(32, n)),
    ),
)

sum_two_spec: smt.BoolRef = smt.ForAll(
    [p, n, q, m, memory],
    program.safe_call(
        "sum_two",
        p,
        n,
        q,
        m,
        world=memory,
        requires=valid_bytes(memory, p, n) & valid_bytes(memory, q, m),
        on_return=lambda result, after: (
            result == byte_sum(memory, p, n) + byte_sum(memory, q, m)
        )
        & (after == memory),
    ),
)


if __name__ == "__main__":
    print(kd.pretty_expr(sum_two_spec))
