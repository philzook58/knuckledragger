"""Contract for summing two byte ranges.

The precondition is the ``__CPROVER_requires`` clause in sum_bytes.c.
"""

from pathlib import Path

import cbmcpy
import kdrag as kd
from kdrag.contrib.cbmc import reflect
from kdrag.smt import BitVecs, BoolRef, Const, ForAll

from examples.cbmc.sum_two_model import define_byte_sum
from examples.cbmc.sum_two_proof import prove_sum_two

source = Path(__file__).with_name("sum_bytes.c")
goto = cbmcpy.initialize_goto_model([str(source)], {"function": "example"})
cbmcpy.goto_check_c({"pointer-check": True, "bounds-check": True}, goto)
program = reflect(goto, entries=("sum_two",))

p, q = BitVecs("p q", 64)
n, m = BitVecs("n m", 32)
world = Const("world", program.World)

byte_sum = define_byte_sum(program)

sum_two_spec: BoolRef = ForAll(
    [p, n, q, m, world],
    program.valid_nf(
        "sum_two",
        p,
        n,
        q,
        m,
        world=world,
        ensures=lambda return_value, final_world: (
            return_value == byte_sum(world, p, n) + byte_sum(world, q, m)
        )
        & (final_world == world),
    ),
)


def main() -> kd.Proof:
    pf = prove_sum_two(program, sum_two_spec, byte_sum)
    assert pf.thm.eq(sum_two_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
