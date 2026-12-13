"""Contract for summing two byte ranges."""

from pathlib import Path

import cbmcpy
import kdrag as kd
from kdrag.contrib.cbmc import reflect
from kdrag.smt import BitVecs, BoolRef, Const, ForAll

from examples.cbmc.sum_two_model import sum_definitions
from examples.cbmc.sum_two_proof import prove_sum_two

source = Path(__file__).with_name("sum_bytes.c")
goto = cbmcpy.initialize_goto_model([str(source)], {"function": "example"})
cbmcpy.goto_check_c({"pointer-check": True, "bounds-check": True}, goto)
program = reflect(goto, entries=("sum_two",))

p, q = BitVecs("p q", 64)
n, m = BitVecs("n m", 32)
world = Const("world", program.World)

byte_sum, valid_bytes = sum_definitions(program)

sum_two_spec: BoolRef = ForAll(
    [p, n, q, m, world],
    program.valid_no_fail(
        "sum_two",
        p,
        n,
        q,
        m,
        world=world,
        requires=valid_bytes(world, p, n) & valid_bytes(world, q, m),
        ensures=lambda return_value, final_world: (
            return_value == byte_sum(world, p, n) + byte_sum(world, q, m)
        )
        & (final_world == world),
    ),
)


def main() -> kd.Proof:
    """Prove sum_two's spec."""
    pf = prove_sum_two(program, sum_two_spec, byte_sum, valid_bytes)
    assert pf.thm.eq(sum_two_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
