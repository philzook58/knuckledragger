"""Contract for summing two byte ranges."""

from argparse import ArgumentParser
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
    program.safe_call(
        "sum_two",
        p,
        n,
        q,
        m,
        world=world,
        requires=valid_bytes(world, p, n) & valid_bytes(world, q, m),
        on_return=lambda result, final_world: (
            result == byte_sum(world, p, n) + byte_sum(world, q, m)
        )
        & (final_world == world),
    ),
)


def main() -> kd.Proof:
    pf = prove_sum_two(program, sum_two_spec, byte_sum, valid_bytes)
    assert pf.thm.eq(sum_two_spec)
    return pf


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the reflected sum_two theorem.")
    parser.add_argument(
        "--show-spec", action="store_true", help="print the checked theorem"
    )
    args = parser.parse_args()
    proof = main()
    print(f"Proved sum_two_spec for {source.name}")
    if args.show_spec:
        print(kd.pretty_expr(proof.thm))
