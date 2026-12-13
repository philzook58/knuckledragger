"""Contracts for the AutoCorres byte-copy example."""

from pathlib import Path

import cbmcpy
import kdrag as kd
from kdrag.contrib.cbmc import reflect
from kdrag.smt import And, BitVecs, BoolRef, Const, ForAll, Implies, ULT

from examples.cbmc.memcpy_model import copy_definitions, int_at
from examples.cbmc.memcpy_proof import prove_memcpy

source = Path(__file__).with_name("memcpy.c")
goto = cbmcpy.initialize_goto_model([str(source)], {"function": "memcpy_int"})
cbmcpy.goto_check_c({"pointer-check": True, "bounds-check": True}, goto)
program = reflect(goto, entries=("memcpy_int", "memcpy_seq"))

dst, src, scratch, size, i = BitVecs("dst src scratch size i", 64)
world = Const("world", program.World)
image = program.World.heap

valid_copy, copied_world = copy_definitions(program)

memcpy_spec: BoolRef = ForAll(
    [dst, src, size, world],
    program.valid_no_fail(
        "memcpy",
        dst,
        src,
        size,
        world=world,
        requires=valid_copy(world, dst, src, size),
        ensures=lambda return_value, final_world: (return_value == dst)
        & (final_world == copied_world(world, dst, src, size)),
    ),
)

memcpy_int_spec: BoolRef = ForAll(
    [dst, src, world],
    program.valid_no_fail(
        "memcpy_int",
        dst,
        src,
        world=world,
        requires=valid_copy(world, dst, src, 4),
        ensures=lambda return_value, final_world: (return_value == dst)
        & (int_at(program, final_world, dst) == int_at(program, world, src))
        & (final_world == copied_world(world, dst, src, 4)),
    ),
)

staged = copied_world(world, scratch, src, size)
memcpy_seq_spec: BoolRef = ForAll(
    [dst, scratch, src, size, world],
    program.valid_no_fail(
        "memcpy_seq",
        dst,
        scratch,
        src,
        size,
        world=world,
        requires=valid_copy(world, scratch, src, size)
        & valid_copy(world, dst, scratch, size),
        ensures=lambda return_value, final_world: And(
            return_value == dst,
            final_world == copied_world(staged, dst, scratch, size),
            ForAll(
                [i],
                Implies(
                    ULT(i, size), image(final_world)[dst + i] == image(world)[src + i]
                ),
            ),
        ),
    ),
)


specs = {
    "memcpy": memcpy_spec,
    "memcpy_int": memcpy_int_spec,
    "memcpy_seq": memcpy_seq_spec,
}


def main() -> dict[str, kd.Proof]:
    """Prove every copy spec."""
    proofs = prove_memcpy(program, specs, valid_copy, copied_world)
    for name, spec in specs.items():
        assert proofs[name].thm.eq(spec)
    return proofs


if __name__ == "__main__":
    for name, proof in main().items():
        print(f"{name}_spec\n{kd.pretty_expr(proof.thm)}\n")
