"""Contracts for the AutoCorres byte-copy example."""

from argparse import ArgumentParser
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
image = program.World.bytes

valid_copy, copied_world = copy_definitions(program)

memcpy_spec: BoolRef = ForAll(
    [dst, src, size, world],
    program.safe_call(
        "memcpy",
        dst,
        src,
        size,
        world=world,
        requires=valid_copy(world, dst, src, size),
        on_return=lambda result, final_world: (result == dst)
        & (final_world == copied_world(world, dst, src, size)),
    ),
)

memcpy_int_spec: BoolRef = ForAll(
    [dst, src, world],
    program.safe_call(
        "memcpy_int",
        dst,
        src,
        world=world,
        requires=valid_copy(world, dst, src, 4),
        on_return=lambda result, final_world: (result == dst)
        & (int_at(program, final_world, dst) == int_at(program, world, src))
        & (final_world == copied_world(world, dst, src, 4)),
    ),
)

staged = copied_world(world, scratch, src, size)
memcpy_seq_spec: BoolRef = ForAll(
    [dst, scratch, src, size, world],
    program.safe_call(
        "memcpy_seq",
        dst,
        scratch,
        src,
        size,
        world=world,
        requires=valid_copy(world, scratch, src, size)
        & valid_copy(world, dst, scratch, size),
        on_return=lambda result, final_world: And(
            result == dst,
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
    proofs = prove_memcpy(program, specs, valid_copy, copied_world)
    for name, spec in specs.items():
        assert proofs[name].thm.eq(spec)
    return proofs


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the reflected copy theorems.")
    parser.add_argument(
        "--show-spec",
        nargs="?",
        const="all",
        choices=["all", *specs],
        help="print all checked theorems or select one by function name",
    )
    args = parser.parse_args()
    proofs = main()
    print(f"Proved {', '.join(name + '_spec' for name in proofs)} for {source.name}")
    if args.show_spec:
        shown = (
            proofs
            if args.show_spec == "all"
            else {args.show_spec: proofs[args.show_spec]}
        )
        for name, proof in shown.items():
            print(f"\n{name}_spec")
            print(kd.pretty_expr(proof.thm))
