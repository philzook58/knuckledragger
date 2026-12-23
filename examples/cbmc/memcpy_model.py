"""Memory definitions used by the AutoCorres copy contracts."""

import kdrag as kd
from kdrag.contrib.cbmc import Program, WorldRef
from kdrag.contrib.cbmc.memory import valid_byte_range
from kdrag.smt import (
    ULE,
    ULT,
    And,
    BitVecs,
    Concat,
    Const,
    ExprRef,
    FuncDeclRef,
    If,
    Lambda,
    Or,
)


def copy_definitions(program: Program) -> tuple[FuncDeclRef, FuncDeclRef]:
    """``valid_copy(world, dst, src, size)`` and ``copied_world(world, dst, src, size)``."""
    dst, src, size, address = BitVecs("dst src size address", 64)
    world = Const("world", program.World)
    image = program.World.heap
    valid_copy = kd.definitions.define_simple(
        f"{program.State}.valid_copy",
        [world, dst, src, size],
        Or(
            size == 0,
            And(
                valid_byte_range(program, world, dst, size),
                valid_byte_range(program, world, src, size),
                Or(ULE(dst + size, src), ULE(src + size, dst)),
            ),
        ),
    )

    copied_world = kd.definitions.define_simple(
        f"{program.State}.copied_world",
        [world, dst, src, size],
        world.update_field(
            image,
            Lambda(
                [address],
                If(
                    ULT(address - dst, size),
                    image(world)[src + (address - dst)],
                    image(world)[address],
                ),
            ),
        ),
    )
    return valid_copy, copied_world


def int_at(program: Program, world: WorldRef, address: ExprRef) -> ExprRef:
    """The four-byte integer image in the reflected little-endian world."""
    image = program.World.heap(world)
    return Concat(*(image[address + j] for j in (3, 2, 1, 0)))
