"""Contracts for the AutoCorres byte-copy example."""

from pathlib import Path

import cbmcpy
import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import reflect
from kdrag.contrib.cbmc.memory import valid_byte_range

source = Path(__file__).with_name("memcpy.c")
goto = cbmcpy.initialize_goto_model([str(source)], {"function": "memcpy_int"})
cbmcpy.goto_check_c({"pointer-check": True, "bounds-check": True}, goto)
program = reflect(goto, entries=("memcpy_int", "memcpy_seq"))

dst, src, scratch, size, address, i = smt.BitVecs("dst src scratch size address i", 64)
memory = smt.Const("memory", program.World)
image = program.World.bytes

valid_copy = kd.kernel.define_simple(
    f"{program.State}.valid_copy",
    [memory, dst, src, size],
    smt.Or(
        size == 0,
        smt.And(
            valid_byte_range(program, memory, dst, size),
            valid_byte_range(program, memory, src, size),
            smt.Or(smt.ULE(dst + size, src), smt.ULE(src + size, dst)),
        ),
    ),
)

copied_world = kd.kernel.define_simple(
    f"{program.State}.copied_world",
    [memory, dst, src, size],
    memory.update_field(
        image,
        smt.Lambda(
            [address],
            smt.If(
                smt.ULT(address - dst, size),
                image(memory)[src + (address - dst)],
                image(memory)[address],
            ),
        ),
    ),
)


def int_at(world, address):
    """The four-byte integer image in the reflected little-endian world."""
    return smt.Concat(*(image(world)[address + j] for j in (3, 2, 1, 0)))


memcpy_spec: smt.BoolRef = smt.ForAll(
    [dst, src, size, memory],
    program.safe_call(
        "memcpy",
        dst,
        src,
        size,
        world=memory,
        requires=valid_copy(memory, dst, src, size),
        on_return=lambda result, after: (result == dst)
        & (after == copied_world(memory, dst, src, size)),
    ),
)

memcpy_int_spec: smt.BoolRef = smt.ForAll(
    [dst, src, memory],
    program.safe_call(
        "memcpy_int",
        dst,
        src,
        world=memory,
        requires=valid_copy(memory, dst, src, 4),
        on_return=lambda result, after: (result == dst)
        & (int_at(after, dst) == int_at(memory, src))
        & (after == copied_world(memory, dst, src, 4)),
    ),
)

staged = copied_world(memory, scratch, src, size)
memcpy_seq_spec: smt.BoolRef = smt.ForAll(
    [dst, scratch, src, size, memory],
    program.safe_call(
        "memcpy_seq",
        dst,
        scratch,
        src,
        size,
        world=memory,
        requires=valid_copy(memory, scratch, src, size)
        & valid_copy(memory, dst, scratch, size),
        on_return=lambda result, after: smt.And(
            result == dst,
            after == copied_world(staged, dst, scratch, size),
            smt.ForAll(
                [i],
                smt.Implies(
                    smt.ULT(i, size), image(after)[dst + i] == image(memory)[src + i]
                ),
            ),
        ),
    ),
)


if __name__ == "__main__":
    for name, spec in (
        ("memcpy_spec", memcpy_spec),
        ("memcpy_int_spec", memcpy_int_spec),
        ("memcpy_seq_spec", memcpy_seq_spec),
    ):
        print(name)
        print(kd.pretty_expr(spec))
