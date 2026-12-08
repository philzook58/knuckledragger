"""Byte-range facts for the reflected object and offset encoding."""

import kdrag as kd
from kdrag import smt

from . import Program


def valid_byte_range(program: Program, world, pointer, count) -> smt.BoolRef:
    """The range lies in a known live object and fits in its signed offset."""
    width = program.pointer_bits
    offset_bits = width - program.object_bits
    obj = smt.Extract(width - 1, offset_bits, pointer)
    offset = smt.ZeroExt(program.object_bits, smt.Extract(offset_bits - 1, 0, pointer))
    limit = 1 << (offset_bits - 1)
    return smt.And(
        smt.UGT(obj, 1),
        smt.BV2Int(obj) < program.World.next_object(world),
        program.World.live(world)[obj],
        smt.ULE(offset, limit),
        smt.ULE(count, limit - offset),
        smt.ULE(offset + count, program.World.size(world)[obj]),
        *(
            smt.Extract(width - 1, offset_bits, program.globals[name](world)) != obj
            for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            if name in program.globals
        ),
    )


def indexed_byte_access(program: Program) -> kd.Proof:
    """Prove that a valid range justifies the byte access at any index below its count.

    Instantiate with the world, pointer, count and index. The conclusion
    includes equality of object-preserving pointer addition with word addition,
    and the bounds used by the reflected load and store.
    """
    world = smt.Const("world", program.World)
    width = program.pointer_bits
    pointer, count, index = smt.BitVecs("pointer count index", width)
    high = width - program.object_bits - 1
    obj = smt.Extract(width - 1, high + 1, pointer)
    offset = smt.Extract(high, 0, pointer) + smt.Extract(high, 0, index)
    return kd.prove(
        smt.ForAll(
            [world, pointer, count, index],
            smt.Implies(
                smt.And(
                    valid_byte_range(program, world, pointer, count),
                    smt.ULT(index, count),
                ),
                smt.And(
                    smt.Concat(obj, offset) == pointer + index,
                    smt.UGT(obj, 1),
                    program.World.live(world)[obj],
                    offset >= 0,
                    smt.ULE(
                        smt.ZeroExt(program.object_bits + 1, offset) + 1,
                        smt.ZeroExt(1, program.World.size(world)[obj]),
                    ),
                ),
            ),
        ),
        timeout=10000,
    )
