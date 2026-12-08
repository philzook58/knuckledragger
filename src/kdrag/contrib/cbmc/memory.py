"""Byte-range facts for the reflected object and offset encoding."""

import kdrag as kd
from kdrag import smt

from . import Program, _valid_range


def valid_byte_range(program: Program, world, pointer, count) -> smt.BoolRef:
    """A range that passes ``goto_check_c``'s pointer checks (cf. ACSL ``\\valid``).

    This is what ``__CPROVER_r_ok(pointer, count)`` means in a C contract.
    """
    memory = {
        n: getattr(program.World, n)(world)
        for n in ("live", "object_size", "next_object")
    }
    dead = [
        program.globals[n](world)
        for n in ("__CPROVER_dead_object", "__CPROVER_deallocated")
        if n in program.globals
    ]
    return _valid_range(memory, dead, pointer, count, program.object_bits)


def indexed_byte_access(program: Program) -> kd.Proof:
    """A valid range justifies the one-byte access at any index below its count.

    Instantiate with the world, pointer, count and index. The conclusion
    states that object-preserving pointer addition equals word addition and
    that the byte satisfies ``r_ok``, as used by reflected loads and stores.
    """
    world = smt.Const("world", program.World)
    pointer, count, index = smt.BitVecs("pointer count index", program.pointer_bits)
    high = program.pointer_bits - program.object_bits - 1
    moved = smt.Concat(
        program.pointer_object(pointer),
        program.pointer_offset(pointer) + smt.Extract(high, 0, index),
    )
    return kd.prove(
        smt.ForAll(
            [world, pointer, count, index],
            smt.Implies(
                smt.And(
                    valid_byte_range(program, world, pointer, count),
                    smt.ULT(index, count),
                ),
                smt.And(
                    moved == pointer + index,
                    program.r_ok(world, moved, smt.BitVecVal(1, program.pointer_bits)),
                ),
            ),
        ),
        timeout=10000,
    )
