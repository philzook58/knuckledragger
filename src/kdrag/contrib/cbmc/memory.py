"""Byte-range facts for the reflected object and offset encoding."""

import kdrag as kd
from kdrag import smt

from . import Program


def valid_byte_range(program: Program, world, pointer, count) -> smt.BoolRef:
    """A range that passes ``goto_check_c``'s pointer checks (cf. ACSL ``\\valid``).

    ``program.in_bounds`` holds, the offset arithmetic cannot overflow, the object
    is known (``object_size`` is defined), and it is neither CBMC's recorded
    dead nor deallocated object.
    """
    obj = program.pointer_object(pointer)
    offset_bits = program.pointer_bits - program.object_bits
    offset = smt.ZeroExt(program.object_bits, program.pointer_offset(pointer))
    limit = 1 << (offset_bits - 1)
    return smt.And(
        # The no-overflow bound comes first: after in_bounds, read_original in
        # examples/cbmc/memcpy_proof.py took 3.3s instead of 1.0s.
        smt.ULE(count, limit - offset),
        program.in_bounds(world, pointer, count),
        smt.BV2Int(obj) < program.World.next_object(world),
        *(
            program.pointer_object(program.globals[name](world)) != obj
            for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            if name in program.globals
        ),
    )


def indexed_byte_access(program: Program) -> kd.Proof:
    """A valid range justifies the one-byte access at any index below its count.

    Instantiate with the world, pointer, count and index. The conclusion
    states that object-preserving pointer addition equals word addition and
    that the byte is ``in_bounds``, as used by reflected loads and stores.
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
                    program.in_bounds(
                        world, moved, smt.BitVecVal(1, program.pointer_bits)
                    ),
                ),
            ),
        ),
        timeout=10000,
    )
