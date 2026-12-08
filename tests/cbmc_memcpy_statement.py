"""Contracts for the AutoCorres byte-copy example and its typed wrapper."""

import kdrag as kd
from kdrag import smt


def memcpy_statement(program, requires, copied_world):
    dst, src = smt.BitVecs("dst src", 64)
    size = smt.BitVec("size", 64)
    memory = smt.Const("memory", program.World)
    return smt.ForAll(
        [dst, src, size, memory],
        program.safe_call(
            "memcpy",
            dst,
            src,
            size,
            world=memory,
            requires=requires(memory, dst, src, size),
            on_return=lambda result, after: (result == dst)
            & (after == copied_world(memory, dst, src, size)),
        ),
    )


def memcpy_int_statement(program, requires, copied_world):
    dst, src = smt.BitVecs("dst src", 64)
    memory = smt.Const("memory", program.World)
    return smt.ForAll(
        [dst, src, memory],
        program.safe_call(
            "memcpy_int",
            dst,
            src,
            world=memory,
            requires=requires(memory, dst, src, 4),
            on_return=lambda result, after: (result == dst)
            & (int_at(program, after, dst) == int_at(program, memory, src))
            & (after == copied_world(memory, dst, src, 4)),
        ),
    )


def int_at(program, memory, address):
    """The four-byte integer image in the reflected little-endian world."""
    image = program.World.bytes(memory)
    return smt.Concat(*(image[address + i] for i in (3, 2, 1, 0)))


def copy_definitions(program):
    memory = smt.Const("memory", program.World)
    dst, src, size, address = smt.BitVecs("dst src size address", 64)
    image = program.World.bytes(memory)

    def valid_range(ptr):
        obj = smt.Extract(63, 56, ptr)
        offset = smt.ZeroExt(8, smt.Extract(55, 0, ptr))
        return smt.And(
            smt.UGT(obj, 1),
            smt.BV2Int(obj) < program.World.next_object(memory),
            program.World.live(memory)[obj],
            smt.ULE(offset, 1 << 55),
            smt.ULE(size, (1 << 55) - offset),
            smt.ULE(offset + size, program.World.size(memory)[obj]),
            *(
                smt.Extract(63, 56, program.globals[name](memory)) != obj
                for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            ),
        )

    parameters = [memory, dst, src, size]
    requires = kd.kernel.define_simple(
        f"{program.State}.copy_pre",
        parameters,
        smt.Or(
            size == 0,
            smt.And(
                valid_range(dst),
                valid_range(src),
                smt.Or(smt.ULE(dst + size, src), smt.ULE(src + size, dst)),
            ),
        ),
    )
    copied_bytes = smt.Lambda(
        [address],
        smt.If(
            smt.ULT(address - dst, size), image[src + (address - dst)], image[address]
        ),
    )
    copied_world = kd.kernel.define_simple(
        f"{program.State}.copy_bytes",
        parameters,
        memory.update_field(program.World.bytes, copied_bytes),
    )
    return requires, copied_world
