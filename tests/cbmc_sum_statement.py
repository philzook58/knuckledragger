"""Statement of the two-call byte-sum theorem."""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import Program


def sum_two_statement(
    program: Program,
    buffer_pre: smt.FuncDeclRef,
    entry_state: smt.FuncDeclRef,
    normal_return: smt.FuncDeclRef,
) -> smt.QuantifierRef:
    """Two valid buffers imply safe execution and the expected normal return."""
    p, q = smt.BitVecs("p q", 64)
    n, m = smt.BitVecs("n m", 32)
    world = smt.Const("world", program.World)
    result = smt.BitVec("result", 32)
    final_world = smt.Const("final_world", program.World)
    bv32 = smt.BitVecSort(32)
    prefix_p, prefix_q = (
        smt.Array(name, bv32, bv32) for name in ("prefix_p", "prefix_q")
    )

    entry = entry_state(p, n, q, m, world)
    valid_inputs = smt.And(
        buffer_pre(p, n, prefix_p, world), buffer_pre(q, m, prefix_q, world)
    )
    return_spec = smt.ForAll(
        [result, final_world],
        smt.Implies(
            normal_return(entry, result, final_world),
            smt.And(result == prefix_p[n] + prefix_q[m], final_world == world),
        ),
    )
    return smt.ForAll(
        [p, n, q, m, world, prefix_p, prefix_q],
        smt.Implies(
            valid_inputs,
            smt.And(program.no_bad(entry), program.within_capacity(entry), return_spec),
        ),
    )


def sum_two_entry(program: Program) -> smt.FuncDeclRef:
    p, q = smt.BitVecs("p q", 64)
    n, m = smt.BitVecs("n m", 32)
    world = smt.Const("world", program.World)
    return kd.define(
        f"{program.State}.sum_two.entry",
        [p, n, q, m, world],
        program.entry("sum_two", p, n, q, m, world=world),
    )


def sum_two_normal_return(program: Program) -> smt.FuncDeclRef:
    entry, final = smt.Consts("entry final", program.State)
    value = smt.BitVec("result", 32)
    world = smt.Const("final_world", program.World)
    result = program.functions["sum_two"].result
    assert result is not None
    return kd.define(
        f"{program.State}.sum_two.normal_return",
        [entry, value, world],
        smt.Exists(
            [final],
            smt.And(
                program.reach(entry, final),
                program.returned("sum_two", final),
                smt.Length(program.State.callers(final)) == 0,
                result(program.State.active(final)) == value,
                program.State.world(final) == world,
            ),
        ),
    )


def prefix_step(program: Program, ptr, length, prefix, world, i):
    # The precondition fixes the pointer offset at zero.
    address = smt.Concat(smt.Extract(63, 56, ptr), smt.ZeroExt(24, i))
    byte = program.World.bytes(world)[address]
    return smt.Implies(
        smt.ULT(i, length), prefix[i + 1] == prefix[i] + smt.ZeroExt(24, byte)
    )


def sum_bytes_precondition(program: Program) -> smt.FuncDeclRef:
    """A base pointer to a live buffer and its ghost prefix-sum table."""
    ptr = smt.BitVec("ptr", 64)
    length = smt.BitVec("length", 32)
    world = smt.Const("world", program.World)
    prefix = smt.Array("prefix", smt.BitVecSort(32), smt.BitVecSort(32))
    idx = smt.BitVec("j", 32)
    # This is a read-only borrow of a caller-owned live object.
    obj = smt.Extract(63, 56, ptr)
    return kd.define(
        f"{program.State}.sum_bytes.pre",
        [ptr, length, prefix, world],
        smt.And(
            smt.Extract(55, 0, ptr) == 0,
            smt.UGT(obj, 1),
            smt.BV2Int(obj) < program.World.next_object(world),
            program.World.live(world)[obj],
            smt.ULE(smt.ZeroExt(32, length), program.World.size(world)[obj]),
            *(
                smt.Extract(63, 56, program.globals[name](world)) != obj
                for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            ),
            prefix[0] == 0,
            smt.ForAll([idx], prefix_step(program, ptr, length, prefix, world, idx)),
        ),
    )
