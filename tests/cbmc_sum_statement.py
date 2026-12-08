"""Statement of the two-call byte-sum theorem."""

import kdrag as kd
from kdrag import smt
from kdrag.contrib.cbmc import Program
from kdrag.contrib.cbmc.memory import valid_byte_range


def sum_two_statement(
    program: Program, valid_bytes: smt.FuncDeclRef, byte_sum: smt.FuncDeclRef
) -> smt.BoolRef:
    p, q = smt.BitVecs("p q", 64)
    n, m = smt.BitVecs("n m", 32)
    memory = smt.Const("memory", program.World)

    def on_return(result, after):
        return (result == byte_sum(memory, p, n) + byte_sum(memory, q, m)) & (
            after == memory
        )

    return smt.ForAll(
        [p, n, q, m, memory],
        program.safe_call(
            "sum_two",
            p,
            n,
            q,
            m,
            world=memory,
            requires=valid_bytes(memory, p, n) & valid_bytes(memory, q, m),
            on_return=on_return,
        ),
    )


def byte_at(program: Program, memory, ptr, i):
    # valid_bytes requires a base pointer. The index fits in the offset.
    address = smt.Concat(smt.Extract(63, 56, ptr), smt.ZeroExt(24, i))
    return smt.ZeroExt(24, program.World.bytes(memory)[address])


def define_byte_sum(program: Program) -> smt.FuncDeclRef:
    """Sum the first n bytes of the object modulo 2**32."""
    memory = smt.Const("memory", program.World)
    ptr = smt.BitVec("ptr", 64)
    n = smt.BitVec("n", 32)
    count_sort = n.sort()
    name = f"{program.State}.byte_sum"
    total = smt.RecFunction(
        f"{name}.rec", program.World, ptr.sort(), count_sort, count_sort
    )
    args = [memory, ptr, n]
    # The recursive branch strictly decreases the unsigned count.
    smt.RecAddDefinition(
        total,
        args,
        smt.If(
            n == 0, 0, total(memory, ptr, n - 1) + byte_at(program, memory, ptr, n - 1)
        ),
    )
    return kd.kernel.define_simple(name, args, total(*args))


def sum_bytes_precondition(program: Program) -> smt.FuncDeclRef:
    """A base pointer to a live buffer with enough bytes."""
    memory = smt.Const("memory", program.World)
    ptr = smt.BitVec("ptr", 64)
    length = smt.BitVec("length", 32)
    return kd.kernel.define_simple(
        f"{program.State}.valid_bytes",
        [memory, ptr, length],
        smt.And(
            smt.Extract(55, 0, ptr) == 0,
            valid_byte_range(program, memory, ptr, smt.ZeroExt(32, length)),
        ),
    )
