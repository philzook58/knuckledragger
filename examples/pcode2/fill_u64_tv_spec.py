"""Translation validation of fill_u64: gcc -O2's code does what its C source does.

No functional spec: the C function, reflected through CBMC, is the spec. A
call of the binary returns with the memory that some run of the C function
from the same arguments ends with, and that run passes every check CBMC
inserts (bounds, pointers, overflow).

C pointers are machine addresses: CBMC's heap, indexed by
``(object, offset)`` pointers, is the machine's memory (``heap(w0) == mem(s0)``),
for any C world ``w0`` in which the buffer is valid.
"""

import kdrag as kd
from kdrag.contrib.cbmc import goto_model, reflect
from kdrag.contrib.cbmc.memory import valid_byte_range
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, subroutine
from kdrag.smt import (
    And,
    QuantifierRef,
    Const,
    Consts,
    Exists,
    ForAll,
    Int,
    Length,
    SeqSort,
    ULT,
)

from examples.pcode2.fill_u64_spec import p, source

C = reflect(goto_model(source, function="fill_u64"), entries=("fill_u64",))
State, heap = C.State, C.World.heap
mem, RSP = p.mem, p["RSP"]

states = Const("states", SeqSort(State))
j = Int("j")
before, after = Consts("before after", State)
checked_trace = kd.define(
    "fill_u64.checked_trace",
    [states],
    And(
        Length(states) > 0,
        ForAll(
            [j], j >= 0, j + 1 < Length(states), C.step(states[j], 0, states[j + 1])
        ),
    ),
)
checked_run = kd.define(
    "fill_u64.checked_run",
    [before, after],
    Exists(
        [states],
        And(
            checked_trace(states),
            states[0] == before,
            states[Length(states) - 1] == after,
        ),
    ),
)
"""C runs from ``before`` to ``after``, and every step passes its checks (event 0)."""


def c_call(s0, w0):
    """The C call with the binary's arguments, in world ``w0``."""
    a, n, v = arguments(p, s0)[:3]
    return C.entry("fill_u64", a, n, v, world=w0)


def requires(s0, w0):
    a, n, v = arguments(p, s0)[:3]
    return And(
        heap(w0) == mem(s0),  # C's memory is the machine's
        valid_byte_range(C, w0, a, 8 * n),  # the buffer is a valid C object range
        ULT(n, 2**60),  # 8 * n does not overflow
        memory.disjoint(a, 8 * n, RSP(s0), 8),  # nor reach the return address
    )


def ensures(s0, t, w0):
    """Some checked run of the C call returns, with the binary's final memory."""
    c = Const("c", State)
    return Exists(
        [c],
        And(
            checked_run(c_call(s0, w0), c),
            C.returned("fill_u64", c),
            Length(State.call_stack(c)) == 0,
            State.world(c) == w0.update_field(heap, mem(t)),
        ),
    )


w0 = Const("w0", C.World)
fill_u64_tv_spec: QuantifierRef = ForAll(
    [w0],
    subroutine(
        p, "fill_u64", lambda s0: requires(s0, w0), lambda s0, t: ensures(s0, t, w0)
    ),
)
