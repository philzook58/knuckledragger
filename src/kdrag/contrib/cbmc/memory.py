"""Byte-range facts for the reflected object and offset encoding."""

import kdrag as kd
from kdrag import smt

from . import Program


def pointer_plus(program: Program, pointer, i: int) -> smt.BitVecRef:
    """``pointer + i`` within its object, as reflected loads and stores address bytes."""
    offset_bits = program.pointer_bits - program.object_bits
    return smt.Concat(
        program.pointer_object(pointer),
        program.pointer_offset(pointer) + smt.BitVecVal(i, offset_bits),
    )


def load_bytes(program: Program, world, pointer, n: int) -> smt.BitVecRef:
    """The ``n`` little-endian bytes at ``pointer``, as a reflected load reads them."""
    heap = program.World.heap(world)
    if n > 1 and f"load{n}" in program.memory_ops:
        return program.memory_ops[f"load{n}"](heap, pointer)
    return smt.Concat(
        *(heap[pointer_plus(program, pointer, i)] for i in reversed(range(n)))
    )


_lemmas: dict[tuple, kd.Proof] = {}


def memory_lemmas(program: Program) -> list[kd.Proof]:
    """Facts about the program's defined heap operations.

    For each ``load<m>`` and ``store<n>``: a load reads back what the same
    store wrote, and a load from another object ignores a store or a fresh
    allocation. Also the program's ``alloc`` definition. Pass them in ``by=``; they keep memory steps small. Programs
    with the same pointer layout share the operations, so each lemma is
    proved once.
    """
    ops = program.memory_ops
    heap = smt.Const("heap", program.World.heap.range())
    p, q = smt.Consts("p q", heap.sort().domain())
    obj = program.pointer_object
    loads = {int(n[4:]): f for n, f in ops.items() if n.startswith("load")}
    stores = {int(n[5:]): f for n, f in ops.items() if n.startswith("store")}

    def lemma(key, statement, unfold):
        if key not in _lemmas:
            _lemmas[key] = kd.prove(statement, unfold=unfold)
        return _lemmas[key]

    lemmas = []
    for n, store in stores.items():
        v = smt.BitVec("v", 8 * n)
        if n in loads:
            lemmas.append(
                lemma(
                    ("same", store),
                    smt.ForAll([heap, p, v], loads[n](store(heap, p, v), p) == v),
                    [loads[n], store],
                )
            )
        for load in loads.values():
            lemmas.append(
                lemma(
                    ("other", load, store),
                    smt.ForAll(
                        [heap, p, q, v],
                        smt.Implies(
                            obj(p) != obj(q),
                            load(store(heap, q, v), p) == load(heap, p),
                        ),
                    ),
                    [load, store],
                )
            )
    if "fresh" in ops:
        fresh = ops["fresh"]
        o = smt.Const("obj", program.World.next_object.range())
        contents = smt.Const("contents", heap.sort())
        for load in loads.values():
            lemmas.append(
                lemma(
                    ("fresh", load, fresh),
                    smt.ForAll(
                        [heap, o, contents, p],
                        smt.Implies(
                            obj(p) != o,
                            load(fresh(heap, o, contents), p) == load(heap, p),
                        ),
                    ),
                    [load, fresh],
                )
            )
    if program.alloc is not None:
        lemmas.append(program.alloc.defn)
    return lemmas


def allocated(program: Program, world, pointer) -> smt.BoolRef:
    """The pointer names an object that has already been allocated.

    A pointer argument cannot name a future object in CBMC; state that here.
    """
    return smt.ULT(program.pointer_object(pointer), program.World.next_object(world))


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
        smt.ULT(obj, program.World.next_object(world)),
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
