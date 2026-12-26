"""Byte-range facts for the reflected object and offset encoding."""

from collections.abc import Iterator
from dataclasses import dataclass

import kdrag as kd
from kdrag import smt

from . import Program, WorldRef, _resize


def load_bytes(
    program: Program, world: WorldRef, pointer: smt.ExprRef, n: int
) -> smt.ExprRef:
    """The ``n`` little-endian bytes at ``pointer``, as a reflected load reads them."""
    heap = program.World.heap(world)
    if n > 1 and f"load{n}" in program.memory_ops:
        return program.memory_ops[f"load{n}"](heap, pointer)
    # Byte i is at pointer + i within the object, as reflected loads address it.
    offset_bits = program.pointer_bits - program.object_bits
    obj, offset = program.pointer_object(pointer), program.pointer_offset(pointer)
    data = [
        heap[
            pointer
            if i == 0
            else smt.Concat(obj, offset + smt.BitVecVal(i, offset_bits))
        ]
        for i in reversed(range(n))
    ]
    return data[0] if n == 1 else smt.Concat(*data)


# Lemmas about the shared heap operations, keyed by the operations.
_lemmas: dict[tuple, kd.Proof] = {}


@dataclass(frozen=True)
class MemoryLemmas:
    """Facts about a program's heap operations, keyed by access width in bytes.

    Iterate it to pass every lemma in ``by=``.
    """

    load_store: dict[int, kd.Proof]
    """``n``: a ``load<n>`` reads back what ``store<n>`` wrote at the same pointer."""
    load_store_of_ne: dict[tuple[int, int], kd.Proof]
    """``(m, n)``: a ``store<n>`` to another object leaves a ``load<m>`` unchanged."""
    load_fresh_of_ne: dict[int, kd.Proof]
    """``m``: allocating another object leaves a ``load<m>`` unchanged."""

    def __iter__(self) -> Iterator[kd.Proof]:
        """Every lemma."""
        yield from self.load_store.values()
        yield from self.load_store_of_ne.values()
        yield from self.load_fresh_of_ne.values()


def memory_lemmas(program: Program) -> MemoryLemmas:
    """Facts about the program's defined ``load<n>``, ``store<n>`` and ``fresh``.

    They keep memory steps small. Programs with the same pointer layout
    share the operations, so each lemma is proved once.
    """
    ops = program.memory_ops
    heap = smt.Const("heap", program.World.heap.range())
    p, q = smt.Consts("p q", heap.sort().domain())
    obj = program.pointer_object
    loads = {int(n[4:]): op for n, op in ops.items() if n.startswith("load")}
    stores = {int(n[5:]): op for n, op in ops.items() if n.startswith("store")}

    def lemma(
        key: tuple, statement: smt.BoolRef, unfold: list[smt.FuncDeclRef]
    ) -> kd.Proof:
        """Prove ``statement`` once per ``key``."""
        if key not in _lemmas:
            _lemmas[key] = kd.prove(statement, unfold=unfold)
        return _lemmas[key]

    lemmas = MemoryLemmas({}, {}, {})
    for n, store in stores.items():
        v = smt.BitVec("v", 8 * n)
        if n in loads:
            lemmas.load_store[n] = lemma(
                ("same", store),
                smt.ForAll([heap, p, v], loads[n](store(heap, p, v), p) == v),
                [loads[n], store],
            )
        for m, load in loads.items():
            lemmas.load_store_of_ne[m, n] = lemma(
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
    if "fresh" in ops:
        fresh = ops["fresh"]
        o = smt.Const("obj", program.World.next_object.range())
        contents = smt.Const("contents", heap.sort())
        for m, load in loads.items():
            lemmas.load_fresh_of_ne[m] = lemma(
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
    return lemmas


@dataclass(frozen=True)
class Unchanged:
    """``pred(heap, old, objects)``: ``heap`` is still ``old`` outside of ``objects``.

    ``objects`` is a set of object IDs, the footprint of whatever happened since
    ``old``. The separating conjunction ``P * Q`` would leave z3 to find such a set,
    which it does not. Iterate it to pass every lemma in ``by=``.
    """

    pred: smt.FuncDeclRef
    refl: kd.Proof
    """Nothing happened yet."""
    more: kd.Proof
    """It also holds for more objects."""
    store: list[kd.Proof]
    """A store into one of ``objects`` keeps it."""
    load: list[kd.Proof]
    """A load from another object reads the same as before."""

    def __iter__(self) -> Iterator[kd.Proof]:
        """Every lemma."""
        yield self.refl
        yield self.more
        yield from self.store
        yield from self.load


_unchanged: dict[tuple, Unchanged] = {}


def unchanged(program: Program) -> Unchanged:
    """:class:`Unchanged` for the program's heap, ``load<n>`` and ``store<n>``."""
    ops = {n: op for n, op in program.memory_ops.items() if n[:4] in ("load", "stor")}
    Heap = program.World.heap.range()
    width = f"{program.pointer_bits}_{program.object_bits}"
    key = (width, Heap, *sorted(ops.items(), key=lambda item: item[0]))
    if key in _unchanged:
        return _unchanged[key]
    heap, old = smt.Consts("heap old", Heap)
    p = smt.Const("p", Heap.domain())
    obj = program.pointer_object(p)
    objects = smt.Const("objects", smt.SetSort(obj.sort()))
    pred = kd.define(
        f"cbmc.memory{width}.unchanged",
        [heap, old, objects],
        smt.ForAll([p], smt.Or(objects[obj], heap[p] == old[p]), patterns=[heap[p]]),
    )
    before = pred(heap, old, objects)
    unfold = [pred, *ops.values()]
    refl = kd.prove(
        smt.ForAll(
            [heap, objects],
            pred(heap, heap, objects),
            patterns=[pred(heap, heap, objects)],
        ),
        unfold=unfold,
    )
    larger = smt.Const("larger", objects.sort())
    more = kd.prove(
        smt.ForAll(
            [heap, old, objects, larger],
            smt.Implies(
                smt.And(before, smt.IsSubset(objects, larger)), pred(heap, old, larger)
            ),
            patterns=[smt.MultiPattern(before, pred(heap, old, larger))],
        ),
        unfold=unfold,
    )
    store, load = [], []
    for name, op in [("store", smt.Store), ("load", smt.Select), *ops.items()]:
        if name.startswith("store"):
            Value = Heap.range() if op is smt.Store else op.domain(2)
            v = smt.Const("v", Value)
            after = pred(op(heap, p, v), old, objects)
            lemma = smt.ForAll(
                [heap, old, objects, p, v],
                smt.Implies(smt.And(before, objects[obj]), after),
                patterns=[after],
            )
            store.append(kd.prove(lemma, unfold=unfold))
        else:
            lemma = smt.ForAll(
                [heap, old, objects, p],
                smt.Implies(
                    smt.And(before, smt.Not(objects[obj])), op(heap, p) == op(old, p)
                ),
                patterns=[smt.MultiPattern(before, op(heap, p))],
            )
            load.append(kd.prove(lemma, unfold=unfold))
    _unchanged[key] = Unchanged(pred, refl, more, store, load)
    return _unchanged[key]


def allocated(program: Program, world: WorldRef, pointer: smt.ExprRef) -> smt.BoolRef:
    """The pointer names an object that has already been allocated.

    A pointer argument cannot name a future object in CBMC; state that here.
    """
    return smt.ULT(program.pointer_object(pointer), program.World.next_object(world))


def null_or_valid(
    program: Program, world: WorldRef, pointer: smt.ExprRef
) -> smt.BoolRef:
    """NULL, or a pointer into an object that is not dead or freed.

    What ``pointer-primitive-check`` asserts of a pointer passed to a
    primitive such as ``__CPROVER_rw_ok``: not invalid, dead or freed, its
    offset at most the object's size, and no integer address.
    """
    obj, offset = program.pointer_object(pointer), program.pointer_offset(pointer)
    size = program.World.object_size(world)[obj]
    width = program.pointer_bits + 1
    return smt.Or(
        smt.Eq(pointer, smt.BitVecVal(0, program.pointer_bits)),
        smt.And(
            obj != 0,
            obj != 1,
            # CBMC's records of the last dead and freed objects, where used.
            *(
                obj != program.pointer_object(program.globals[name](world))
                for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
                if name in program.globals
            ),
            smt.ULE(_resize(offset, width), _resize(size, width)),
        ),
    )


def _in_bounds(
    program: Program, world: WorldRef, pointer: smt.ExprRef, size: smt.ExprRef
) -> smt.BoolRef:
    """The bytes lie in a live object, within its ``object_size``."""
    obj, offset = program.pointer_object(pointer), program.pointer_offset(pointer)
    width = program.pointer_bits + 1
    return smt.And(
        smt.UGT(obj, 1),
        program.World.live(world)[obj],
        offset >= 0,
        smt.ULE(
            _resize(offset, width) + _resize(size, width),
            _resize(program.World.object_size(world)[obj], width),
        ),
    )


def valid_byte_range(
    program: Program,
    world: WorldRef,
    pointer: smt.ExprRef,
    count: smt.ExprRef,
) -> smt.BoolRef:
    """A range that passes ``goto_check_c``'s pointer checks (cf. ACSL ``\\valid``).

    The bytes lie in a live object, the offset arithmetic cannot overflow, the object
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
        _in_bounds(program, world, pointer, count),
        smt.ULT(obj, program.World.next_object(world)),
        *(
            program.pointer_object(program.globals[name](world)) != obj
            for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
            if name in program.globals
        ),
    )


_access: dict[smt.FuncDeclRef, kd.Proof] = {}  # per program, keyed by its step


def indexed_byte_access(program: Program) -> kd.Proof:
    """In a valid range, byte ``index`` of ``pointer`` is at ``pointer + index``.

    Instantiate with the world, pointer, count and index. Reflected loads
    address bytes within the object (``pointer_offset_add`` / ``pointer_plus``);
    this proves the offset stays in range (does not overflow the offset field)
    and equates the moved pointer with ordinary word addition ``pointer + index``.
    """
    if program.step in _access:
        return _access[program.step]
    world = smt.Const("world", program.World)
    pointer, count, index = smt.BitVecs("pointer count index", program.pointer_bits)
    offset_bits = program.pointer_bits - program.object_bits
    off = program.pointer_offset(pointer)
    moved_off = off + smt.Extract(offset_bits - 1, 0, index)
    moved = smt.Concat(program.pointer_object(pointer), moved_off)
    _access[program.step] = kd.prove(
        smt.ForAll(
            [world, pointer, count, index],
            smt.Implies(
                smt.And(
                    valid_byte_range(program, world, pointer, count),
                    smt.ULT(index, count),
                ),
                smt.And(
                    program.pointer_object(index) == 0,
                    smt.ULE(off, moved_off),
                    moved == pointer + index,
                ),
            ),
        ),
        timeout=10000,
    )
    return _access[program.step]


_bound: dict[smt.FuncDeclRef, kd.Proof] = {}


def indexed_byte_bound(program: Program) -> kd.Proof:
    """In a valid range, byte ``index`` of ``pointer`` is inside its object.

    Instantiate with the world, pointer, count and index. The conclusion gives
    the offset non-overflow facts for ``pointer_offset_add``, the object
    validity facts, and the offset bound that CBMC's pointer checks need.
    """
    if program.step in _bound:
        return _bound[program.step]
    world = smt.Const("world", program.World)
    pointer, count, index = smt.BitVecs("pointer count index", program.pointer_bits)
    offset_bits = program.pointer_bits - program.object_bits
    obj = program.pointer_object(pointer)
    off = program.pointer_offset(pointer)
    offset = off + smt.Extract(offset_bits - 1, 0, index)
    size = program.World.object_size(world)[obj]
    _bound[program.step] = kd.prove(
        smt.ForAll(
            [world, pointer, count, index],
            smt.Implies(
                smt.And(
                    valid_byte_range(program, world, pointer, count),
                    smt.ULT(index, count),
                ),
                smt.And(
                    program.pointer_object(index) == 0,
                    smt.ULE(off, offset),
                    smt.UGT(obj, 1),
                    program.World.live(world)[obj],
                    smt.ULT(obj, program.World.next_object(world)),
                    *(
                        program.pointer_object(program.globals[name](world)) != obj
                        for name in ("__CPROVER_dead_object", "__CPROVER_deallocated")
                        if name in program.globals
                    ),
                    smt.ULT(smt.ZeroExt(program.object_bits, offset), size),
                ),
            ),
        ),
        timeout=10000,
    )
    return _bound[program.step]
