"""Convert GOTO expressions and object memory to SMT terms (cf. ``smt2_convt``)."""

from __future__ import annotations

from functools import reduce
import operator
import re
from typing import TYPE_CHECKING, cast

import kdrag as kd
from kdrag import smt

import cbmcpy as cp

from . import UnsupportedGoto, _resize, _zero
from ._reflect import _name

if TYPE_CHECKING:
    from ._reflect import _Reflector, _SymexState

# Heap operations shared by every program with the same (pointer, object) bits.
_memory_ops: dict[tuple[int, int], dict[str, smt.FuncDeclRef]] = {}


class Lowering:
    """Converts one program's GOTO types, expressions and memory accesses to SMT."""

    def __init__(self, reflector: _Reflector) -> None:
        self.reflector = reflector
        self.scalars = {
            cp.ID_signedbv,
            cp.ID_unsignedbv,
            cp.ID_c_bool,
            cp.ID_bv,
            cp.ID_pointer,
        }
        self.aggregate = {cp.ID_struct, cp.ID_union}
        self.tags = {
            cp.ID_struct_tag: cp.to_struct_tag_type,
            cp.ID_union_tag: cp.to_union_tag_type,
            cp.ID_c_enum_tag: cp.to_c_enum_tag_type,
        }

    def follow(self, typ: cp.typet) -> cp.typet:
        """``t`` with struct, union and enum tags resolved to their definitions."""
        if typ.id() in self.tags:
            typ = self.reflector.ns.follow_tag(self.tags[typ.id()](typ))
        if typ.id() == cp.ID_c_enum:
            typ = cp.to_c_enum_type(typ).underlying_type()
        return typ

    def bits(self, typ: cp.typet) -> int:
        """The width of ``t`` in bits, as CBMC lays it out."""
        if typ.id() == cp.ID_empty:
            return 8  # CBMC's byte-sized void pointer arithmetic
        width = cp.pointer_offset_bits(typ, self.reflector.ns)
        if not width:
            raise UnsupportedGoto(f"no fixed nonempty layout for {typ}")
        return width

    def nbytes(self, typ: cp.typet) -> int:
        """The size of ``t`` in bytes."""
        width = self.bits(typ)
        if width % 8:
            raise UnsupportedGoto(f"non-byte-aligned object {typ}")
        return width // 8

    def sort(self, typ: cp.typet) -> smt.SortRef:
        """The sort of ``t``'s values: bitvectors for scalars and packed aggregates."""
        typ = self.follow(typ)
        ident = typ.id()
        if ident == cp.ID_bool:
            return smt.BoolSort()
        if ident in self.scalars:
            width = typ.get_size_t(cp.ID_width)
            if ident == cp.ID_pointer and width != self.reflector.pointer_bits:
                raise UnsupportedGoto(f"mixed-width pointer {typ}")
            return smt.BitVecSort(width)
        if ident in self.aggregate:
            return smt.BitVecSort(self.bits(typ))
        if ident == cp.ID_array:
            array, _ = self.array(typ, infinite=True)
            return smt.ArraySort(
                self.sort(array.index_type()), self.sort(array.element_type())
            )
        if ident == cp.ID_integer:
            return smt.IntSort()
        if ident == cp.ID_string:
            return smt.BitVecSort(self.bits(typ))
        raise UnsupportedGoto(f"type {typ}")

    def signed(self, typ: cp.typet) -> bool:
        """``t`` is a signed bitvector type."""
        return self.follow(typ).id() == cp.ID_signedbv

    def array(
        self, typ: cp.typet, *, infinite: bool = False
    ) -> tuple[cp.array_typet, int | None]:
        """The array type and its constant size, or None for an infinite array.

        Infinite arrays (such as CBMC's contract bookkeeping maps) are SMT
        arrays; they cannot be laid out in memory.
        """
        array = cp.to_array_type(typ)
        if infinite and array.size().id() == cp.ID_infinity:
            return array, None
        size = cp.numeric_cast(array.size())
        if size is None or size <= 0:
            raise UnsupportedGoto(f"array without a positive constant size: {typ}")
        return array, size

    def array_bound(
        self,
        array: cp.typet,
        index: smt.ExprRef,
        index_typ: cp.typet | None = None,
    ) -> smt.BoolRef:
        """``index`` is within the array type's size (always, for an infinite array)."""
        arr, length = self.array(array, infinite=True)
        if length is None:
            return smt.BoolVal(True)
        if smt.is_int(index):
            return smt.And(index >= 0, index < length)
        assert isinstance(index, smt.BitVecRef)
        signed = self.signed(arr.index_type() if index_typ is None else index_typ)
        width = index.size()
        if signed:
            if length <= 1 << (width - 1):
                return smt.ULT(index, smt.BitVecVal(length, width))
            return cast(smt.BoolRef, index >= 0)
        if length >= 1 << width:
            return smt.BoolVal(True)
        return smt.ULT(index, smt.BitVecVal(length, width))

    def index(
        self,
        typ: cp.typet,
        value: smt.ExprRef,
        value_typ: cp.typet | None = None,
    ) -> smt.ExprRef:
        """``value`` converted to the index sort of array type ``typ``."""
        array, _ = self.array(typ, infinite=True)
        src = array.index_type() if value_typ is None else value_typ
        return self.cast(value, src, array.index_type())

    def member(self, typ: cp.typet, name: str) -> tuple[int, cp.typet]:
        """The bit offset and type of member ``name`` of a struct or union."""
        typ = self.follow(typ)
        for c in cp.to_struct_union_type(typ).components():
            if c.get_name() == name:
                offset = (
                    0
                    if typ.id() == cp.ID_union
                    else cp.member_offset_bits(
                        cp.to_struct_type(typ), name, self.reflector.ns
                    )
                )
                if offset is None:
                    break
                return offset, c.type()
        raise UnsupportedGoto(f"no layout for member {name}")

    def to_bits(self, value: smt.ExprRef, typ: cp.typet) -> smt.ExprRef:
        """The little-endian bit image of a value of type ``t``."""
        typ = self.follow(typ)
        if typ.id() == cp.ID_bool:
            return smt.If(value, smt.BitVecVal(1, 1), smt.BitVecVal(0, 1))
        if typ.id() == cp.ID_array:
            assert isinstance(value, smt.ArrayRef)
            array, size = self.array(typ)
            assert size is not None
            index = self.sort(array.index_type())
            elements = [
                self.to_bits(value[index.cast(i)], array.element_type())
                for i in reversed(range(size))
            ]
            return elements[0] if size == 1 else smt.Concat(*elements)
        return value

    def from_bits(self, value: smt.ExprRef, typ: cp.typet) -> smt.ExprRef:
        """The value of type ``t`` whose bit image is ``value``."""
        typ = self.follow(typ)
        if typ.id() == cp.ID_bool:
            return smt.Distinct(value, 0)
        if typ.id() == cp.ID_array:
            array, size = self.array(typ)
            assert size is not None
            element = array.element_type()
            width = self.bits(element)
            index = self.sort(array.index_type())
            out = _zero(self.sort(typ))
            for i in range(size):
                out = smt.Store(
                    out,
                    index.cast(i),
                    self.from_bits(
                        smt.Extract(width * (i + 1) - 1, width * i, value), element
                    ),
                )
            return out
        return value

    def splice(
        self, original: smt.ExprRef, value: smt.ExprRef, offset: int
    ) -> smt.ExprRef:
        """``original`` with ``value`` written at bit ``offset``."""
        assert isinstance(original, smt.BitVecRef) and isinstance(value, smt.BitVecRef)
        top = offset + value.size()
        pieces = [value]
        if top < original.size():
            pieces.insert(0, smt.Extract(original.size() - 1, top, original))
        if offset:
            pieces.append(smt.Extract(offset - 1, 0, original))
        return pieces[0] if len(pieces) == 1 else smt.Concat(*pieces)

    def cast(self, value: smt.ExprRef, src: cp.typet, dst: cp.typet) -> smt.ExprRef:
        """C's conversion of ``value`` from type ``src`` to ``dst``."""
        target = self.sort(dst)
        dst_followed = self.follow(dst)
        src_followed = self.follow(src)
        if target == smt.BoolSort():
            return value if smt.is_bool(value) else smt.Distinct(value, 0)
        if isinstance(target, smt.BitVecSortRef):
            if smt.is_bool(value) or (
                dst_followed.id() == cp.ID_c_bool and src_followed.id() != cp.ID_c_bool
            ):
                flag = value if smt.is_bool(value) else value != 0
                return smt.If(flag, target.cast(1), target.cast(0))
            if isinstance(value, smt.BitVecRef):
                # Match CBMC's bv_pointers: integer-to-pointer casts zero-extend.
                signed = (
                    False if dst_followed.id() == cp.ID_pointer else self.signed(src)
                )
                return _resize(value, target.size(), signed)
            if smt.is_int(value):
                return smt.Int2BV(value, target.size())
        if target == smt.IntSort():
            if smt.is_int(value):
                return value
            if smt.is_bool(value):
                return smt.If(value, smt.IntVal(1), smt.IntVal(0))
            if isinstance(value, smt.BitVecRef):
                return smt.BV2Int(value, is_signed=self.signed(src))
        if target == value.sort():
            return value
        raise UnsupportedGoto(f"cast from {src} to {dst}")

    def pointer_object(self, pointer: smt.ExprRef) -> smt.ExprRef:
        """The object ID: the high ``object_bits`` of ``pointer``."""
        width = self.reflector.pointer_bits
        return smt.Extract(width - 1, width - self.reflector.object_bits, pointer)

    def pointer_offset(self, pointer: smt.ExprRef) -> smt.ExprRef:
        """The byte offset: the low bits of ``pointer``."""
        return smt.Extract(self.reflector.offset_bits - 1, 0, pointer)

    def pointer_plus(
        self, pointer: smt.ExprRef, amount: int | smt.ExprRef
    ) -> smt.ExprRef:
        """``pointer`` moved by ``amount`` bytes within its object."""
        if isinstance(amount, int) and amount == 0:
            return pointer
        width = self.reflector.offset_bits
        off = (
            smt.BitVecVal(amount, width)
            if isinstance(amount, int)
            else _resize(amount, width)
        )
        return smt.Concat(
            self.pointer_object(pointer), self.pointer_offset(pointer) + off
        )

    def _invalid_oob_pointer(self) -> smt.ExprRef:
        """An invalid pointer with maximal offset, failing bounds and validity checks."""
        offset_bits = self.reflector.offset_bits
        max_off = (1 << offset_bits) - 1
        return smt.BitVecVal((1 << offset_bits) | max_off, self.reflector.pointer_bits)

    def pointer_offset_add(
        self,
        pointer: smt.ExprRef,
        terms: list[tuple[smt.ExprRef, bool]],
        scale: int,
        *,
        subtract: bool = False,
    ) -> smt.ExprRef:
        """Move ``pointer`` by ``sum(v * scale)`` bytes without wrapping ``offset_bits``.

        If the exact byte offset leaves ``[0, 2^offset_bits - 1]`` (negative or
        overflowing the offset field), return an invalid out-of-bounds pointer so
        pointer-arithmetic and dereference checks fail instead of wrapping into
        bounds.
        """
        offset_bits = self.reflector.offset_bits
        max_off = (1 << offset_bits) - 1
        if not terms:
            return pointer
        off = self.pointer_offset(pointer)
        if len(terms) == 1 and smt.is_int(terms[0][0]):
            base = smt.BV2Int(off, is_signed=False)
            delta = terms[0][0] * scale
            new_off = base - delta if subtract else base + delta
            moved = smt.Concat(
                self.pointer_object(pointer), smt.Int2BV(new_off, offset_bits)
            )
            return smt.If(
                smt.And(new_off >= 0, new_off <= max_off),
                moved,
                self._invalid_oob_pointer(),
            )
        bv_terms = []
        for v, is_signed in terms:
            if not isinstance(v, smt.BitVecRef):
                raise UnsupportedGoto(f"non-bitvector pointer offset {v}")
            bv_terms.append((v, is_signed))
        # Fast path for single byte offset (e.g. char *p + (ptrdiff_t)i):
        # avoids widening adders and keeps the moved term syntactically matching
        # `pointer_plus` (used by `memory.indexed_byte_access`).
        if len(bv_terms) == 1 and scale == 1:
            v, is_signed = bv_terms[0]
            v_low = _resize(v, offset_bits, is_signed)
            moved_off = off - v_low if subtract else off + v_low
            moved = smt.Concat(self.pointer_object(pointer), moved_off)
            pos_no_wrap = smt.UGE(off, v_low) if subtract else smt.ULE(off, moved_off)
            if not is_signed:
                if v.size() > offset_bits:
                    in_range = smt.And(
                        smt.Extract(v.size() - 1, offset_bits, v) == 0, pos_no_wrap
                    )
                else:
                    in_range = pos_no_wrap
            else:
                neg_no_wrap = (
                    smt.UGT(moved_off, off) if subtract else smt.ULT(moved_off, off)
                )
                if v.size() > offset_bits:
                    high = smt.Extract(v.size() - 1, offset_bits, v)
                    in_range = smt.Or(
                        smt.And(high == 0, pos_no_wrap),
                        smt.And(
                            high == smt.BitVecVal(-1, v.size() - offset_bits),
                            neg_no_wrap,
                        ),
                    )
                else:
                    in_range = smt.If(v >= 0, pos_no_wrap, neg_no_wrap)
            return smt.If(in_range, moved, self._invalid_oob_pointer())
        delta_low = sum(
            _resize(v, offset_bits, is_signed) * scale for v, is_signed in bv_terms
        )
        moved = self.pointer_plus(pointer, -delta_low if subtract else delta_low)
        max_v = max(v.size() for v, _ in bv_terms)
        wide = (
            max(
                max_v + 1 + scale.bit_length() + len(bv_terms).bit_length(),
                offset_bits + 1,
            )
            + 1
        )
        base = smt.ZeroExt(wide - offset_bits, off)
        delta = sum(_resize(v, wide, is_signed) * scale for v, is_signed in bv_terms)
        new_off = base - delta if subtract else base + delta
        return smt.If(
            smt.ULE(new_off, smt.BitVecVal(max_off, wide)),
            moved,
            self._invalid_oob_pointer(),
        )

    def allocate(
        self,
        symex: _SymexState,
        size: int | smt.ExprRef,
        *,
        dynamic: bool,
        zero: smt.ExprRef | bool = False,
    ) -> smt.ExprRef:
        """Allocate a fresh object of ``size`` bytes in ``st``; return its address."""
        reflector = self.reflector
        obj = symex.memory["next_object"]
        # IDs 0 and 1 are NULL and invalid; wrapping around to them means the
        # IDs ran out.
        symex.capacity_guards.append(
            (
                smt.And(smt.UGE(obj, 2), smt.Not(symex.memory["live"][obj])),
                list(symex.checks),
            )
        )
        heap = symex.memory["heap"]
        contents = symex.nondet(heap.sort(), "object_bytes")
        if zero is not False and not smt.is_false(zero):
            contents = smt.If(zero, smt.K(reflector.ptr, smt.BitVecVal(0, 8)), contents)
        size = size if isinstance(size, smt.ExprRef) else reflector.ptr.cast(size)
        symex.rebase(self.alloc()(symex.world(), size, smt.BoolVal(dynamic), contents))
        address = smt.Concat(obj, smt.BitVecVal(0, reflector.offset_bits))
        return address

    def alloc(self) -> smt.FuncDeclRef:
        """``alloc(world, size, dynamic, contents)``: the world with a new object.

        The object takes the next ID with the given size and bytes; every
        other object and global is unchanged.
        """
        reflector = self.reflector
        if "alloc" not in reflector.memory_ops:
            fields = reflector.memory_fields
            world = smt.Const("world", reflector.World)
            size = smt.Const("size", reflector.ptr)
            dynamic = smt.Bool("dynamic")
            contents = smt.Const("contents", fields["heap"].range())
            o = fields["next_object"](world)
            body = world
            for name, value in (
                ("heap", self.memory_op("fresh")(fields["heap"](world), o, contents)),
                ("object_size", smt.Store(fields["object_size"](world), o, size)),
                ("live", smt.Store(fields["live"](world), o, True)),
                ("dynamic", smt.Store(fields["dynamic"](world), o, dynamic)),
                ("next_object", o + 1),
            ):
                body = body.update_field(fields[name], value)
            alloc = reflector.define("alloc", [world, size, dynamic, contents], body)
            reflector.memory_ops["alloc"] = alloc
        return reflector.memory_ops["alloc"]

    def memory_op(self, name: str) -> smt.FuncDeclRef:
        """The defined heap operation ``load<n>``, ``store<n>`` or ``fresh``.

        Multi-byte accesses and allocations are definitions, so that block
        equations stay small and proofs can use ``memory.memory_lemmas``.
        They depend only on the pointer layout, so programs with the same
        layout share them, and their lemmas.
        """
        reflector = self.reflector
        layout = (reflector.pointer_bits, reflector.object_bits)
        shared = _memory_ops.setdefault(layout, {})
        if name not in shared:
            shared[name] = self._define_memory_op(name, "cbmc.memory%d_%d" % layout)
        reflector.memory_ops[name] = shared[name]
        return shared[name]

    def _define_memory_op(self, name: str, prefix: str) -> smt.FuncDeclRef:
        """Define the heap operation ``name`` (see ``memory_op``) under ``prefix``."""
        reflector = self.reflector
        heap = smt.Const("heap", smt.ArraySort(reflector.ptr, smt.BitVecSort(8)))
        p = smt.Const("p", reflector.ptr)
        if name == "fresh":
            obj, contents = (
                smt.Const("obj", reflector.obj),
                smt.Const("contents", heap.sort()),
            )
            a = smt.Const("a", reflector.ptr)
            body = smt.Lambda(
                [a], smt.If(self.pointer_object(a) == obj, contents[a], heap[a])
            )
            return kd.define(f"{prefix}.fresh", [heap, obj, contents], body)
        elif name.startswith("load"):
            n = int(name[4:])  # n > 1: single bytes are plain selects
            if n > 1 << reflector.offset_bits:
                raise UnsupportedGoto(
                    f"load of {n} bytes exceeds offset width {reflector.offset_bits}"
                )
            body = smt.Concat(
                *(heap[self.pointer_plus(p, i)] for i in reversed(range(n)))
            )
            return kd.define(f"{prefix}.{name}", [heap, p], body)
        else:
            n = int(name[5:])
            if n > 1 << reflector.offset_bits:
                raise UnsupportedGoto(
                    f"store of {n} bytes exceeds offset width {reflector.offset_bits}"
                )
            v = smt.BitVec("v", 8 * n)
            body = heap
            for i in range(n):
                body = smt.Store(
                    body, self.pointer_plus(p, i), smt.Extract(8 * i + 7, 8 * i, v)
                )
            return kd.define(f"{prefix}.{name}", [heap, p, v], body)

    def load(
        self, symex: _SymexState, address: smt.ExprRef, typ: cp.typet
    ) -> smt.ExprRef:
        """Read a value of type ``typ`` at ``address``."""
        size = self.nbytes(typ)
        heap = symex.memory["heap"]
        if size == 1:
            image = heap[self.pointer_plus(address, 0)]
        else:
            image = self.memory_op(f"load{size}")(heap, address)
        # As in CBMC, an access does not depend on whether it is valid; the
        # assertions goto_check_c adds before it say that.
        return self.from_bits(image, typ)

    def store(
        self,
        symex: _SymexState,
        address: smt.ExprRef,
        value: smt.ExprRef,
        typ: cp.typet,
    ) -> None:
        """Write a value of type ``typ`` at ``address``."""
        size = self.nbytes(typ)
        image = self.to_bits(value, typ)
        assert isinstance(image, smt.BitVecRef)
        if image.size() != size * 8:
            raise UnsupportedGoto(f"layout size differs from bit image of {typ}")
        heap = symex.memory["heap"]
        if size == 1:
            symex.memory["heap"] = smt.Store(heap, self.pointer_plus(address, 0), image)
        else:
            symex.memory["heap"] = self.memory_op(f"store{size}")(heap, address, image)

    def in_memory(self, symex: _SymexState, expr: cp.exprt) -> bool:
        """``expr`` is an lvalue in memory: address-taken, static, or dereferenced."""
        op = expr.id()
        if op == cp.ID_symbol:
            name = cp.to_symbol_expr(expr).identifier()
            if name in symex.bound:
                return False
            return name in symex.addresses or name in self.reflector.static
        if op in (cp.ID_index, cp.ID_member):
            return self.in_memory(symex, expr.operands()[0])
        return op == cp.ID_dereference

    def address(self, symex: _SymexState, expr: cp.exprt) -> smt.ExprRef:
        """The address of the in-memory lvalue ``expr``."""
        op, args = expr.id(), expr.operands()
        if op == cp.ID_symbol:
            name = cp.to_symbol_expr(expr).identifier()
            if name in symex.addresses:
                return symex.addresses[name]
            if name in self.reflector.static:
                return self.reflector.static[name]
        if op == cp.ID_dereference:
            return self.convert(symex, args[0])
        if op == cp.ID_index:
            index = self.convert(symex, args[1])
            return self.pointer_offset_add(
                self.address(symex, args[0]),
                [(index, self.signed(args[1].type()))],
                self.nbytes(expr.type()),
            )
        if op == cp.ID_member:
            field = cp.to_member_expr(expr).get_component_name()
            bit, _ = self.member(args[0].type(), field)
            if bit % 8:
                raise UnsupportedGoto(f"address of non-byte-aligned member {field}")
            return self.pointer_plus(self.address(symex, args[0]), bit // 8)
        raise UnsupportedGoto(f"address of {expr}")

    def convert(self, symex: _SymexState, expr: cp.exprt) -> smt.ExprRef:
        """The value of ``expr`` in symbolic state ``st``."""
        reflector = self.reflector
        op, typ, args = expr.id(), expr.type(), expr.operands()
        if self.in_memory(symex, expr):
            return self.load(symex, self.address(symex, expr), typ)
        match op:
            case cp.ID_symbol:
                name = cp.to_symbol_expr(expr).identifier()
                if name in symex.bound:
                    return symex.bound[name]
                if name in symex.values:
                    return symex.values[name]
                if name in symex.globals:
                    return symex.globals[name]
                raise UnsupportedGoto(f"unresolved symbol {name}")
            case cp.ID_constant:
                value = cp.to_constant_expr(expr).get_value()
                sort = self.sort(typ)
                if sort == smt.BoolSort():
                    return smt.BoolVal(value == cp.ID_true)
                if typ.id() == cp.ID_pointer and value == cp.ID_NULL:
                    return reflector.ptr.cast(0)
                if self.follow(typ).id() == cp.ID_string:
                    string_id = reflector.string_ids.setdefault(
                        value, len(reflector.string_ids) + 1
                    )
                    return sort.cast(string_id)
                number = cp.numeric_cast(expr)
                if (
                    number is None
                    and isinstance(sort, smt.BitVecSortRef)
                    and re.fullmatch(r"[0-9a-fA-F]+", value)
                ):
                    number = cp.bvrep2integer(value, sort.size(), self.signed(typ))
                if number is None:
                    raise UnsupportedGoto(f"constant {expr}")
                return sort.cast(number)
            case cp.ID_nondet_symbol:
                return symex.nondet(self.sort(typ), "nondet")
            case cp.ID_side_effect:
                kind = cp.to_side_effect_expr(expr).get_statement()
                if kind == cp.ID_nondet:
                    return symex.nondet(self.sort(typ), "nondet")
                raise UnsupportedGoto(f"side effect {kind}")
            case cp.ID_address_of:
                return self.address(symex, args[0])
            case cp.ID_member:
                bit, target = self.member(
                    args[0].type(), cp.to_member_expr(expr).get_component_name()
                )
                packed = self.convert(symex, args[0])
                return self.from_bits(
                    smt.Extract(bit + self.bits(target) - 1, bit, packed), target
                )
            case cp.ID_typecast:
                return self.cast(self.convert(symex, args[0]), args[0].type(), typ)
            case cp.ID_prophecy_r_ok | cp.ID_prophecy_w_ok | cp.ID_prophecy_rw_ok:
                # CBMC's own meaning: not null, invalid, dead or deallocated,
                # and within the object's bounds.
                lowered = cp.to_prophecy_r_or_w_ok_expr(expr).lower(reflector.ns)
                return self.convert(symex, lowered)
            case cp.ID_forall | cp.ID_exists:
                bound, body = args
                names = [cp.to_symbol_expr(v).identifier() for v in bound.operands()]
                vs = [
                    smt.FreshConst(
                        self.sort(v.type()), prefix=_name(n.rsplit("::", 1)[-1])
                    )
                    for n, v in zip(names, bound.operands())
                ]
                saved = {n: symex.bound[n] for n in names if n in symex.bound}
                symex.bound.update(zip(names, vs))
                symex.quantifier_vars.extend(vs)
                try:
                    result = self.convert(symex, body)
                finally:
                    del symex.quantifier_vars[-len(vs) :]
                    for n in names:
                        if n in saved:
                            symex.bound[n] = saved[n]
                        else:
                            del symex.bound[n]
                quantifier = smt.ForAll if op == cp.ID_forall else smt.Exists
                return quantifier(vs, result)
        values = [self.convert(symex, arg) for arg in args]
        signed = bool(args) and self.signed(args[0].type())
        if op in (cp.ID_plus, cp.ID_minus) and any(
            arg.type().id() == cp.ID_pointer for arg in args
        ):
            return self.pointer_arithmetic(symex, expr, values)
        match op:
            case cp.ID_if:
                return smt.If(*values)
            case (
                cp.ID_plus
                | cp.ID_minus
                | cp.ID_mult
                | cp.ID_bitand
                | cp.ID_bitor
                | cp.ID_bitxor
            ):
                operations = {
                    cp.ID_plus: operator.add,
                    cp.ID_minus: operator.sub,
                    cp.ID_mult: operator.mul,
                    cp.ID_bitand: operator.and_,
                    cp.ID_bitor: operator.or_,
                    cp.ID_bitxor: operator.xor,
                }
                return reduce(operations[op], values)
            case cp.ID_unary_minus:
                return -values[0]
            case cp.ID_bitnot:
                return ~values[0]
            case cp.ID_div | cp.ID_mod:
                a, d = values
                if smt.is_int(a):
                    raise UnsupportedGoto("unbounded integer division or remainder")
                if op == cp.ID_div:
                    result = a / d if signed else smt.UDiv(a, d)
                else:
                    result = smt.SRem(a, d) if signed else smt.URem(a, d)
                return smt.If(
                    d == 0, symex.nondet(self.sort(typ), "zero_divisor"), result
                )
            case cp.ID_shl | cp.ID_lshr | cp.ID_ashr:
                a, amount = values
                assert isinstance(a, smt.BitVecRef) and isinstance(
                    amount, smt.BitVecRef
                )
                width = a.size()
                distance = _resize(amount, width)
                if amount.size() > width:
                    distance = smt.If(
                        smt.ULT(amount, width), distance, a.sort().cast(width)
                    )
                if op == cp.ID_shl:
                    return a << distance
                return smt.LShR(a, distance) if op == cp.ID_lshr else a >> distance
            case cp.ID_lt | cp.ID_le | cp.ID_gt | cp.ID_ge:
                a, d = values
                if args[0].type().id() == cp.ID_pointer:
                    func = {
                        cp.ID_lt: smt.ULT,
                        cp.ID_le: smt.ULE,
                        cp.ID_gt: smt.UGT,
                        cp.ID_ge: smt.UGE,
                    }[op]
                    return smt.And(
                        self.pointer_object(a) == self.pointer_object(d),
                        func(self.pointer_offset(a), self.pointer_offset(d)),
                    )
                if signed or smt.is_int(a):
                    func = {
                        cp.ID_lt: operator.lt,
                        cp.ID_le: operator.le,
                        cp.ID_gt: operator.gt,
                        cp.ID_ge: operator.ge,
                    }[op]
                else:
                    func = {
                        cp.ID_lt: smt.ULT,
                        cp.ID_le: smt.ULE,
                        cp.ID_gt: smt.UGT,
                        cp.ID_ge: smt.UGE,
                    }[op]
                return func(a, d)
            case cp.ID_equal | cp.ID_notequal:
                if args[0].type().id() == cp.ID_array:
                    _, length = self.array(args[0].type(), infinite=True)
                    if length is not None:
                        values = [
                            self.to_bits(v, a.type()) for a, v in zip(args, values)
                        ]
                equal = smt.Eq(values[0], values[1])
                return equal if op == cp.ID_equal else smt.Not(equal)
            case cp.ID_not:
                return smt.Not(values[0])
            case cp.ID_and:
                return smt.And(*values)
            case cp.ID_or:
                return smt.Or(*values)
            case cp.ID_xor:
                return reduce(smt.Xor, values)
            case cp.ID_implies:
                return smt.Implies(*values)
            case cp.ID_index:
                arr, raw_index = values
                assert isinstance(arr, smt.ArrayRef)
                bound = self.array_bound(args[0].type(), raw_index, args[1].type())
                index = self.index(args[0].type(), raw_index, args[1].type())
                return smt.If(
                    bound,
                    arr[index],
                    symex.nondet(self.sort(typ), "array_oob"),
                )
            case cp.ID_array | cp.ID_array_of | cp.ID_string_constant:
                return self.array_value(expr, values)
            case cp.ID_struct:
                fields = [
                    self.to_bits(v, a.type())
                    for a, v in reversed(list(zip(args, values)))
                ]
                packed = fields[0] if len(fields) == 1 else smt.Concat(*fields)
                assert isinstance(packed, smt.BitVecRef)
                if packed.size() != self.bits(typ):
                    raise UnsupportedGoto(f"packed field sizes do not match {typ}")
                return packed
            case cp.ID_union:
                bit, target = self.member(typ, expr.get(cp.ID_component_name))
                return self.splice(
                    symex.nondet(self.sort(typ), "union_padding"),
                    self.to_bits(values[0], target),
                    bit,
                )
            case cp.ID_with:
                if typ.id() != cp.ID_array or len(values) != 3:
                    raise UnsupportedGoto(f"aggregate update {expr}")
                return self.update_array(typ, *values, args[1].type())
            case (
                cp.ID_overflow_plus
                | cp.ID_overflow_minus
                | cp.ID_overflow_mult
                | cp.ID_overflow_unary_minus
            ):
                wide = [
                    _resize(v, 2 * self.bits(a.type()), signed)
                    for a, v in zip(args, values)
                ]
                opfunc = {
                    cp.ID_overflow_plus: operator.add,
                    cp.ID_overflow_minus: operator.sub,
                    cp.ID_overflow_mult: operator.mul,
                    cp.ID_overflow_unary_minus: operator.neg,
                }[op]
                result = opfunc(*wide)
                return result != _resize(opfunc(*values), result.size(), signed)
            case cp.ID_pointer_object:
                return _resize(self.pointer_object(values[0]), self.bits(typ))
            case cp.ID_pointer_offset:
                return _resize(self.pointer_offset(values[0]), self.bits(typ))
            case cp.ID_object_size:
                # As in CBMC: an allocated object (including a dead one) has its
                # size; the size of an ID never allocated is unconstrained.
                obj = self.pointer_object(values[0])
                sort = self.sort(typ)
                # IDs are allocated in order; once next_object wraps to the
                # reserved IDs 0 and 1, every other ID has been allocated.
                nxt = symex.memory["next_object"]
                known = smt.And(
                    smt.UGE(obj, 2), smt.Or(smt.ULT(obj, nxt), smt.ULT(nxt, 2))
                )
                return smt.If(
                    known,
                    _resize(symex.memory["object_size"][obj], self.bits(typ)),
                    symex.nondet(sort, "unknown_size"),
                )
            case cp.ID_is_invalid_pointer:
                return smt.Eq(
                    self.pointer_object(values[0]),
                    smt.BitVecVal(1, reflector.object_bits),
                )
            case cp.ID_is_dynamic_object:
                return symex.memory["dynamic"][self.pointer_object(values[0])]
            case cp.ID_r_ok | cp.ID_w_ok | cp.ID_rw_ok:
                raise UnsupportedGoto("r_ok outside rewrite_rw_ok")
            case cp.ID_extractbits:
                packed = self.to_bits(values[0], args[0].type())
                assert isinstance(packed, smt.BitVecRef)
                bits = self.bits(typ)
                low = smt.simplify(values[1])
                if smt.is_bv_value(low):
                    bit = low.as_long()
                elif smt.is_int_value(low):
                    bit = low.as_long()
                else:
                    raise UnsupportedGoto(f"nonconstant extractbits {expr}")
                if bit < 0 or bit + bits > packed.size():
                    raise UnsupportedGoto(f"out-of-range extractbits {expr}")
                return self.from_bits(smt.Extract(bit + bits - 1, bit, packed), typ)
            case cp.ID_byte_extract_little_endian:
                packed = self.to_bits(values[0], args[0].type())
                assert isinstance(packed, smt.BitVecRef)
                bits = self.bits(typ)
                offset = smt.simplify(values[1])
                if (
                    not smt.is_bv_value(offset)
                    or offset.as_long() * 8 + bits > packed.size()
                ):
                    raise UnsupportedGoto(
                        f"nonconstant or out-of-range byte extraction {expr}"
                    )
                bit = offset.as_long() * 8
                return self.from_bits(smt.Extract(bit + bits - 1, bit, packed), typ)
        raise UnsupportedGoto(f"expression {op}: {expr}")

    def pointer_arithmetic(
        self, symex: _SymexState, expr: cp.exprt, values: list[smt.ExprRef]
    ) -> smt.ExprRef:
        """A pointer plus or minus integers, or the difference of two pointers."""
        args = expr.operands()
        indexes = [i for i, arg in enumerate(args) if arg.type().id() == cp.ID_pointer]
        if len(indexes) == 2 and expr.id() == cp.ID_minus:
            scale = self.nbytes(cp.to_pointer_type(args[0].type()).base_type())
            width = self.bits(expr.type())
            left, right = (_resize(self.pointer_offset(v), width) for v in values)
            return smt.If(
                self.pointer_object(values[0]) == self.pointer_object(values[1]),
                (left - right) / scale,
                symex.nondet(self.sort(expr.type()), "pointer_difference"),
            )
        if len(indexes) != 1:
            raise UnsupportedGoto(f"pointer arithmetic {expr}")
        p = indexes[0]
        scale = self.nbytes(cp.to_pointer_type(args[p].type()).base_type())
        terms = [
            (v, self.signed(arg.type()))
            for i, (arg, v) in enumerate(zip(args, values))
            if i != p
        ]
        return self.pointer_offset_add(
            values[p], terms, scale, subtract=expr.id() == cp.ID_minus
        )

    def array_value(self, expr: cp.exprt, values: list[smt.ExprRef]) -> smt.ExprRef:
        """An array literal, ``array_of``, or string constant."""
        arr, size = self.array(expr.type(), infinite=expr.id() == cp.ID_array_of)
        if expr.id() == cp.ID_array_of:
            return smt.K(self.sort(arr.index_type()), values[0])
        if expr.id() == cp.ID_string_constant:
            value = expr.get(cp.ID_value)
            if any(ord(char) > 255 for char in value):
                raise UnsupportedGoto("wide string constant")
            values = [self.sort(arr.element_type()).cast(ord(char)) for char in value]
        assert size is not None
        if len(values) > size:
            raise UnsupportedGoto(f"array literal exceeds its size: {expr}")
        index = self.sort(arr.index_type())
        out = _zero(self.sort(expr.type()))
        for i, value in enumerate(values):
            out = smt.Store(out, index.cast(i), value)
        return out

    def update_array(
        self,
        typ: cp.typet,
        array: smt.ExprRef,
        index: smt.ExprRef,
        value: smt.ExprRef,
        index_typ: cp.typet | None = None,
    ) -> smt.ExprRef:
        """``array`` with ``index`` set to ``value``; unchanged when out of bounds."""
        bound = self.array_bound(typ, index, index_typ)
        idx = self.index(typ, index, index_typ)
        return smt.If(bound, smt.Store(array, idx, value), array)

    def assign(self, symex: _SymexState, lhs: cp.exprt, value: smt.ExprRef) -> None:
        """Assign ``value`` to the lvalue ``lhs``."""
        if self.in_memory(symex, lhs):
            self.store(symex, self.address(symex, lhs), value, lhs.type())
        elif lhs.id() == cp.ID_symbol:
            name = cp.to_symbol_expr(lhs).identifier()
            (symex.globals if name in symex.globals else symex.values)[name] = value
        elif lhs.id() == cp.ID_index:
            base, index = lhs.operands()
            updated = self.update_array(
                base.type(),
                self.convert(symex, base),
                self.convert(symex, index),
                value,
                index.type(),
            )
            self.assign(symex, base, updated)
        elif lhs.id() == cp.ID_member:
            base = lhs.operands()[0]
            bit, typ = self.member(
                base.type(), cp.to_member_expr(lhs).get_component_name()
            )
            updated = self.splice(
                self.convert(symex, base), self.to_bits(value, typ), bit
            )
            self.assign(symex, base, updated)
        else:
            raise UnsupportedGoto(f"assignment to {lhs}")
