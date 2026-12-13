"""Convert GOTO expressions and object memory to SMT terms (cf. ``smt2_convt``)."""

from functools import reduce
import operator

import kdrag as kd
from kdrag import smt

from . import (
    UnsupportedGoto,
    _join,
    _name,
    _pointer_object,
    _pointer_offset,
    _resize,
    _zero,
)


_memory_ops: dict[tuple[int, int], dict] = {}


class Lowering:
    def __init__(self, ctx):
        self.ctx, self.cp = ctx, ctx.cp
        cp = ctx.cp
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

    def follow(self, t):
        cp = self.cp
        if t.id() in self.tags:
            t = self.ctx.ns.follow_tag(self.tags[t.id()](t))
        if t.id() == cp.ID_c_enum:
            (t,) = t.get_sub()
        return t

    def bits(self, t):
        if t.id() == self.cp.ID_empty:
            return 8  # CBMC's byte-sized void pointer arithmetic
        width = self.cp.pointer_offset_bits(t, self.ctx.ns)
        if not width:
            raise UnsupportedGoto(f"no fixed nonempty layout for {t}")
        return width

    def nbytes(self, t):
        width = self.bits(t)
        if width % 8:
            raise UnsupportedGoto(f"non-byte-aligned object {t}")
        return width // 8

    def sort(self, t):
        cp = self.cp
        t = self.follow(t)
        ident = t.id()
        if ident == cp.ID_bool:
            return smt.BoolSort()
        if ident in self.scalars:
            width = t.get_size_t(cp.ID_width)
            if ident == cp.ID_pointer and width != self.ctx.pointer_bits:
                raise UnsupportedGoto(f"mixed-width pointer {t}")
            return smt.BitVecSort(width)
        if ident in self.aggregate:
            return smt.BitVecSort(self.bits(t))
        if ident == cp.ID_array:
            array, _ = self.array(t, infinite=True)
            return smt.ArraySort(
                self.sort(array.index_type()), self.sort(array.element_type())
            )
        if ident == cp.ID_integer:
            return smt.IntSort()
        raise UnsupportedGoto(f"type {t}")

    def signed(self, t):
        return self.follow(t).id() == self.cp.ID_signedbv

    def array(self, t, *, infinite=False):
        """The array type and its constant size, or None for an infinite array.

        Infinite arrays (such as CBMC's contract bookkeeping maps) are SMT
        arrays; they cannot be laid out in memory.
        """
        array = self.cp.to_array_type(t)
        if infinite and array.size().id() == self.cp.ID_infinity:
            return array, None
        size = self.cp.numeric_cast(array.size())
        if size is None or size <= 0:
            raise UnsupportedGoto(f"array without a positive constant size: {t}")
        return array, size

    def array_bound(self, array, index):
        arr, length = self.array(array, infinite=True)
        if length is None:
            return smt.BoolVal(True)
        if smt.is_int(index):
            return smt.And(index >= 0, index < length)
        natural = smt.BV2Int(index, is_signed=self.signed(arr.index_type()))
        return smt.And(natural >= 0, natural < length)

    def index(self, t, value):
        array, _ = self.array(t, infinite=True)
        index = self.sort(array.index_type())
        if isinstance(index, smt.BitVecSortRef) and isinstance(value, smt.BitVecRef):
            return _resize(value, index.size())
        return value

    def index_literal(self, array, value):
        return self.sort(array.index_type()).cast(value)

    def member(self, t, name):
        cp = self.cp
        t = self.follow(t)
        for c in cp.to_struct_union_type(t).components():
            if c.get_name() == name:
                offset = (
                    0
                    if t.id() == cp.ID_union
                    else cp.member_offset_bits(cp.to_struct_type(t), name, self.ctx.ns)
                )
                if offset is None:
                    break
                return offset, c.type()
        raise UnsupportedGoto(f"no layout for member {name}")

    def to_bits(self, value, t):
        cp = self.cp
        t = self.follow(t)
        if t.id() == cp.ID_bool:
            return smt.If(value, smt.BitVecVal(1, 1), smt.BitVecVal(0, 1))
        if t.id() == cp.ID_array:
            array, size = self.array(t)
            return _join(
                [
                    self.to_bits(
                        value[self.index_literal(array, i)], array.element_type()
                    )
                    for i in reversed(range(size))
                ]
            )
        return value

    def from_bits(self, value, t):
        cp = self.cp
        t = self.follow(t)
        if t.id() == cp.ID_bool:
            return value != 0
        if t.id() == cp.ID_array:
            array, size = self.array(t)
            element = array.element_type()
            width = self.bits(element)
            out = _zero(self.sort(t))
            for i in range(size):
                out = smt.Store(
                    out,
                    self.index_literal(array, i),
                    self.from_bits(
                        smt.Extract(width * (i + 1) - 1, width * i, value), element
                    ),
                )
            return out
        return value

    def splice(self, original, value, offset):
        top = offset + value.size()
        pieces = [value]
        if top < original.size():
            pieces.insert(0, smt.Extract(original.size() - 1, top, original))
        if offset:
            pieces.append(smt.Extract(offset - 1, 0, original))
        return _join(pieces)

    def cast(self, value, src, dst):
        target = self.sort(dst)
        if target == smt.BoolSort():
            return value if smt.is_bool(value) else value != 0
        if isinstance(target, smt.BitVecSortRef):
            if smt.is_bool(value) or self.follow(dst).id() == self.cp.ID_c_bool:
                flag = value if smt.is_bool(value) else value != 0
                return smt.If(flag, target.cast(1), target.cast(0))
            if isinstance(value, smt.BitVecRef):
                return _resize(value, target.size(), self.signed(src))
            if smt.is_int(value):
                return smt.Int2BV(value, target.size())
        if target == smt.IntSort() and isinstance(value, smt.BitVecRef):
            return smt.BV2Int(value, is_signed=self.signed(src))
        if target == value.sort():
            return value
        raise UnsupportedGoto(f"cast from {src} to {dst}")

    def pointer_object(self, pointer):
        return _pointer_object(pointer, self.ctx.object_bits)

    def pointer_offset(self, pointer):
        return _pointer_offset(pointer, self.ctx.object_bits)

    def pointer_plus(self, pointer, amount):
        width = self.ctx.offset_bits
        off = (
            smt.BitVecVal(amount, width)
            if isinstance(amount, int)
            else _resize(amount, width)
        )
        return smt.Concat(
            self.pointer_object(pointer), self.pointer_offset(pointer) + off
        )

    def allocate(self, st, size, *, dynamic, zero=False):
        ctx = self.ctx
        obj = st.memory["next_object"]
        # IDs 0 and 1 are NULL and invalid; wrapping around to them means the
        # IDs ran out.
        st.capacity_guards.append(
            (smt.And(smt.UGE(obj, 2), smt.Not(st.memory["live"][obj])), list(st.checks))
        )
        heap = st.memory["heap"]
        contents = st.nondet(heap.sort(), "object_bytes")
        if zero is not False and not smt.is_false(zero):
            contents = smt.If(zero, smt.K(ctx.ptr, smt.BitVecVal(0, 8)), contents)
        size = size if isinstance(size, smt.ExprRef) else ctx.ptr.cast(size)
        st.rebase(self.alloc()(st.world(), size, smt.BoolVal(dynamic), contents))
        address = smt.Concat(obj, smt.BitVecVal(0, ctx.offset_bits))
        return address

    def alloc(self):
        """``alloc(world, size, dynamic, contents)``: the world with a new object.

        The object takes the next ID with the given size and bytes; every
        other object and global is unchanged.
        """
        ctx = self.ctx
        if "alloc" not in ctx.memory_ops:
            fields = ctx.memory_fields
            w = smt.Const("world", ctx.World)
            size = smt.Const("size", ctx.ptr)
            dynamic = smt.Bool("dynamic")
            contents = smt.Const("contents", fields["heap"].range())
            o = fields["next_object"](w)
            body = w
            for name, value in (
                ("heap", self.memory_op("fresh")(fields["heap"](w), o, contents)),
                ("object_size", smt.Store(fields["object_size"](w), o, size)),
                ("live", smt.Store(fields["live"](w), o, True)),
                ("dynamic", smt.Store(fields["dynamic"](w), o, dynamic)),
                ("next_object", o + 1),
            ):
                body = body.update_field(fields[name], value)
            alloc = ctx.define("alloc", [w, size, dynamic, contents], body)
            ctx.memory_ops["alloc"] = alloc
        return ctx.memory_ops["alloc"]

    def memory_op(self, name):
        """The defined heap operation ``load<n>``, ``store<n>`` or ``fresh``.

        Multi-byte accesses and allocations are definitions, so that block
        equations stay small and proofs can use ``memory.memory_lemmas``.
        They depend only on the pointer layout, so programs with the same
        layout share them, and their lemmas.
        """
        ctx = self.ctx
        layout = (ctx.pointer_bits, ctx.object_bits)
        shared = _memory_ops.setdefault(layout, {})
        if name not in shared:
            shared[name] = self._define_memory_op(name, "cbmc.memory%d_%d" % layout)
        ctx.memory_ops[name] = shared[name]
        return shared[name]

    def _define_memory_op(self, name, prefix):
        ctx = self.ctx
        heap = smt.Const("heap", smt.ArraySort(ctx.ptr, smt.BitVecSort(8)))
        p = smt.Const("p", ctx.ptr)
        if name == "fresh":
            obj, contents = (
                smt.Const("obj", ctx.obj),
                smt.Const("contents", heap.sort()),
            )
            a = smt.Const("a", ctx.ptr)
            body = smt.Lambda(
                [a], smt.If(self.pointer_object(a) == obj, contents[a], heap[a])
            )
            return kd.define(f"{prefix}.fresh", [heap, obj, contents], body)
        elif name.startswith("load"):
            n = int(name[4:])
            body = _join([heap[self.pointer_plus(p, i)] for i in reversed(range(n))])
            return kd.define(f"{prefix}.{name}", [heap, p], body)
        else:
            n = int(name[5:])
            v = smt.BitVec("v", 8 * n)
            body = heap
            for i in range(n):
                body = smt.Store(
                    body, self.pointer_plus(p, i), smt.Extract(8 * i + 7, 8 * i, v)
                )
            return kd.define(f"{prefix}.{name}", [heap, p, v], body)

    def load(self, st, address, typ):
        size = self.nbytes(typ)
        heap = st.memory["heap"]
        if size == 1:
            image = heap[self.pointer_plus(address, 0)]
        else:
            image = self.memory_op(f"load{size}")(heap, address)
        # As in CBMC, an access does not depend on whether it is valid; the
        # assertions goto_check_c adds before it say that.
        return self.from_bits(image, typ)

    def store(self, st, address, value, typ):
        size = self.nbytes(typ)
        image = self.to_bits(value, typ)
        if image.size() != size * 8:
            raise UnsupportedGoto(f"layout size differs from bit image of {typ}")
        heap = st.memory["heap"]
        if size == 1:
            st.memory["heap"] = smt.Store(heap, self.pointer_plus(address, 0), image)
        else:
            st.memory["heap"] = self.memory_op(f"store{size}")(heap, address, image)

    def in_memory(self, st, expr):
        cp = self.cp
        op = expr.id()
        if op == cp.ID_symbol:
            name = cp.to_symbol_expr(expr).identifier()
            return name in st.addresses or name in self.ctx.static
        if op in (cp.ID_index, cp.ID_member):
            return self.in_memory(st, expr.operands()[0])
        return op == cp.ID_dereference

    def address(self, st, expr):
        cp = self.cp
        op, args = expr.id(), expr.operands()
        if op == cp.ID_symbol:
            name = cp.to_symbol_expr(expr).identifier()
            if name in st.addresses:
                return st.addresses[name]
            if name in self.ctx.static:
                return self.ctx.static[name]
        if op == cp.ID_dereference:
            return self.convert(st, args[0])
        if op == cp.ID_index:
            index = self.convert(st, args[1])
            width = self.ctx.offset_bits
            index = (
                smt.Int2BV(index, width)
                if smt.is_int(index)
                else _resize(index, width, self.signed(args[1].type()))
            )
            return self.pointer_plus(
                self.address(st, args[0]), index * self.nbytes(expr.type())
            )
        if op == cp.ID_member:
            field = cp.to_member_expr(expr).get_component_name()
            bit, _ = self.member(args[0].type(), field)
            if bit % 8:
                raise UnsupportedGoto(f"address of non-byte-aligned member {field}")
            return self.pointer_plus(self.address(st, args[0]), bit // 8)
        raise UnsupportedGoto(f"address of {expr}")

    def convert_rhs(self, st, expr):
        cp = self.cp
        if (
            expr.id() == cp.ID_side_effect
            and cp.to_side_effect_expr(expr).get_statement() == cp.ID_allocate
        ):
            size, zero = (self.convert(st, arg) for arg in expr.operands())
            return self.allocate(
                st, _resize(size, self.ctx.pointer_bits), dynamic=True, zero=zero
            )
        return self.convert(st, expr)

    def convert(self, st, expr):
        cp, ctx = self.cp, self.ctx
        op, typ, args = expr.id(), expr.type(), expr.operands()
        if self.in_memory(st, expr):
            return self.load(st, self.address(st, expr), typ)
        match op:
            case cp.ID_symbol:
                name = cp.to_symbol_expr(expr).identifier()
                if name in st.values:
                    return st.values[name]
                if name in st.globals:
                    return st.globals[name]
                raise UnsupportedGoto(f"unresolved symbol {name}")
            case cp.ID_constant:
                value = cp.to_constant_expr(expr).get_value()
                sort = self.sort(typ)
                if sort == smt.BoolSort():
                    return smt.BoolVal(value == cp.ID_true)
                if typ.id() == cp.ID_pointer and value == cp.ID_NULL:
                    return ctx.ptr.cast(0)
                number = cp.numeric_cast(expr)
                if number is None and isinstance(sort, smt.BitVecSortRef):
                    number = cp.bvrep2integer(value, sort.size(), self.signed(typ))
                if number is None:
                    raise UnsupportedGoto(f"constant {expr}")
                return sort.cast(number)
            case cp.ID_nondet_symbol:
                return st.nondet(self.sort(typ), "nondet")
            case cp.ID_side_effect:
                kind = cp.to_side_effect_expr(expr).get_statement()
                if kind == cp.ID_nondet:
                    return st.nondet(self.sort(typ), "nondet")
                raise UnsupportedGoto(f"side effect {kind}")
            case cp.ID_address_of:
                return self.address(st, args[0])
            case cp.ID_member:
                bit, target = self.member(
                    args[0].type(), cp.to_member_expr(expr).get_component_name()
                )
                packed = self.convert(st, args[0])
                return self.from_bits(
                    smt.Extract(bit + self.bits(target) - 1, bit, packed), target
                )
            case cp.ID_typecast:
                return self.cast(self.convert(st, args[0]), args[0].type(), typ)
            case cp.ID_prophecy_r_ok | cp.ID_prophecy_w_ok | cp.ID_prophecy_rw_ok:
                # CBMC's own meaning: not null, invalid, dead or deallocated,
                # and within the object's bounds.
                lowered = cp.to_prophecy_r_or_w_ok_expr(expr).lower(ctx.ns)
                return self.convert(st, lowered)
            case cp.ID_forall | cp.ID_exists:
                bound, body = args
                names = [cp.to_symbol_expr(v).identifier() for v in bound.operands()]
                vs = [
                    smt.FreshConst(
                        self.sort(v.type()), prefix=_name(n.rsplit("::", 1)[-1])
                    )
                    for n, v in zip(names, bound.operands())
                ]
                st.values.update(zip(names, vs))
                result = self.convert(st, body)
                for n in names:
                    del st.values[n]
                quantifier = smt.ForAll if op == cp.ID_forall else smt.Exists
                return quantifier(vs, result)
        values = [self.convert(st, arg) for arg in args]
        signed = bool(args) and self.signed(args[0].type())
        if op in (cp.ID_plus, cp.ID_minus) and any(
            arg.type().id() == cp.ID_pointer for arg in args
        ):
            return self.pointer_arithmetic(st, expr, values)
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
                return smt.If(d == 0, st.nondet(self.sort(typ), "zero_divisor"), result)
            case cp.ID_shl | cp.ID_lshr | cp.ID_ashr:
                a, amount = values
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
                    values = [self.to_bits(v, a.type()) for a, v in zip(args, values)]
                equal = values[0] == values[1]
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
                arr, index = values
                index = self.index(args[0].type(), index)
                return smt.If(
                    self.array_bound(args[0].type(), index),
                    arr[index],
                    st.nondet(self.sort(typ), "array_oob"),
                )
            case cp.ID_array | cp.ID_array_of | cp.ID_string_constant:
                return self.array_value(expr, values)
            case cp.ID_struct:
                packed = _join(
                    [
                        self.to_bits(v, a.type())
                        for a, v in reversed(list(zip(args, values)))
                    ]
                )
                if packed.size() != self.bits(typ):
                    raise UnsupportedGoto(f"packed field sizes do not match {typ}")
                return packed
            case cp.ID_union:
                bit, target = self.member(typ, expr.get(cp.ID_component_name))
                return self.splice(
                    st.nondet(self.sort(typ), "union_padding"),
                    self.to_bits(values[0], target),
                    bit,
                )
            case cp.ID_with:
                if typ.id() != cp.ID_array or len(values) != 3:
                    raise UnsupportedGoto(f"aggregate update {expr}")
                return self.update_array(typ, *values)
            case (
                cp.ID_overflow_plus
                | cp.ID_overflow_minus
                | cp.ID_overflow_mult
                | cp.ID_overflow_unary_minus
            ):
                wide = [_resize(v, v.size() * 2, signed) for v in values]
                opfunc = {
                    cp.ID_overflow_plus: operator.add,
                    cp.ID_overflow_minus: operator.sub,
                    cp.ID_overflow_mult: operator.mul,
                    cp.ID_overflow_unary_minus: operator.neg,
                }[op]
                result = opfunc(*wide)
                return result != _resize(opfunc(*values), result.size(), signed)
            case cp.ID_pointer_object:
                return _resize(self.pointer_object(values[0]), self.sort(typ).size())
            case cp.ID_pointer_offset:
                return _resize(self.pointer_offset(values[0]), self.sort(typ).size())
            case cp.ID_object_size:
                # As in CBMC: an allocated object (including a dead one) has its
                # size; the size of an ID never allocated is unconstrained.
                obj = self.pointer_object(values[0])
                sort = self.sort(typ)
                # IDs are allocated in order; once next_object wraps to the
                # reserved IDs 0 and 1, every other ID has been allocated.
                nxt = st.memory["next_object"]
                known = smt.And(
                    smt.UGE(obj, 2), smt.Or(smt.ULT(obj, nxt), smt.ULT(nxt, 2))
                )
                return smt.If(
                    known,
                    _resize(st.memory["object_size"][obj], sort.size()),
                    st.nondet(sort, "unknown_size"),
                )
            case cp.ID_is_invalid_pointer:
                return self.pointer_object(values[0]) == 1
            case cp.ID_is_dynamic_object:
                return st.memory["dynamic"][self.pointer_object(values[0])]
            case cp.ID_r_ok | cp.ID_w_ok | cp.ID_rw_ok:
                raise UnsupportedGoto("r_ok outside rewrite_rw_ok")
            case cp.ID_byte_extract_little_endian:
                packed = self.to_bits(values[0], args[0].type())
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

    def pointer_arithmetic(self, st, expr, values):
        cp, ctx = self.cp, self.ctx
        args = expr.operands()
        indexes = [i for i, arg in enumerate(args) if arg.type().id() == cp.ID_pointer]
        if len(indexes) == 2 and expr.id() == cp.ID_minus:
            scale = self.nbytes(cp.to_pointer_type(args[0].type()).base_type())
            width = self.sort(expr.type()).size()
            left, right = (_resize(self.pointer_offset(v), width) for v in values)
            return smt.If(
                self.pointer_object(values[0]) == self.pointer_object(values[1]),
                (left - right) / scale,
                st.nondet(self.sort(expr.type()), "pointer_difference"),
            )
        if len(indexes) != 1:
            raise UnsupportedGoto(f"pointer arithmetic {expr}")
        p = indexes[0]
        scale = self.nbytes(cp.to_pointer_type(args[p].type()).base_type())
        delta = sum(
            _resize(v, ctx.offset_bits, self.signed(arg.type())) * scale
            for i, (arg, v) in enumerate(zip(args, values))
            if i != p
        )
        return self.pointer_plus(
            values[p], delta if expr.id() == cp.ID_plus else -delta
        )

    def array_value(self, expr, values):
        cp = self.cp
        arr, size = self.array(expr.type(), infinite=expr.id() == cp.ID_array_of)
        if expr.id() == cp.ID_array_of:
            return smt.K(self.sort(arr.index_type()), values[0])
        if expr.id() == cp.ID_string_constant:
            value = expr.get(cp.ID_value)
            if any(ord(char) > 255 for char in value):
                raise UnsupportedGoto("wide string constant")
            values = [self.sort(arr.element_type()).cast(ord(char)) for char in value]
        if len(values) > size:
            raise UnsupportedGoto(f"array literal exceeds its size: {expr}")
        out = _zero(self.sort(expr.type()))
        for i, value in enumerate(values):
            out = smt.Store(out, self.index_literal(arr, i), value)
        return out

    def update_array(self, typ, array, index, value):
        index = self.index(typ, index)
        return smt.If(
            self.array_bound(typ, index), smt.Store(array, index, value), array
        )

    def assign(self, st, lhs, value):
        cp = self.cp
        if self.in_memory(st, lhs):
            self.store(st, self.address(st, lhs), value, lhs.type())
        elif lhs.id() == cp.ID_symbol:
            name = cp.to_symbol_expr(lhs).identifier()
            (st.globals if name in st.globals else st.values)[name] = value
        elif lhs.id() == cp.ID_index:
            base, index = lhs.operands()
            updated = self.update_array(
                base.type(), self.convert(st, base), self.convert(st, index), value
            )
            self.assign(st, base, updated)
        elif lhs.id() == cp.ID_member:
            base = lhs.operands()[0]
            bit, typ = self.member(
                base.type(), cp.to_member_expr(lhs).get_component_name()
            )
            updated = self.splice(self.convert(st, base), self.to_bits(value, typ), bit)
            self.assign(st, base, updated)
        else:
            raise UnsupportedGoto(f"assignment to {lhs}")
