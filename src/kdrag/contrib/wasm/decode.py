"""
Binary decoder: a port of the reference interpreter's `binary/decode.ml`.

Function bodies and constant expressions decode to `syntax.Instrs` terms.
Type indices stay relative to the module, as in `ast.ml`; the instance maps
them to canonical ids (`ModuleInst.type_ids`). Block arities, tag arities and
default values of locals are resolved here from the type section.

There is no validator: modules are assumed valid.
"""

import builtins
from dataclasses import dataclass, field

import kdrag.smt as smt

from .syntax import (
    BinOp,
    Catch,
    Catches,
    CvtOp,
    HeapType,
    Instr,
    Instrs,
    LoadOp,
    RefType,
    RelOp,
    StoreOp,
    TestOp,
    UnOp,
    Val,
    instrs,
    stack,
)

ValType = str | tuple  # "i32" ... "v128", or ("ref", nullable, heap)
HEAP_TYPES = {
    -0x0C: "noexn",
    -0x0D: "nofunc",
    -0x0E: "noextern",
    -0x0F: "none",
    -0x10: "func",
    -0x11: "extern",
    -0x12: "any",
    -0x13: "eq",
    -0x14: "i31",
    -0x15: "struct",
    -0x16: "array",
    -0x17: "exn",
}
NUM_TYPES = {-0x01: "i32", -0x02: "i64", -0x03: "f32", -0x04: "f64", -0x05: "v128"}


class DecodeError(Exception):
    """A malformed binary."""


@dataclass
class SubType:
    final: bool
    supers: list[int]
    kind: str  # "func", "struct" or "array"
    params: list[ValType] = field(default_factory=list)  # func
    results: list[ValType] = field(default_factory=list)  # func
    fields: list[tuple[ValType, bool]] = field(default_factory=list)  # struct, array


@dataclass
class Limits:
    min: int
    max: int | None
    wide: bool  # 64-bit addresses


@dataclass
class Module:
    rec_groups: list[list[SubType]] = field(default_factory=list)
    types: list[SubType] = field(default_factory=list)
    group_of: list[tuple[int, int]] = field(default_factory=list)  # (group, position)
    imports: list[tuple[str, str, str, object]] = field(default_factory=list)
    funcs: list[int] = field(
        default_factory=list
    )  # type index of each defined function
    tables: list[tuple[Limits, ValType, smt.ExprRef]] = field(default_factory=list)
    mems: list[Limits] = field(default_factory=list)
    tags: list[int] = field(default_factory=list)
    globals: list[tuple[ValType, bool, smt.ExprRef]] = field(default_factory=list)
    exports: list[tuple[str, str, int]] = field(default_factory=list)
    start: int | None = None
    elems: list[tuple[ValType, list[smt.ExprRef], tuple]] = field(default_factory=list)
    datas: list[tuple[bytes, tuple]] = field(default_factory=list)
    codes: list[tuple[list[ValType], smt.ExprRef]] = field(default_factory=list)

    def func_type(self, func_index: int) -> SubType:
        """The type of a function, counting imported functions first."""
        imported = [d for _, _, kind, d in self.imports if kind == "func"]
        index = (imported + self.funcs)[func_index]
        assert isinstance(index, int)
        return self.types[index]

    def tag_type(self, tag_index: int) -> SubType:
        """The type of a tag, counting imported tags first."""
        imported = [d for _, _, kind, d in self.imports if kind == "tag"]
        index = (imported + self.tags)[tag_index]
        assert isinstance(index, int)
        return self.types[index]


def default_value(t: ValType) -> smt.ExprRef:
    """`default_value`: zero, or null for references."""
    if t in ("i32", "f32"):
        return Val.I32(0) if t == "i32" else Val.F32(0)
    if t in ("i64", "f64"):
        return Val.I64(0) if t == "i64" else Val.F64(0)
    if t == "v128":
        return Val.V128(0)
    return Val.NullRef


def _pack(t: ValType) -> int:
    """The bits of a packed storage type, or 0."""
    return {"i8": 8, "i16": 16}.get(t, 0) if isinstance(t, str) else 0


def _unpacked(t: ValType) -> ValType:
    return "i32" if t in ("i8", "i16") else t


def _storage_load(t: ValType) -> tuple[smt.ExprRef, int]:
    """The load that reads a numeric storage type from a data segment, and its size."""
    if t not in ("i8", "i16", "i32", "i64", "f32", "f64"):
        raise NotImplementedError(f"array of {t} from a data segment")
    load, size = {"i8": ("i32_load8_u", 1), "i16": ("i32_load16_u", 2)}.get(
        t, (f"{t}_load", int(t[1:]) // 8)
    )
    return getattr(LoadOp, load), size


def _int_seq(xs: list[int]) -> smt.SeqRef:
    units = [smt.Unit(smt.IntVal(k)) for k in xs]
    if not units:
        return smt.Empty(smt.SeqSort(smt.IntSort()))
    return units[0] if len(units) == 1 else smt.Concat(*units)


def heap_type(h) -> smt.ExprRef:
    """A heap type as a `HeapType` term; type indices stay module-relative."""
    if isinstance(h, int):
        return HeapType.DefHT(h)
    return getattr(
        HeapType,
        {"noexn": "NoExn", "nofunc": "NoFunc", "noextern": "NoExtern"}.get(
            h, h.capitalize()
        )
        + "HT",
    )


def ref_type(t: tuple) -> smt.ExprRef:
    _, nullable, heap = t
    return RefType(smt.BoolVal(nullable), heap_type(heap))


class _Reader:
    def __init__(self, data: bytes, module: Module):
        self.buf, self.pos, self.module = data, 0, module

    def byte(self) -> int:
        if self.pos >= len(self.buf):
            raise DecodeError("unexpected end")
        b = self.buf[self.pos]
        self.pos += 1
        return b

    def peek(self) -> int | None:
        return self.buf[self.pos] if self.pos < len(self.buf) else None

    def bytes(self, n: int) -> bytes:
        if self.pos + n > len(self.buf):
            raise DecodeError("unexpected end")
        out = self.buf[self.pos : self.pos + n]
        self.pos += n
        return out

    def u(self, bits: int = 32) -> int:
        """Unsigned LEB128."""
        result = shift = 0
        while True:
            b = self.byte()
            result |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                break
            if shift >= bits + 7:
                raise DecodeError("integer representation too long")
        if result >= 1 << bits:
            raise DecodeError("integer too large")
        return result

    def s(self, bits: int) -> int:
        """Signed LEB128."""
        result = shift = 0
        while True:
            b = self.byte()
            result |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                break
            if shift >= bits + 7:
                raise DecodeError("integer representation too long")
        if b & 0x40:
            result -= 1 << shift
        if not -(1 << (bits - 1)) <= result < 1 << (bits - 1):
            raise DecodeError("integer too large")
        return result

    def vec(self, item) -> list:
        return [item() for _ in range(self.u())]

    def name(self) -> str:
        return self.bytes(self.u()).decode("utf-8")

    # Types

    def heap(self):
        code = self.s(33)
        if code >= 0:
            return code
        if code not in HEAP_TYPES:
            raise DecodeError("malformed heap type")
        return HEAP_TYPES[code]

    def val_type(self) -> ValType:
        code = self.s(7)
        if code in NUM_TYPES:
            return NUM_TYPES[code]
        if code in HEAP_TYPES:
            return ("ref", True, HEAP_TYPES[code])
        if code in (-0x1C, -0x1D):
            return ("ref", code == -0x1D, self.heap())
        raise DecodeError("malformed value type")

    def storage_type(self) -> ValType:
        if self.peek() in (0x78, 0x77):  # -0x08 i8, -0x09 i16
            return {0x78: "i8", 0x77: "i16"}[self.byte()]
        return self.val_type()

    def field_type(self) -> tuple[ValType, bool]:
        t = self.storage_type()
        return (t, self.byte() == 1)

    def comp_type(self, final: bool, supers: list[int]) -> SubType:
        code = self.s(7)
        if code == -0x20:
            return SubType(
                final, supers, "func", self.vec(self.val_type), self.vec(self.val_type)
            )
        if code == -0x21:
            return SubType(final, supers, "struct", fields=self.vec(self.field_type))
        if code == -0x22:
            return SubType(final, supers, "array", fields=[self.field_type()])
        raise DecodeError("malformed definition type")

    def sub_type(self) -> SubType:
        if self.peek() in (0x50, 0x4F):  # -0x30 sub, -0x31 sub final
            final = self.byte() == 0x4F
            return self.comp_type(final, self.vec(self.u))
        return self.comp_type(True, [])

    def rec_type(self) -> list[SubType]:
        if self.peek() == 0x4E:  # -0x32
            self.byte()
            return self.vec(self.sub_type)
        return [self.sub_type()]

    def limits(self) -> Limits:
        flags = self.byte()
        if flags & 0xFA:
            raise DecodeError("malformed limits flags")
        wide = bool(flags & 4)
        bits = 64 if wide else 32
        low = self.u(bits)
        return Limits(low, self.u(bits) if flags & 1 else None, wide)

    def block_type(self) -> tuple[int, int]:
        """The (params, results) arity of a block type."""
        if self.peek() == 0x40:
            self.byte()
            return (0, 0)
        start = self.pos
        code = self.s(33)
        if code >= 0:
            t = self.module.types[code]
            return (len(t.params), len(t.results))
        self.pos = start
        self.val_type()
        return (0, 1)

    # Instructions

    def block(self) -> tuple[smt.ExprRef, int]:
        """Instructions up to `end` or `else`, and the byte that ended them."""
        body = []
        while self.peek() not in (0x0B, 0x05):
            if self.peek() is None:
                raise DecodeError("unexpected end")
            body.append(self.instr())
        return instrs(*body), self.byte()

    def expr(self) -> smt.ExprRef:
        body, end = self.block()
        if end != 0x0B:
            raise DecodeError("misplaced ELSE opcode")
        return body

    def memarg(self) -> tuple[int, smt.ExprRef]:
        flags = self.u()
        if flags >= 0x80:
            raise DecodeError("malformed memop flags")
        mem = self.u() if flags & 0x40 else 0
        return mem, smt.BitVecVal(self.u(64), 64)

    def instr(self) -> smt.ExprRef:
        op = self.byte()
        if op in _SIMPLE:
            return _SIMPLE[op]
        if op in _NUMERIC:
            return _NUMERIC[op]
        if op in _LOADS:
            mem, offset = self.memarg()
            return Instr.Load(mem, getattr(LoadOp, _LOADS[op]), offset)
        if op in _STORES:
            mem, offset = self.memarg()
            return Instr.Store(mem, getattr(StoreOp, _STORES[op]), offset)
        if op in (0x02, 0x03, 0x04):
            params, results = self.block_type()
            body, end = self.block()
            if op == 0x02:
                return Instr.Block(params, results, body)
            if op == 0x03:
                return Instr.Loop(params, results, body)
            other = Instrs.Done
            if end == 0x05:
                other = self.expr()
            return Instr.If(params, results, body, other)
        if op == 0x1F:
            params, results = self.block_type()
            catches = self.vec(self.catch)
            body = self.expr()
            out = Catches.NoCatch
            for c in reversed(catches):
                out = Catches.Catches(c, out)
            return Instr.TryTable(params, results, out, body)
        if op == 0x08:
            x = self.u()
            return Instr.Throw(x, len(self.module.tag_type(x).params))
        if op == 0x0E:
            labels = self.vec(self.u)
            default = self.u()
            seq = _int_seq(labels)
            return Instr.BrTable(seq, default)
        if op in _INDEXED:
            return getattr(Instr, _INDEXED[op])(self.u())
        if op in (0x11, 0x13):
            y, x = self.u(), self.u()  # type, then table
            return (Instr.CallIndirect if op == 0x11 else Instr.ReturnCallIndirect)(
                x, y
            )
        if op in (0x14, 0x15):
            self.u()  # the type index is only used by validation
            return Instr.CallRef if op == 0x14 else Instr.ReturnCallRef
        if op in (0x1B, 0x1C):
            if op == 0x1C:
                self.vec(self.val_type)
            return Instr.Select
        if op in (0x3F, 0x40):
            return (Instr.MemorySize if op == 0x3F else Instr.MemoryGrow)(self.u())
        if op == 0x41:
            return Instr.Const(Val.I32(smt.BitVecVal(self.s(32), 32)))
        if op == 0x42:
            return Instr.Const(Val.I64(smt.BitVecVal(self.s(64), 64)))
        if op == 0x43:
            return Instr.Const(
                Val.F32(smt.BitVecVal(int.from_bytes(self.bytes(4), "little"), 32))
            )
        if op == 0x44:
            return Instr.Const(
                Val.F64(smt.BitVecVal(int.from_bytes(self.bytes(8), "little"), 64))
            )
        if op == 0xD0:
            self.heap()
            return Instr.RefNull
        if op == 0xFB:
            return self.gc_instr()
        if op == 0xFC:
            return self.misc_instr()
        if op == 0xFD:
            raise NotImplementedError(f"vector instruction 0xfd {self.u():#x}")
        raise DecodeError(f"illegal opcode {op:#04x}")

    def catch(self) -> smt.ExprRef:
        kind = self.byte()
        if kind == 0x00:
            return Catch.Catch(self.u(), self.u())
        if kind == 0x01:
            return Catch.CatchRef(self.u(), self.u())
        if kind == 0x02:
            return Catch.CatchAll(self.u())
        if kind == 0x03:
            return Catch.CatchAllRef(self.u())
        raise DecodeError("malformed catch clause")

    def gc_instr(self) -> smt.ExprRef:
        op = self.u()
        if op in (0x14, 0x15, 0x16, 0x17):
            rt = RefType(smt.BoolVal(op in (0x15, 0x17)), heap_type(self.heap()))
            return Instr.RefTest(rt) if op in (0x14, 0x15) else Instr.RefCast(rt)
        if op in (0x18, 0x19):
            flags = self.byte()
            label = self.u()
            self.heap()  # the input type is only used by validation
            rt = RefType(smt.BoolVal(bool(flags & 2)), heap_type(self.heap()))
            return (Instr.BrOnCast if op == 0x18 else Instr.BrOnCastFail)(label, rt)
        if op == 0x1A:
            return Instr.AnyConvertExtern
        if op == 0x1B:
            return Instr.ExternConvertAny
        if op == 0x1C:
            return Instr.RefI31
        if op in (0x1D, 0x1E):
            return Instr.I31Get(smt.BoolVal(op == 0x1D))
        if op > 0x13:
            raise NotImplementedError(f"GC instruction 0xfb {op:#x}")
        if op == 0x0F:
            return Instr.ArrayLen
        x = self.u()
        fields = [t for t, _ in self.module.types[x].fields]
        if op == 0x00:
            return Instr.StructNew(x, _int_seq([_pack(t) for t in fields]))
        if op == 0x01:
            return Instr.StructNewDefault(
                x, stack(*[default_value(_unpacked(t)) for t in fields])
            )
        if op in (0x02, 0x03, 0x04):
            k = self.u()
            return Instr.StructGet(_pack(fields[k]), k, smt.BoolVal(op == 0x03))
        if op == 0x05:
            k = self.u()
            return Instr.StructSet(_pack(fields[k]), k)
        (t,) = fields  # an array type
        if op == 0x06:
            return Instr.ArrayNew(x, _pack(t))
        if op == 0x07:
            return Instr.ArrayNewDefault(x, default_value(_unpacked(t)))
        if op == 0x08:
            return Instr.ArrayNewFixed(x, _pack(t), self.u())
        if op == 0x09:
            return Instr.ArrayNewData(x, *_storage_load(t), self.u())
        if op == 0x0A:
            return Instr.ArrayNewElem(x, self.u())
        if op in (0x0B, 0x0C, 0x0D):
            return Instr.ArrayGet(_pack(t), smt.BoolVal(op == 0x0C))
        if op == 0x0E:
            return Instr.ArraySet(_pack(t))
        if op == 0x10:
            return Instr.ArrayFill(_pack(t))
        y = self.u()
        if op == 0x11:
            (src,) = [f for f, _ in self.module.types[y].fields]
            return Instr.ArrayCopy(_pack(t), _pack(src))
        if op == 0x12:
            return Instr.ArrayInitData(_pack(t), *_storage_load(t), y)
        return Instr.ArrayInitElem(y)

    def misc_instr(self) -> smt.ExprRef:
        op = self.u()
        if op < 8:
            return Instr.Convert(getattr(CvtOp, _TRUNC_SAT[op]))
        if op == 0x08:
            y, x = self.u(), self.u()  # data, then memory
            return Instr.MemoryInit(x, y)
        if op == 0x09:
            return Instr.DataDrop(self.u())
        if op == 0x0A:
            return Instr.MemoryCopy(self.u(), self.u())
        if op == 0x0B:
            return Instr.MemoryFill(self.u())
        if op == 0x0C:
            y, x = self.u(), self.u()  # elem, then table
            return Instr.TableInit(x, y)
        if op == 0x0D:
            return Instr.ElemDrop(self.u())
        if op == 0x0E:
            return Instr.TableCopy(self.u(), self.u())
        if op == 0x0F:
            return Instr.TableGrow(self.u())
        if op == 0x10:
            return Instr.TableSize(self.u())
        if op == 0x11:
            return Instr.TableFill(self.u())
        raise DecodeError(f"illegal opcode 0xfc {op:#x}")

    # Sections

    def import_(self) -> tuple[str, str, str, object]:
        module, name, kind = self.name(), self.name(), self.byte()
        if kind == 0x00:
            return (module, name, "func", self.u())
        if kind == 0x01:
            t = self.val_type()
            return (module, name, "table", (self.limits(), t))
        if kind == 0x02:
            return (module, name, "memory", self.limits())
        if kind == 0x03:
            t = self.val_type()
            return (module, name, "global", (t, self.byte() == 1))
        if kind == 0x04:
            self.byte()
            return (module, name, "tag", self.u())
        raise DecodeError("malformed import kind")

    def table(self) -> tuple[Limits, ValType, smt.ExprRef]:
        if self.peek() == 0x40:
            self.byte()
            self.byte()
            t = self.val_type()
            return (self.limits(), t, self.expr())
        t = self.val_type()
        return (self.limits(), t, instrs(Instr.RefNull))

    def elem(self) -> tuple[ValType, list[smt.ExprRef], tuple]:
        kind = self.u()
        func_ref: ValType = ("ref", False, "func")
        mode: tuple = ("passive",)
        if kind in (0, 4):
            mode = ("active", 0, self.expr())
        elif kind in (2, 6):
            mode = ("active", self.u(), self.expr())
        elif kind in (3, 7):
            mode = ("declarative",)
        elif kind not in (1, 5):
            raise DecodeError("malformed elements segment kind")
        if kind < 4:
            t = func_ref
            if kind != 0 and self.byte() != 0:
                raise DecodeError("malformed element kind")
            inits: list[smt.ExprRef] = [
                instrs(Instr.RefFunc(x)) for x in self.vec(self.u)
            ]
        else:
            t = ("ref", True, "func") if kind == 4 else self.val_type()
            inits = self.vec(self.expr)
        return (t, inits, mode)

    def data(self) -> tuple[builtins.bytes, tuple]:
        kind = self.u()
        if kind == 0:
            mode: tuple = ("active", 0, self.expr())
        elif kind == 1:
            mode = ("passive",)
        elif kind == 2:
            mode = ("active", self.u(), self.expr())
        else:
            raise DecodeError("malformed data segment kind")
        return (self.bytes(self.u()), mode)

    def code(self) -> tuple[list[ValType], smt.ExprRef]:
        size = self.u()
        end = self.pos + size
        locals = []
        for _ in range(self.u()):
            n = self.u()
            locals += [self.val_type()] * n
        body = self.expr()
        if self.pos != end:
            raise DecodeError("section size mismatch")
        return (locals, body)


def decode(binary: bytes) -> Module:
    """Decode a module from the binary format."""
    module = Module()
    r = _Reader(binary, module)
    if r.bytes(4) != b"\0asm":
        raise DecodeError("magic header not detected")
    if r.bytes(4) != b"\1\0\0\0":
        raise DecodeError("unknown binary version")
    while r.peek() is not None:
        section, size = r.byte(), r.u()
        end = r.pos + size
        if section == 1:
            for group in r.vec(r.rec_type):
                for k, t in enumerate(group):
                    module.group_of.append((len(module.rec_groups), k))
                    module.types.append(t)
                module.rec_groups.append(group)
        elif section == 2:
            module.imports = r.vec(r.import_)
        elif section == 3:
            module.funcs = r.vec(r.u)
        elif section == 4:
            module.tables = r.vec(r.table)
        elif section == 5:
            module.mems = r.vec(r.limits)
        elif section == 6:
            module.globals = r.vec(lambda: (r.val_type(), r.byte() == 1, r.expr()))
        elif section == 7:
            module.exports = r.vec(
                lambda: (
                    r.name(),
                    ["func", "table", "memory", "global", "tag"][r.byte()],
                    r.u(),
                )
            )
        elif section == 8:
            module.start = r.u()
        elif section == 9:
            module.elems = r.vec(r.elem)
        elif section == 10:
            module.codes = r.vec(r.code)
        elif section == 11:
            module.datas = r.vec(r.data)
        elif section == 12:
            r.u()
        elif section == 13:
            module.tags = r.vec(lambda: (r.byte(), r.u())[1])
        elif section != 0:
            raise DecodeError("malformed section id")
        r.pos = end
    if len(module.funcs) != len(module.codes):
        raise DecodeError("function and code section have inconsistent lengths")
    return module


_SIMPLE = {
    0x00: Instr.Unreachable,
    0x01: Instr.Nop,
    0x0A: Instr.ThrowRef,
    0x0F: Instr.Return,
    0x1A: Instr.Drop,
    0xD1: Instr.RefIsNull,
    0xD3: Instr.RefEq,
    0xD4: Instr.RefAsNonNull,
}
_INDEXED = {
    0x0C: "Br",
    0x0D: "BrIf",
    0x10: "Call",
    0x12: "ReturnCall",
    0x20: "LocalGet",
    0x21: "LocalSet",
    0x22: "LocalTee",
    0x23: "GlobalGet",
    0x24: "GlobalSet",
    0x25: "TableGet",
    0x26: "TableSet",
    0xD2: "RefFunc",
    0xD5: "BrOnNull",
    0xD6: "BrOnNonNull",
}
_LOADS = dict(
    enumerate(
        "i32_load i64_load f32_load f64_load i32_load8_s i32_load8_u i32_load16_s"
        " i32_load16_u i64_load8_s i64_load8_u i64_load16_s i64_load16_u"
        " i64_load32_s i64_load32_u".split(),
        start=0x28,
    )
)
_STORES = dict(
    enumerate(
        "i32_store i64_store f32_store f64_store i32_store8 i32_store16"
        " i64_store8 i64_store16 i64_store32".split(),
        start=0x36,
    )
)
_TRUNC_SAT = [
    f"i{a}_trunc_sat_f{b}_{s}" for a in (32, 64) for b in (32, 64) for s in "su"
]


def _numeric() -> dict[int, smt.ExprRef]:
    """Opcodes 0x45 to 0xc4: tests, comparisons, operators and conversions."""
    ints = "clz ctz popcnt add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u rotl rotr"
    floats = "abs neg ceil floor trunc nearest sqrt add sub mul div min max copysign"
    names = (
        ["i32_eqz"]
        + [f"i32_{r}" for r in "eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u".split()]
        + ["i64_eqz"]
        + [f"i64_{r}" for r in "eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u".split()]
        + [f"{t}_{r}" for t in ("f32", "f64") for r in "eq ne lt gt le ge".split()]
        + [f"{t}_{o}" for t in ("i32", "i64") for o in ints.split()]
        + [f"{t}_{o}" for t in ("f32", "f64") for o in floats.split()]
        + "i32_wrap_i64 i32_trunc_f32_s i32_trunc_f32_u i32_trunc_f64_s i32_trunc_f64_u"
        " i64_extend_i32_s i64_extend_i32_u i64_trunc_f32_s i64_trunc_f32_u"
        " i64_trunc_f64_s i64_trunc_f64_u f32_convert_i32_s f32_convert_i32_u"
        " f32_convert_i64_s f32_convert_i64_u f32_demote_f64 f64_convert_i32_s"
        " f64_convert_i32_u f64_convert_i64_s f64_convert_i64_u f64_promote_f32"
        " i32_reinterpret_f32 i64_reinterpret_f64 f32_reinterpret_i32 f64_reinterpret_i64"
        " i32_extend8_s i32_extend16_s i64_extend8_s i64_extend16_s i64_extend32_s".split()
    )
    out = {}
    for code, name in enumerate(names, start=0x45):
        for enum, wrap in (
            (TestOp, Instr.Test),
            (RelOp, Instr.Compare),
            (UnOp, Instr.Unary),
            (BinOp, Instr.Binary),
            (CvtOp, Instr.Convert),
        ):
            if hasattr(enum, name):
                out[code] = wrap(getattr(enum, name))
                break
        else:
            raise AssertionError(name)
    assert max(out) == 0xC4
    return out


_NUMERIC = _numeric()
