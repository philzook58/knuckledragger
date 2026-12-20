"""Lift SLEIGH p-code ops to z3 terms over register fields and byte memory."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
from typing import Any, NamedTuple, cast

import pypcode
from pypcode import OpCode

import kdrag as kd
from kdrag import smt

from . import UnsupportedPcode, memory


def resize(x: Any, bits: int, signed: bool = False) -> Any:
    extra = bits - x.size()
    if extra < 0:
        return extract(bits - 1, 0, x)
    if extra > 0:
        return (smt.SignExt if signed else smt.ZeroExt)(extra, x)
    return x


def as_bv(x: Any, bits: int) -> Any:
    """A p-code value as a bit vector. Comparisons are kept as ``Bool`` until stored."""
    if smt.is_bool(x):
        return smt.If(x, smt.BitVecVal(1, bits), smt.BitVecVal(0, bits))
    return x


def as_bool(x: Any) -> smt.BoolRef:
    return x if smt.is_bool(x) else cast(smt.BoolRef, x != 0)


def conjoin(*xs):
    xs = [x for x in xs if not smt.is_true(x)]
    return smt.BoolVal(True) if not xs else xs[0] if len(xs) == 1 else smt.And(*xs)


def overflows(op, x, y):
    """Signed overflow of ``op``, from the result one bit wider."""
    wide = op(smt.SignExt(1, x), smt.SignExt(1, y))
    return wide != smt.SignExt(1, op(x, y))


def quotient_fits(a: Any, b: Any, bits: int, signed: bool) -> smt.BoolRef:
    """Whether ``a / b`` (truncating toward zero, ``b != 0``) fits in ``bits`` bits.

    Avoids dividing at double width, which z3 is slow to bit-blast.
    """
    if not signed:
        return smt.ULT(smt.ZeroExt(bits, a), smt.Concat(b, smt.BitVecVal(0, bits)))
    wa, wb = smt.SignExt(bits, a), smt.SignExt(bits, b)
    abs_a = smt.If(wa < 0, -wa, wa)
    abs_b = smt.If(wb < 0, -wb, wb)
    shifted = abs_b << (bits - 1)
    limit = smt.If((wa < 0) == (wb < 0), shifted, shifted + abs_b)
    return smt.ULT(abs_a, limit)


@cache
def count_bits(kind: str, n: int, bits: int) -> smt.FuncDeclRef:
    """``popcount`` or ``lzcount`` of an ``n``-bit vector, as a ``bits``-bit result."""
    x = smt.BitVec("x", n)
    if kind == "popcount":
        body = sum(
            (smt.ZeroExt(bits - 1, smt.Extract(i, i, x)) for i in range(n)),
            smt.BitVecVal(0, bits),
        )
    else:
        body = smt.BitVecVal(n, bits)
        for i in range(n):  # the highest set bit decides
            body = smt.If(
                smt.Extract(i, i, x) == 1, smt.BitVecVal(n - 1 - i, bits), body
            )
    return kd.define(kind, [x], body)


def extract(hi: int, lo: int, x: Any) -> Any:
    """``Extract``, looking through the ``Concat`` and ``ZeroExt`` of sub-register writes."""
    if lo == 0 and hi == x.size() - 1:
        return x
    if smt.is_app(x) and x.decl().name() == "concat":
        top = x.size()
        for part in x.children():
            bottom = top - part.size()
            if bottom <= lo and hi < top:
                return extract(hi - bottom, lo - bottom, part)
            top = bottom
    if smt.is_app(x) and x.decl().name() == "zero_extend":
        inner = x.arg(0)
        if hi < inner.size():
            return extract(hi, lo, inner)
        if lo >= inner.size():
            return smt.BitVecVal(0, hi - lo + 1)
    return smt.Extract(hi, lo, x)


_BINARY = {
    OpCode.INT_ADD: lambda x, y: x + y,
    OpCode.INT_SUB: lambda x, y: x - y,
    OpCode.INT_MULT: lambda x, y: x * y,
    OpCode.INT_AND: lambda x, y: x & y,
    OpCode.INT_OR: lambda x, y: x | y,
    OpCode.INT_XOR: lambda x, y: x ^ y,
    OpCode.INT_DIV: smt.UDiv,
    OpCode.INT_REM: smt.URem,
    OpCode.INT_SDIV: lambda x, y: x / y,
    OpCode.INT_SREM: smt.SRem,
}
_DIVISION = {OpCode.INT_DIV, OpCode.INT_REM, OpCode.INT_SDIV, OpCode.INT_SREM}
_QUOTIENT = {OpCode.INT_DIV: False, OpCode.INT_SDIV: True}  # signed?
_COMPARE = {
    OpCode.INT_EQUAL: lambda x, y: x == y,
    OpCode.INT_NOTEQUAL: lambda x, y: x != y,
    OpCode.INT_LESS: smt.ULT,
    OpCode.INT_LESSEQUAL: smt.ULE,
    OpCode.INT_SLESS: lambda x, y: x < y,
    OpCode.INT_SLESSEQUAL: lambda x, y: x <= y,
    OpCode.INT_CARRY: lambda x, y: smt.ULT(x + y, x),
    OpCode.INT_SCARRY: lambda x, y: overflows(lambda a, b: a + b, x, y),
    OpCode.INT_SBORROW: lambda x, y: overflows(lambda a, b: a - b, x, y),
}
_SHIFT = {
    OpCode.INT_LEFT: lambda x, y: x << y,
    OpCode.INT_RIGHT: smt.LShR,
    OpCode.INT_SRIGHT: lambda x, y: x >> y,
}
_BOOL = {OpCode.BOOL_AND: smt.And, OpCode.BOOL_OR: smt.Or, OpCode.BOOL_XOR: smt.Xor}
_BRANCHES = {OpCode.BRANCH, OpCode.CBRANCH, OpCode.CALL}
_INDIRECT = {OpCode.BRANCHIND, OpCode.CALLIND, OpCode.RETURN}


def relative(target) -> int:
    """A p-code-relative branch: the signed number of ops to skip."""
    return target.offset - 2**64 if target.offset >= 2**63 else target.offset


@dataclass
class PathValues:
    """The values of one p-code path: register fields, temporaries, memory."""

    regs: dict[str, smt.ExprRef]
    unique: dict[int, tuple[int, smt.ExprRef]]
    mem: smt.ExprRef

    def copy(self) -> PathValues:
        return PathValues(dict(self.regs), dict(self.unique), self.mem)


class Flow(NamedTuple):
    """What ``Lifter.scan`` finds in one instruction's p-code."""

    targets: tuple[int, ...]
    falls_through: bool
    indirect: bool
    call: bool
    registers: set[str]


def merge_paths(
    paths: list[tuple[smt.BoolRef, PathValues]],
) -> tuple[smt.BoolRef, PathValues]:
    """Join paths that reach the same p-code op, with ``If`` on their conditions."""
    if len(paths) == 1:
        return paths[0]

    def pick(values):
        first = values[0]
        if all(v.eq(first) for v in values):
            return first
        if any(smt.is_bool(v) for v in values) and not all(
            smt.is_bool(v) for v in values
        ):
            values = [as_bv(v, 8) for v in values]
        result = values[-1]
        for (c, _), v in zip(reversed(paths[:-1]), reversed(values[:-1])):
            result = smt.If(c, v, result)
        return result

    envs = [e for _, e in paths]
    regs = {k: pick([e.regs[k] for e in envs]) for k in envs[0].regs}
    keys = set.intersection(*(set(e.unique) for e in envs))
    unique = {}
    for k in keys:
        sizes = {e.unique[k][0] for e in envs}
        if len(sizes) == 1:
            unique[k] = (sizes.pop(), pick([e.unique[k][1] for e in envs]))
    mem = pick([e.mem for e in envs])
    return smt.Or(*(c for c, _ in paths)), PathValues(regs, unique, mem)


class Lifter:
    def __init__(self, langid: str, image: Mapping[int, bytes]):
        self.ctx = pypcode.Context(langid)
        attrib = self.ctx.language.ldef.attrib
        if attrib["endian"] != "little":
            raise UnsupportedPcode(f"{langid}: big-endian languages")
        self.addr_bits = int(attrib["size"])
        pspec = self.ctx.language.pspec
        pc = None if pspec is None else pspec.find(".//programcounter")
        if pc is None:
            raise UnsupportedPcode(f"{langid}: no programcounter in the pspec")
        self.pc_name = pc.attrib["register"]
        # x86 DIV and IDIV divide at double width and keep the low half, and
        # the CPU raises #DE when the quotient does not fit (SLEIGH ignores it).
        self.quotient_overflow_faults = langid.startswith("x86:")
        self.image = image
        regs = self.ctx.registers.items()
        self.by_size = sorted(regs, key=lambda kv: (-kv[1].size, kv[1].offset, kv[0]))
        self.canonical_cache: dict[tuple[int, int], tuple[str, int, int]] = {}
        # Memory is the space instructions live in, named by the language
        # ("ram" for x86 and RISC-V, "RAM" for the 6502): set from IMARK.
        self.ram: str | None = None

    def code(self, addr: int) -> bytes:
        for base, data in self.image.items():
            if base <= addr < base + len(data):
                return data[addr - base :]
        raise KeyError(f"no code at {addr:#x}")

    def canonical(self, offset: int, size: int) -> tuple[str, int, int]:
        """The largest SLEIGH register containing the register-space bytes."""
        key = (offset, size)
        if key not in self.canonical_cache:
            for name, v in self.by_size:
                if v.offset <= offset and offset + size <= v.offset + v.size:
                    self.canonical_cache[key] = (name, v.offset, v.size)
                    break
            else:
                raise UnsupportedPcode(
                    f"register bytes {offset:#x}+{size} span registers"
                )
        return self.canonical_cache[key]

    def translate(self, addr: int):
        """Disassembly, length and p-code ops of the instruction at ``addr``."""
        code = self.code(addr)
        try:
            dis = self.ctx.disassemble(code, addr, 0, 0, 1).instructions
            ops = list(self.ctx.translate(code, addr, 0, 0, 1).ops)
        except pypcode.BadDataError as e:
            raise UnsupportedPcode(f"cannot decode the instruction at {addr:#x}: {e}")
        if not dis:
            raise UnsupportedPcode(f"cannot decode the instruction at {addr:#x}")
        insn = dis[0]
        if sum(op.opcode == OpCode.IMARK for op in ops) != 1:
            raise UnsupportedPcode(f"{addr:#x}: expected one IMARK (delay slots?)")
        self.ram = ops[0].inputs[0].space.name
        return f"{insn.mnem} {insn.body}".strip(), insn.length, ops[1:]

    def scan(self, addr: int, ops: list[pypcode.PcodeOp]) -> Flow:
        """Static successors of one instruction, and the registers it uses."""
        targets, indirect, call, regs = [], False, False, set()
        reaches_end = {0}  # op indices reachable within the instruction
        for i, op in enumerate(ops):
            for v in [*op.inputs, op.output]:
                if v is not None and v.space.name == "register":
                    regs.add(self.canonical(v.offset, v.size)[0])
            if i not in reaches_end:
                continue
            code = op.opcode
            if code in _BRANCHES:
                target = op.inputs[0]
                if target.space.name == "const":
                    if relative(target) <= 0:
                        raise UnsupportedPcode(f"{addr:#x}: backward p-code branch")
                    reaches_end.add(i + relative(target))
                else:
                    targets.append(target.offset)
                call |= code == OpCode.CALL
                if code == OpCode.CBRANCH:
                    reaches_end.add(i + 1)
            elif code in _INDIRECT:
                indirect = True
                call |= code == OpCode.CALLIND
            elif code != OpCode.CALLOTHER:  # a CALLOTHER faults: no successor
                reaches_end.add(i + 1)
        return Flow(tuple(targets), len(ops) in reaches_end, indirect, call, regs)

    def read(self, env: PathValues, v) -> smt.ExprRef:
        space, bits = v.space.name, 8 * v.size
        if space == "const":
            return smt.BitVecVal(v.offset, bits)
        if space == "unique":
            if v.offset not in env.unique:
                raise UnsupportedPcode(f"read of unset unique[{v.offset:#x}]")
            size, value = env.unique[v.offset]
            if size == v.size:
                return value
            if v.size < size:
                return extract(bits - 1, 0, as_bv(value, 8 * size))
            raise UnsupportedPcode(f"unique[{v.offset:#x}] read wider than written")
        if space == "register":
            name, base, size = self.canonical(v.offset, v.size)
            value = env.regs[name]
            if size == v.size:
                return value
            lo = 8 * (v.offset - base)
            return extract(lo + bits - 1, lo, value)
        if space == self.ram:
            addr = smt.BitVecVal(v.offset, self.addr_bits)
            return memory.read(env.mem, addr, v.size)
        raise UnsupportedPcode(f"varnode in space {space}")

    def write(self, env: PathValues, v, value: smt.ExprRef) -> None:
        space, bits = v.space.name, 8 * v.size
        if space == "unique":
            env.unique[v.offset] = (v.size, value)
        elif space == "register":
            name, base, size = self.canonical(v.offset, v.size)
            value = as_bv(value, bits)
            if size == v.size:
                env.regs[name] = value
                return
            old, lo = env.regs[name], 8 * (v.offset - base)
            parts = []
            if lo + bits < 8 * size:
                parts.append(extract(8 * size - 1, lo + bits, old))
            parts.append(value)
            if lo > 0:
                parts.append(extract(lo - 1, 0, old))
            env.regs[name] = smt.Concat(*parts) if len(parts) > 1 else parts[0]
        elif space == self.ram:
            addr = smt.BitVecVal(v.offset, self.addr_bits)
            env.mem = memory.write(env.mem, addr, as_bv(value, bits))
        else:
            raise UnsupportedPcode(f"write to space {space}")

    def execute(self, addr, length, ops, env0):
        """Run one instruction's p-code on ``env0``.

        Returns ``(exits, faults)``: ``exits`` lists ``(path, env, next_pc)``
        and ``faults`` the paths on which p-code is undefined.
        """
        pending: dict[int, list] = {0: [(smt.BoolVal(True), env0)]}
        exits, faults = [], []
        # unique offsets holding a quotient: (dividend, divisor, signed)
        quotients: dict[int, tuple[Any, Any, bool]] = {}
        for i, op in enumerate(ops):
            if i not in pending:
                continue
            path, env = merge_paths(pending.pop(i))
            env = env.copy()
            next_op = i + 1
            code = op.opcode
            inputs = (
                [self.read(env, v) for v in op.inputs]
                if code not in (_BRANCHES | {OpCode.LOAD, OpCode.STORE})
                else []
            )
            out = op.output
            if out is not None and out.space.name == "unique":
                quotients.pop(out.offset, None)
            if code in _BRANCHES:
                target = op.inputs[0]
                cond = (
                    as_bool(self.read(env, op.inputs[1]))
                    if code == OpCode.CBRANCH
                    else smt.BoolVal(True)
                )
                taken = conjoin(path, cond)
                if target.space.name == "const":
                    pending.setdefault(i + relative(target), []).append((taken, env))
                else:
                    pc = smt.BitVecVal(target.offset, self.addr_bits)
                    exits.append((taken, env, pc))
                if code != OpCode.CBRANCH:
                    continue
                path = conjoin(path, smt.Not(cond))
            elif code in _INDIRECT:
                exits.append((path, env, resize(as_bv(inputs[0], 8), self.addr_bits)))
                continue
            elif code in (OpCode.LOAD, OpCode.STORE):
                space = op.inputs[0].getSpaceFromConst()
                if space.name != self.ram:
                    raise UnsupportedPcode(
                        f"{pretty_op(op)}: memory space {space.name}"
                    )
                a = resize(self.read(env, op.inputs[1]), self.addr_bits)
                if code == OpCode.LOAD:
                    self.write(env, out, memory.read(env.mem, a, out.size))
                else:
                    v = as_bv(self.read(env, op.inputs[2]), 8 * op.inputs[2].size)
                    env.mem = memory.write(env.mem, a, v)
            elif code == OpCode.COPY:
                self.write(env, out, inputs[0])
            elif code in _BINARY:
                x, y = (as_bv(a, 8 * out.size) for a in inputs)
                if code in _DIVISION:
                    faults.append(conjoin(path, y == 0))
                if code in _QUOTIENT and out.space.name == "unique":
                    quotients[out.offset] = (x, y, _QUOTIENT[code])
                self.write(env, out, _BINARY[code](x, y))
            elif code in _COMPARE:
                x, y = inputs
                both_bool = smt.is_bool(x) and smt.is_bool(y)
                if not (both_bool and code in (OpCode.INT_EQUAL, OpCode.INT_NOTEQUAL)):
                    n = 8 * op.inputs[0].size
                    x, y = as_bv(x, n), as_bv(y, n)
                self.write(env, out, _COMPARE[code](x, y))
            elif code in _SHIFT:
                # at the width of the output; the shift amount may be wider
                x = as_bv(inputs[0], 8 * out.size)
                y = as_bv(inputs[1], 8 * op.inputs[1].size)
                w = max(x.size(), y.size())
                wide = _SHIFT[code](
                    resize(x, w, code == OpCode.INT_SRIGHT), resize(y, w)
                )
                self.write(env, out, smt.Extract(x.size() - 1, 0, wide))
            elif code == OpCode.BOOL_NEGATE:
                self.write(env, out, smt.Not(as_bool(inputs[0])))
            elif code in _BOOL:
                self.write(
                    env, out, _BOOL[code](as_bool(inputs[0]), as_bool(inputs[1]))
                )
            elif code == OpCode.INT_NEGATE:
                self.write(env, out, ~as_bv(inputs[0], 8 * out.size))
            elif code == OpCode.INT_2COMP:
                self.write(env, out, -as_bv(inputs[0], 8 * out.size))
            elif code in (OpCode.INT_ZEXT, OpCode.INT_SEXT):
                x = as_bv(inputs[0], 8 * op.inputs[0].size)
                self.write(env, out, resize(x, 8 * out.size, code == OpCode.INT_SEXT))
            elif code == OpCode.PIECE:
                hi = as_bv(inputs[0], 8 * op.inputs[0].size)
                lo = as_bv(inputs[1], 8 * op.inputs[1].size)
                self.write(env, out, smt.Concat(hi, lo))
            elif code == OpCode.SUBPIECE:
                x = as_bv(inputs[0], 8 * op.inputs[0].size)
                lo = 8 * op.inputs[1].offset
                src = op.inputs[0]
                if (
                    self.quotient_overflow_faults
                    and lo == 0
                    and out.size < src.size
                    and src.space.name == "unique"
                    and src.offset in quotients
                ):
                    a, b, signed = quotients[src.offset]
                    faults.append(
                        conjoin(
                            path, smt.Not(quotient_fits(a, b, 8 * out.size, signed))
                        )
                    )
                if lo >= 8 * op.inputs[0].size:
                    self.write(env, out, smt.BitVecVal(0, 8 * out.size))
                else:
                    hi = min(lo + 8 * out.size, 8 * op.inputs[0].size) - 1
                    self.write(env, out, resize(extract(hi, lo, x), 8 * out.size))
            elif code in (OpCode.POPCOUNT, OpCode.LZCOUNT):
                n = 8 * op.inputs[0].size
                f = count_bits(code.name.lower(), n, 8 * out.size)
                self.write(env, out, f(as_bv(inputs[0], n)))
            elif code == OpCode.CALLOTHER:
                # A user-defined op has no p-code semantics: fault, so that a
                # proof must show this path is not taken.
                faults.append(path)
                continue
            else:
                raise UnsupportedPcode(f"{addr:#x}: {pretty_op(op)}")
            pending.setdefault(next_op, []).append((path, env))
        if len(ops) in pending:
            path, env = merge_paths(pending.pop(len(ops)))
            exits.append((path, env, smt.BitVecVal(addr + length, self.addr_bits)))
        if pending:
            raise UnsupportedPcode(f"{addr:#x}: p-code branch past the end")
        return exits, faults


def pretty_op(op) -> str:
    return pypcode.PcodePrettyPrinter.fmt_op(op)
