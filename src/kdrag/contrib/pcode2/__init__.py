"""Reflect SLEIGH p-code of machine code into ordinary Knuckledragger definitions.

``reflect`` lifts every instruction reachable from ``entries`` with pypcode
and defines, for a program named ``name``:

- ``State``: one bit-vector field per SLEIGH register the code touches, a
  whole register each (``EAX`` is a slice of the ``RAX`` field), and ``mem``,
  a byte array. The program counter register's field is the PC.
- ``name.insn_<addr>(s)``: the state after the instruction at ``addr``.
  ``name.fault_<addr>(s)``: p-code is undefined there (division by zero, or
  a ``CALLOTHER`` user-defined op such as ``syscall``).
- ``name.block_<addr>(s)``: the instructions of a basic block, composed.
- ``name.next(s)``: the state after the block at ``s``'s PC. A state halts
  when its PC is not at a block, or the block faults; then ``next(s) = s``.
  ``run(n, s)`` takes ``n`` steps.

``Program.valid_nf`` states partial correctness without failure.
``kdrag.contrib.pcode2.proof`` proves it from facts at each block.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from functools import cache
from typing import Any, cast

import pypcode
from pypcode import OpCode

import kdrag as kd
from kdrag import smt
from kdrag.printers.pretty import pretty_expr

from . import abi, memory


class UnsupportedPcode(NotImplementedError):
    """The code uses a p-code feature outside the reflected fragment."""


@dataclass(frozen=True)
class Instruction:
    """One machine instruction, its raw p-code, and its definitions."""

    address: int
    length: int
    text: str
    pcode: tuple[str, ...]
    exec: smt.FuncDeclRef
    fault: smt.FuncDeclRef | None
    targets: tuple[int, ...]
    """Constant branch and call targets."""
    falls_through: bool
    indirect: bool
    """May jump to a computed address (``RETURN``, ``BRANCHIND``, ``CALLIND``)."""
    call: bool
    userops: tuple[str, ...]
    """``CALLOTHER`` ops. They have no p-code semantics, so they fault."""
    writes: frozenset[str]
    """The fields it may change, including ``mem``."""

    @property
    def next(self) -> int:
        return self.address + self.length


@dataclass(frozen=True)
class Block:
    """A basic block. ``exec`` composes its instructions; ``fault`` is any of theirs."""

    address: int
    instructions: tuple[Instruction, ...]
    exec: smt.FuncDeclRef
    fault: smt.FuncDeclRef | None

    @property
    def successors(self) -> tuple[int, ...]:
        """Constant addresses the block can continue at."""
        last = self.instructions[-1]
        return last.targets + ((last.next,) if last.falls_through else ())

    @property
    def indirect(self) -> bool:
        """The block can also continue at a computed address."""
        return self.instructions[-1].indirect


@dataclass(frozen=True)
class Program:
    """Reflected instructions, blocks, and the transition system they define."""

    name: str
    langid: str
    State: smt.DatatypeSortRef
    registers: dict[str, smt.FuncDeclRef]
    """Field accessors by SLEIGH register name, including the PC."""
    pc: smt.FuncDeclRef
    mem: smt.FuncDeclRef
    addr_bits: int
    little_endian: bool
    instructions: dict[int, Instruction]
    blocks: dict[int, Block]
    next: smt.FuncDeclRef
    run: smt.FuncDeclRef
    """``run(n, s)``: ``next`` applied ``n`` times."""
    halted: smt.FuncDeclRef
    in_code: smt.FuncDeclRef
    """``in_code(addr)``: ``addr`` is the address of a reflected block."""
    symbols: dict[str, int] = field(default_factory=dict)
    """Labels from the binary, for ``address``."""

    def __getitem__(self, register: str) -> smt.FuncDeclRef:
        return self.registers[register]

    def untouched(self, s0: smt.ExprRef, s: smt.ExprRef) -> smt.BoolRef:
        """The fields no reflected instruction writes are as in ``s0``."""
        written = set().union(*(i.writes for i in self.instructions.values()))
        fields = {**self.registers, "mem": self.mem}
        return smt.And(*(f(s) == f(s0) for n, f in fields.items() if n not in written))

    def address(self, label: str | int) -> int:
        """The address of a label, such as ``".loop"``. Integers pass through."""
        if isinstance(label, int):
            return label
        if label not in self.symbols:
            raise KeyError(f"no label {label!r} in {self.name}")
        return self.symbols[label]

    def at_block(self, addr: smt.ExprRef) -> smt.BoolRef:
        """``addr`` is the address of a reflected block."""
        return smt.Or(*(addr == a for a in self.blocks))

    def load(self, s: smt.ExprRef, addr: smt.BitVecRef, nbytes: int) -> smt.ExprRef:
        """Read ``nbytes`` of memory in state ``s``, in the program's byte order."""
        return memory.read(self.mem(s), addr, nbytes, self.little_endian)

    def unchanged(
        self, s: smt.ExprRef, t: smt.ExprRef, may_change: Iterable[str] = ()
    ) -> smt.BoolRef:
        """Every register outside ``may_change``, other than the PC, is equal in ``s`` and ``t``.

        The frame part of s2n-bignum's ``MAYCHANGE``. Memory is stated separately.
        """
        skip = set(may_change) | {self.pc.name()}
        unknown = skip - set(self.registers)
        if unknown:
            raise KeyError(f"not a field of {self.State}: {sorted(unknown)}")
        return smt.And(
            *(f(t) == f(s) for n, f in self.registers.items() if n not in skip)
        )

    def valid_nf(
        self,
        requires: Callable[[smt.ExprRef], smt.BoolRef],
        ensures: Callable[[smt.ExprRef, smt.ExprRef], smt.BoolRef],
        exit: Callable[[smt.ExprRef], smt.ExprRef],
    ) -> smt.QuantifierRef:
        """Partial correctness without failure (AutoCorres ``validNF``).

        For every initial state ``s0`` with ``requires(s0)`` and an ``exit(s0)``
        outside the reflected blocks, every halted state ``run(n, s0)`` is at
        ``exit(s0)`` and satisfies ``ensures(s0, run(n, s0))``. Faults, and
        jumps to code that was not reflected, halt at another PC, so they
        violate it.
        """
        s0, t = smt.Consts("s0 t", self.State)
        n = smt.Int("n")
        return smt.ForAll(
            [s0],
            smt.Implies(
                smt.And(requires(s0), smt.Not(self.in_code(exit(s0)))),
                smt.ForAll(
                    [n, t],
                    t == self.run(n, s0),
                    self.halted(t),
                    smt.And(self.pc(t) == exit(s0), ensures(s0, t)),
                ),
            ),
        )

    def state(self, **fields) -> smt.ExprRef:
        """A state with the given field values. Other fields default to zero."""
        values = []
        for i in range(self.State.constructor(0).arity()):
            acc = self.State.accessor(0, i)
            v = fields.pop(acc.name(), None)
            sort = acc.range()
            if v is None:
                v = _zero(sort)
            elif isinstance(v, int):
                v = smt.BitVecVal(v, sort.size())
            elif isinstance(v, (bytes, dict)):
                v = _memory(v, sort)
            values.append(v)
        if fields:
            raise KeyError(f"not a field of {self.State}: {sorted(fields)}")
        return self.State.constructor(0)(*values)

    def execute(self, s: smt.ExprRef, fuel: int = 1000) -> smt.ExprRef:
        """Execute a concrete state by unfolding definitions until it halts.

        Raises ``RuntimeError`` if ``fuel`` blocks are not enough.
        """
        for _ in range(fuel):
            pc = smt.simplify(self.pc(s))
            if not smt.is_bv_value(pc):
                raise ValueError(f"PC is not concrete: {pc}")
            block = self.blocks.get(pc.as_long())
            if block is None:
                return s
            if block.fault is not None and smt.is_true(_eval(block.fault(s))):
                return s
            s = _eval(block.exec(s))
        raise RuntimeError(f"{self.name} did not halt within {fuel} blocks")

    def pretty(self, width: int = 80) -> str:
        """Each block: its instructions and their definitions."""
        s = smt.Const("s", self.State)
        lines = []
        for addr, block in self.blocks.items():
            lines.append(f"block {addr:#x}:")
            for insn in block.instructions:
                lines.append(f"  {insn.address:#x}: {insn.text}")
                for f, label in ((insn.exec, ""), (insn.fault, "fault: ")):
                    if f is not None:
                        body = _unfold_once(f, s)
                        text = label + pretty_expr(body, width=width - 6)
                        lines.extend("      " + line for line in text.splitlines())
        return "\n".join(lines)


def _unfold_once(f: smt.FuncDeclRef, *args) -> smt.ExprRef:
    """The body of definition ``f`` at ``args``."""
    defn = cast(smt.QuantifierRef, kd.kernel.defns[f].ax.thm)
    return smt.substitute_vars(defn.body().arg(1), *reversed(args))


def _eval(e: smt.ExprRef) -> smt.ExprRef:
    """Unfold every definition, then simplify (for concrete execution)."""
    while True:
        e1 = smt.simplify(kd.rewrite.unfold(e))
        if e1.eq(e):
            return e
        e = e1


def _zero(sort):
    if isinstance(sort, smt.BitVecSortRef):
        return smt.BitVecVal(0, sort.size())
    if isinstance(sort, smt.ArraySortRef):
        return smt.K(sort.domain(), _zero(sort.range()))
    raise ValueError(f"no zero for {sort}")


def _memory(contents, sort):
    if isinstance(contents, bytes):
        contents = {0: contents}
    mem = _zero(sort)
    w = sort.domain().size()
    for base, data in contents.items():
        for i, byte in enumerate(data):
            mem = smt.Store(mem, smt.BitVecVal(base + i, w), smt.BitVecVal(byte, 8))
    return mem


# Lifting


def _resize(x: Any, bits: int, signed: bool = False) -> Any:
    extra = bits - x.size()
    if extra < 0:
        return _extract(bits - 1, 0, x)
    if extra > 0:
        return (smt.SignExt if signed else smt.ZeroExt)(extra, x)
    return x


def _bv(x: Any, bits: int) -> Any:
    """A p-code value as a bit vector. Comparisons are kept as ``Bool`` until stored."""
    if smt.is_bool(x):
        return smt.If(x, smt.BitVecVal(1, bits), smt.BitVecVal(0, bits))
    return x


def _cond(x: Any) -> smt.BoolRef:
    return x if smt.is_bool(x) else cast(smt.BoolRef, x != 0)


def _and(*xs):
    xs = [x for x in xs if not smt.is_true(x)]
    return smt.BoolVal(True) if not xs else xs[0] if len(xs) == 1 else smt.And(*xs)


def _shift(op, x, amount, arith=False):
    """``x << amount`` etc. at the width of ``x``; ``amount`` may be wider."""
    w = max(x.size(), amount.size())
    return smt.Extract(x.size() - 1, 0, op(_resize(x, w, arith), _resize(amount, w)))


def _overflows(op, x, y):
    """Signed overflow of ``op``, from the result one bit wider."""
    wide = op(smt.SignExt(1, x), smt.SignExt(1, y))
    return wide != smt.SignExt(1, op(x, y))


@cache
def _count(kind: str, n: int, bits: int) -> smt.FuncDeclRef:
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


def _extract(hi: int, lo: int, x: Any) -> Any:
    """``Extract``, looking through the ``Concat`` and ``ZeroExt`` of sub-register writes."""
    if lo == 0 and hi == x.size() - 1:
        return x
    if smt.is_app(x) and x.decl().name() == "concat":
        top = x.size()
        for part in x.children():
            bottom = top - part.size()
            if bottom <= lo and hi < top:
                return _extract(hi - bottom, lo - bottom, part)
            top = bottom
    if smt.is_app(x) and x.decl().name() == "zero_extend":
        inner = x.arg(0)
        if hi < inner.size():
            return _extract(hi, lo, inner)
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
_COMPARE = {
    OpCode.INT_EQUAL: lambda x, y: x == y,
    OpCode.INT_NOTEQUAL: lambda x, y: x != y,
    OpCode.INT_LESS: smt.ULT,
    OpCode.INT_LESSEQUAL: smt.ULE,
    OpCode.INT_SLESS: lambda x, y: x < y,
    OpCode.INT_SLESSEQUAL: lambda x, y: x <= y,
    OpCode.INT_CARRY: lambda x, y: smt.ULT(x + y, x),
    OpCode.INT_SCARRY: lambda x, y: _overflows(lambda a, b: a + b, x, y),
    OpCode.INT_SBORROW: lambda x, y: _overflows(lambda a, b: a - b, x, y),
}
_BRANCHES = {OpCode.BRANCH, OpCode.CBRANCH, OpCode.CALL}
_INDIRECT = {OpCode.BRANCHIND, OpCode.CALLIND, OpCode.RETURN}


class _Env:
    """The values of one p-code path: register fields, temporaries, memory."""

    def __init__(self, regs, unique, mem):
        self.regs, self.unique, self.mem = regs, unique, mem

    def copy(self):
        return _Env(dict(self.regs), dict(self.unique), self.mem)


def _merge(paths: list[tuple[smt.BoolRef, _Env]]) -> tuple[smt.BoolRef, _Env]:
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
            values = [_bv(v, 8) for v in values]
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
    return smt.Or(*(c for c, _ in paths)), _Env(regs, unique, mem)


class _Lifter:
    def __init__(self, langid: str, image: Mapping[int, bytes]):
        self.langid = langid
        self.ctx = pypcode.Context(langid)
        attrib = self.ctx.language.ldef.attrib
        if attrib["endian"] != "little":
            raise UnsupportedPcode(f"{langid}: big-endian languages")
        self.le = True
        self.addr_bits = int(attrib["size"])
        pspec = self.ctx.language.pspec
        pc = None if pspec is None else pspec.find(".//programcounter")
        if pc is None:
            raise UnsupportedPcode(f"{langid}: no programcounter in the pspec")
        self.pc_name = pc.attrib["register"]
        self.image = image
        regs = self.ctx.registers.items()
        self.by_size = sorted(regs, key=lambda kv: (-kv[1].size, kv[1].offset, kv[0]))
        self.canonical_cache: dict[tuple[int, int], tuple[str, int, int]] = {}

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
        dis = self.ctx.disassemble(code, addr, 0, 0, 1).instructions
        if not dis:
            raise UnsupportedPcode(f"cannot decode the instruction at {addr:#x}")
        insn = dis[0]
        ops = list(self.ctx.translate(code, addr, 0, 0, 1).ops)
        if sum(op.opcode == OpCode.IMARK for op in ops) != 1:
            raise UnsupportedPcode(f"{addr:#x}: expected one IMARK (delay slots?)")
        return f"{insn.mnem} {insn.body}".strip(), insn.length, ops[1:]

    def scan(self, addr, ops):
        """Static successors of one instruction, and the registers it uses."""
        targets, indirect, call, regs, userops = [], False, False, set(), []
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
                    rel = (
                        target.offset
                        if target.offset < 2**63
                        else target.offset - 2**64
                    )
                    if rel <= 0:
                        raise UnsupportedPcode(f"{addr:#x}: backward p-code branch")
                    reaches_end.add(i + rel)
                else:
                    targets.append(target.offset)
                call |= code == OpCode.CALL
                if code == OpCode.CBRANCH:
                    reaches_end.add(i + 1)
            elif code in _INDIRECT:
                indirect = True
                call |= code == OpCode.CALLIND
            elif code == OpCode.CALLOTHER:
                userops.append(op.inputs[0].getUserDefinedOpName())
            else:
                reaches_end.add(i + 1)
        return tuple(targets), len(ops) in reaches_end, indirect, call, regs, userops

    def read(self, env: _Env, v) -> smt.ExprRef:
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
                return _extract(bits - 1, 0, _bv(value, 8 * size))
            raise UnsupportedPcode(f"unique[{v.offset:#x}] read wider than written")
        if space == "register":
            name, base, size = self.canonical(v.offset, v.size)
            value = env.regs[name]
            if size == v.size:
                return value
            lo = 8 * (v.offset - base)
            return _extract(lo + bits - 1, lo, value)
        if space == "ram":
            addr = smt.BitVecVal(v.offset, self.addr_bits)
            return memory.read(env.mem, addr, v.size, self.le)
        raise UnsupportedPcode(f"varnode in space {space}")

    def write(self, env: _Env, v, value: smt.ExprRef) -> None:
        space, bits = v.space.name, 8 * v.size
        if space == "unique":
            env.unique[v.offset] = (v.size, value)
        elif space == "register":
            name, base, size = self.canonical(v.offset, v.size)
            value = _bv(value, bits)
            if size == v.size:
                env.regs[name] = value
                return
            old, lo = env.regs[name], 8 * (v.offset - base)
            parts = []
            if lo + bits < 8 * size:
                parts.append(_extract(8 * size - 1, lo + bits, old))
            parts.append(value)
            if lo > 0:
                parts.append(_extract(lo - 1, 0, old))
            env.regs[name] = smt.Concat(*parts) if len(parts) > 1 else parts[0]
        elif space == "ram":
            addr = smt.BitVecVal(v.offset, self.addr_bits)
            env.mem = memory.write(env.mem, addr, _bv(value, bits), self.le)
        else:
            raise UnsupportedPcode(f"write to space {space}")

    def ram_space(self, op):
        space = op.inputs[0].getSpaceFromConst()
        if space.name != "ram":
            raise UnsupportedPcode(f"{pretty_op(op)}: memory space {space.name}")

    def execute(self, addr, length, ops, env0):
        """Run one instruction's p-code on ``env0``.

        Returns ``(exits, faults)``: ``exits`` lists ``(path, env, next_pc)``
        and ``faults`` the paths on which p-code is undefined.
        """
        pending: dict[int, list] = {0: [(smt.BoolVal(True), env0)]}
        exits, faults = [], []
        for i, op in enumerate(ops):
            if i not in pending:
                continue
            path, env = _merge(pending.pop(i))
            env = env.copy()
            nxt = i + 1
            code = op.opcode
            ins = (
                [self.read(env, v) for v in op.inputs]
                if code not in (_BRANCHES | {OpCode.LOAD, OpCode.STORE})
                else []
            )
            out = op.output
            if code in _BRANCHES:
                target = op.inputs[0]
                cond = (
                    _cond(self.read(env, op.inputs[1]))
                    if code == OpCode.CBRANCH
                    else smt.BoolVal(True)
                )
                taken = _and(path, cond)
                if target.space.name == "const":
                    rel = (
                        target.offset
                        if target.offset < 2**63
                        else target.offset - 2**64
                    )
                    pending.setdefault(i + rel, []).append((taken, env))
                else:
                    pc = smt.BitVecVal(target.offset, self.addr_bits)
                    exits.append((taken, env, pc))
                if code != OpCode.CBRANCH:
                    continue
                path = _and(path, smt.Not(cond))
            elif code in _INDIRECT:
                exits.append((path, env, _resize(_bv(ins[0], 8), self.addr_bits)))
                continue
            elif code == OpCode.LOAD:
                self.ram_space(op)
                a = _resize(self.read(env, op.inputs[1]), self.addr_bits)
                self.write(env, out, memory.read(env.mem, a, out.size, self.le))
            elif code == OpCode.STORE:
                self.ram_space(op)
                a = _resize(self.read(env, op.inputs[1]), self.addr_bits)
                v = _bv(self.read(env, op.inputs[2]), 8 * op.inputs[2].size)
                env.mem = memory.write(env.mem, a, v, self.le)
            elif code == OpCode.COPY:
                self.write(env, out, ins[0])
            elif code in _BINARY:
                x, y = (_bv(a, 8 * out.size) for a in ins)
                if code in _DIVISION:
                    faults.append(_and(path, y == 0))
                self.write(env, out, _BINARY[code](x, y))
            elif code in _COMPARE:
                x, y = ins
                both_bool = smt.is_bool(x) and smt.is_bool(y)
                if not (both_bool and code in (OpCode.INT_EQUAL, OpCode.INT_NOTEQUAL)):
                    n = 8 * op.inputs[0].size
                    x, y = _bv(x, n), _bv(y, n)
                self.write(env, out, _COMPARE[code](x, y))
            elif code in (OpCode.INT_LEFT, OpCode.INT_RIGHT, OpCode.INT_SRIGHT):
                x = _bv(ins[0], 8 * out.size)
                y = _bv(ins[1], 8 * op.inputs[1].size)
                f = {
                    OpCode.INT_LEFT: lambda a, b: a << b,
                    OpCode.INT_RIGHT: smt.LShR,
                    OpCode.INT_SRIGHT: lambda a, b: a >> b,
                }[code]
                self.write(env, out, _shift(f, x, y, code == OpCode.INT_SRIGHT))
            elif code == OpCode.BOOL_NEGATE:
                self.write(env, out, smt.Not(_cond(ins[0])))
            elif code == OpCode.BOOL_AND:
                self.write(env, out, smt.And(_cond(ins[0]), _cond(ins[1])))
            elif code == OpCode.BOOL_OR:
                self.write(env, out, smt.Or(_cond(ins[0]), _cond(ins[1])))
            elif code == OpCode.BOOL_XOR:
                self.write(env, out, smt.Xor(_cond(ins[0]), _cond(ins[1])))
            elif code == OpCode.INT_NEGATE:
                self.write(env, out, ~_bv(ins[0], 8 * out.size))
            elif code == OpCode.INT_2COMP:
                self.write(env, out, -_bv(ins[0], 8 * out.size))
            elif code in (OpCode.INT_ZEXT, OpCode.INT_SEXT):
                x = _bv(ins[0], 8 * op.inputs[0].size)
                self.write(env, out, _resize(x, 8 * out.size, code == OpCode.INT_SEXT))
            elif code == OpCode.PIECE:
                hi = _bv(ins[0], 8 * op.inputs[0].size)
                lo = _bv(ins[1], 8 * op.inputs[1].size)
                self.write(env, out, smt.Concat(hi, lo))
            elif code == OpCode.SUBPIECE:
                x = _bv(ins[0], 8 * op.inputs[0].size)
                lo = 8 * op.inputs[1].offset
                if lo >= 8 * op.inputs[0].size:
                    self.write(env, out, smt.BitVecVal(0, 8 * out.size))
                else:
                    hi = min(lo + 8 * out.size, 8 * op.inputs[0].size) - 1
                    self.write(env, out, _resize(_extract(hi, lo, x), 8 * out.size))
            elif code == OpCode.POPCOUNT:
                x = _bv(ins[0], 8 * op.inputs[0].size)
                n = 8 * op.inputs[0].size
                self.write(env, out, _count("popcount", n, 8 * out.size)(x))
            elif code == OpCode.LZCOUNT:
                x = _bv(ins[0], 8 * op.inputs[0].size)
                n = 8 * op.inputs[0].size
                self.write(env, out, _count("lzcount", n, 8 * out.size)(x))
            elif code == OpCode.CALLOTHER:
                # A user-defined op has no p-code semantics: fault, so that a
                # proof must show this path is not taken.
                faults.append(path)
                continue
            else:
                raise UnsupportedPcode(f"{addr:#x}: {pretty_op(op)}")
            pending.setdefault(nxt, []).append((path, env))
        if len(ops) in pending:
            path, env = _merge(pending.pop(len(ops)))
            exits.append((path, env, smt.BitVecVal(addr + length, self.addr_bits)))
        if pending:
            raise UnsupportedPcode(f"{addr:#x}: p-code branch past the end")
        return exits, faults


def pretty_op(op) -> str:
    return pypcode.PcodePrettyPrinter.fmt_op(op)


def reflect(
    code: bytes | Mapping[int, bytes],
    langid: str,
    entries: Iterable[int | str],
    *,
    base: int = 0,
    name: str = "prog",
    registers: Iterable[str] = (),
    symbols: Mapping[str, int] = {},
) -> Program:
    """Reflect the instructions reachable from ``entries``.

    ``code`` is either bytes loaded at ``base`` or a map from load addresses
    to bytes. Constant branch and call targets inside ``code`` are followed,
    and so is the return site after a call. ``registers`` adds fields beyond
    the registers the code touches, for stating that they are preserved.
    Run ``python -m pypcode --list`` for language IDs, such as
    ``x86:LE:64:default`` or ``RISCV:LE:64:default``.

    ``name`` prefixes every definition. Reflecting the same code under the
    same name again returns the same ``Program``. ``symbols`` maps labels to
    addresses, so that ``entries`` and proofs can name labels.
    """
    image = {base: code} if isinstance(code, bytes) else dict(code)
    symbols = dict(symbols)
    entries = [symbols[e] if isinstance(e, str) else e for e in entries]
    key = (
        tuple(sorted(image.items())),
        langid,
        tuple(entries),
        tuple(registers),
        tuple(sorted(symbols.items())),
    )
    if name in _reflected:
        old_key, program = _reflected[name]
        if old_key != key:
            raise ValueError(f"{name!r} already names a different reflected program")
        return program
    lift = _Lifter(langid, image)

    # Decode everything reachable, and find the registers it uses.
    # The calling convention's registers get fields, so contracts can name them.
    abi_regs = abi.registers(langid)
    decoded, todo, used = {}, list(entries), {lift.pc_name, *registers, *abi_regs}
    while todo:
        addr = todo.pop()
        if addr in decoded:
            continue
        text, length, ops = lift.translate(addr)
        targets, falls, indirect, call, regs, userops = lift.scan(addr, ops)
        decoded[addr] = (text, length, ops, targets, falls, indirect, call, userops)
        used |= regs
        succ = list(targets) + ([addr + length] if falls or call else [])
        todo.extend(a for a in succ if _contains(image, a))
    for reg in used:
        if reg not in lift.ctx.registers:
            raise KeyError(f"{langid} has no register {reg}")

    # The state: whole registers in register-file order, then memory.
    regs = sorted(used, key=lambda n: (lift.ctx.registers[n].offset, n))
    fields = [(n, smt.BitVecSort(8 * lift.ctx.registers[n].size)) for n in regs]
    mem_sort = smt.ArraySort(smt.BitVecSort(lift.addr_bits), smt.BitVecSort(8))
    State = kd.Struct(f"{name}.State", *fields, ("mem", mem_sort))
    accessors = {
        State.accessor(0, i).name(): State.accessor(0, i)
        for i in range(len(fields) + 1)
    }
    mem = accessors.pop("mem")
    pc = accessors[lift.pc_name]
    if pc.range().size() != lift.addr_bits:
        raise UnsupportedPcode(f"{lift.pc_name} is not {lift.addr_bits} bits wide")
    s = smt.Const("s", State)

    instructions = {}
    for addr, (text, length, ops, *flow, userops) in sorted(decoded.items()):
        env = _Env({n: f(s) for n, f in accessors.items()}, {}, mem(s))
        # SLEIGH reads the PC register as the address of the current instruction.
        env.regs[lift.pc_name] = smt.BitVecVal(addr, lift.addr_bits)
        exits, faults = lift.execute(addr, length, ops, env)
        body = s  # When every path faults, the result is irrelevant.
        writes = set()
        if exits:
            _, final = _merge([(c, e) for c, e, _ in exits])
            next_pc = exits[-1][2]
            for c, _, p in reversed(exits[:-1]):
                next_pc = p if p.eq(next_pc) else smt.If(c, p, next_pc)
            final.regs[lift.pc_name] = next_pc
            for n, f in accessors.items():
                value = _bv(final.regs[n], f.range().size())
                if not value.eq(f(s)):
                    body = body.update_field(f, value)
                    writes.add(n)
            if not final.mem.eq(mem(s)):
                body = body.update_field(mem, final.mem)
                writes.add("mem")
        exec_ = kd.define(f"{name}.insn_{addr:x}", [s], body)
        fault = (
            kd.define(f"{name}.fault_{addr:x}", [s], smt.Or(*faults))
            if faults
            else None
        )
        instructions[addr] = Instruction(
            addr,
            length,
            text,
            tuple(pretty_op(op) for op in ops),
            exec_,
            fault,
            *flow,
            tuple(userops),
            frozenset(writes),
        )

    blocks = {
        a: _block(name, s, insns)
        for a, insns in _basic_blocks(instructions, entries).items()
    }
    program = _transition_system(
        name, langid, State, accessors, pc, mem, lift, instructions, blocks, symbols
    )
    _reflected[name] = (key, program)
    return program


_reflected: dict[str, tuple[tuple, Program]] = {}


def _contains(image, addr):
    return any(base <= addr < base + len(data) for base, data in image.items())


def _basic_blocks(instructions, entries):
    """Split decoded instructions at entries, branch targets and return sites."""
    ends = {
        a
        for a, i in instructions.items()
        if any(x != i.next for x in i.targets)
        or i.indirect
        or i.call
        or not i.falls_through
    }
    leaders = set(entries)
    for a in ends:
        i = instructions[a]
        leaders |= set(i.targets)
        if i.falls_through or i.call:
            leaders.add(i.next)
    blocks = {}
    for a in sorted(leaders):
        if a not in instructions:
            continue
        insns = [instructions[a]]
        while insns[-1].address not in ends and insns[-1].next not in leaders:
            if insns[-1].next not in instructions:
                break
            insns.append(instructions[insns[-1].next])
        blocks[a] = insns
    return blocks


def _block(name, s, insns) -> Block:
    if len(insns) == 1:
        return Block(insns[0].address, tuple(insns), insns[0].exec, insns[0].fault)
    state, faults = s, []
    for insn in insns:
        if insn.fault is not None:
            faults.append(insn.fault(state))
        state = insn.exec(state)
    a = insns[0].address
    exec_ = kd.define(f"{name}.block_{a:x}", [s], state)
    fault = (
        kd.define(f"{name}.blockfault_{a:x}", [s], smt.Or(*faults)) if faults else None
    )
    return Block(a, tuple(insns), exec_, fault)


def _transition_system(
    name, langid, State, accessors, pc, mem, lift, instructions, blocks, symbols
):
    s = smt.Const("s", State)

    def runs(b, x):
        return _and(
            pc(x) == b.address, *([] if b.fault is None else [smt.Not(b.fault(x))])
        )

    halted = kd.define(
        f"{name}.halted", [s], smt.Not(smt.Or(*(runs(b, s) for b in blocks.values())))
    )
    after = s
    for b in blocks.values():
        after = smt.If(runs(b, s), b.exec(s), after)
    next_ = kd.define(f"{name}.next", [s], after)
    n = smt.Int("n")
    run = smt.Function(f"{name}.run", smt.IntSort(), State, State)
    run = kd.define(f"{name}.run", [n, s], smt.If(n <= 0, s, next_(run(n - 1, s))))
    addr = smt.Const("addr", pc.range())
    in_code = kd.define(f"{name}.in_code", [addr], smt.Or(*(addr == a for a in blocks)))
    return Program(
        name,
        langid,
        State,
        accessors,
        pc,
        mem,
        lift.addr_bits,
        lift.le,
        instructions,
        blocks,
        next_,
        run,
        halted,
        in_code,
        symbols,
    )
