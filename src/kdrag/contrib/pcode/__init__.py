"""
Assembly verification via symbolic Ghidra emulator

https://github.com/NationalSecurityAgency/ghidra/blob/master/Ghidra/Features/Decompiler/src/decompile/cpp/emulate.cc
https://github.com/NationalSecurityAgency/ghidra/blob/master/Ghidra/Features/Decompiler/src/decompile/cpp/opbehavior.cc#L126

https://htmlpreview.github.io/?https://github.com/NationalSecurityAgency/ghidra/blob/Ghidra_11.3.1_build/GhidraDocs/languages/html/sleigh.html
https://htmlpreview.github.io/?https://github.com/NationalSecurityAgency/ghidra/blob/Ghidra_11.3.1_build/GhidraDocs/languages/html/pcoderef.html
"""

import pypcode
from pypcode import OpCode
import cle
import archinfo

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.pcode import bitvec as bv
import operator
from dataclasses import dataclass
from typing import Optional, NamedTuple, Callable
from collections import defaultdict

TRUE = smt.BitVecVal(1, 8)
FALSE = smt.BitVecVal(0, 8)


unop = {
    OpCode.COPY: lambda x: x,
    OpCode.INT_2COMP: operator.neg,
    OpCode.INT_NEGATE: operator.invert,
    OpCode.BOOL_NEGATE: lambda x: smt.If(x == TRUE, FALSE, TRUE),
}
binop = {
    OpCode.INT_ADD: operator.add,
    OpCode.INT_SUB: operator.sub,
    OpCode.INT_XOR: operator.xor,
    OpCode.INT_AND: operator.and_,
    OpCode.INT_OR: operator.or_,
    OpCode.INT_LEFT: operator.lshift,
    OpCode.INT_RIGHT: smt.LShR,
    OpCode.INT_SRIGHT: operator.rshift,
    OpCode.INT_MULT: operator.mul,
    OpCode.INT_DIV: smt.UDiv,
    OpCode.INT_REM: smt.URem,
    OpCode.INT_SDIV: operator.truediv,
    OpCode.INT_SREM: smt.SRem,
    OpCode.BOOL_XOR: lambda x, y: smt.If(x == y, FALSE, TRUE),
    OpCode.INT_NOTEQUAL: lambda x, y: smt.If(x != y, TRUE, FALSE),
    OpCode.INT_EQUAL: lambda x, y: smt.If(x == y, TRUE, FALSE),
    OpCode.INT_CARRY: lambda x, y: smt.If(
        smt.Not(smt.BVAddNoOverflow(x, y, signed=False)), TRUE, FALSE
    ),
    OpCode.INT_SCARRY: lambda x, y: smt.If(
        smt.Not(smt.BVAddNoOverflow(x, y, signed=True)), TRUE, FALSE
    ),
    OpCode.INT_SBORROW: lambda x, y: smt.If(
        smt.Not(smt.BVSubNoOverflow(x, y)), TRUE, FALSE
    ),
    OpCode.INT_SLESS: lambda x, y: smt.If(x < y, TRUE, FALSE),
    OpCode.INT_SLESSEQUAL: lambda x, y: smt.If(x <= y, TRUE, FALSE),
    OpCode.INT_LESS: lambda x, y: smt.If(smt.ULT(x, y), TRUE, FALSE),
    OpCode.INT_LESSEQUAL: lambda x, y: smt.If(smt.ULE(x, y), TRUE, FALSE),
    OpCode.BOOL_AND: operator.and_,
    OpCode.BOOL_OR: operator.or_,
}

_possible_bits = [8, 16, 32, 64]

BV = {bits: smt.BitVecSort(bits) for bits in _possible_bits}

MemSorts = {
    bits: smt.ArraySort(smt.BitVecSort(bits), smt.BitVecSort(8))
    for bits in _possible_bits
}
"""Memory is modelled as an array of 64-bit addresses to 8-bit values"""

MemStateSort = {
    bits: kd.Struct(
        f"MemState{bits}",
        ("ram", MemSort),
        ("register", MemSort),
        ("unique", MemSort),
        ("csreg", MemSort),
    )
    for bits, MemSort in MemSorts.items()
}

# class StateExpr(NamedTuple):
#     ctx: BinaryContext
#     expr: smt.ExprRef
#
#     def to_lambda(self) -> smt.QuantifierRef:
#         mem = smt.Const("mem", MemStateSort[self.ctx.bits])
#         memstate = MemState.Const("mem", bits=self.ctx.bits)
#         return smt.Lambda([mem], self(memstate))
#
#     def __call__(self, memstate: MemState) -> smt.ExprRef:
#         return self.ctx.substitute(memstate, self.expr)

type StateExpr = smt.ExprRef  # NewType("StateExpr", smt.ExprRef)
type StateProp = smt.BoolRef  # NewType("StateProp", smt.BoolRef)


@dataclass(frozen=True)
class _TestVarnode:
    space: str
    offset: int
    size: int

    def getRegisterName(self) -> str:
        return f"Roff{self.offset:X}_size{self.size}"


# Varnode by default has pointer identity. This makes dictionaries not work correctly.

def varnode_hash(self: pypcode.Varnode) -> int:
    return hash((self.space.name, self.offset, self.size))


pypcode.Varnode.__hash__ = varnode_hash  # type: ignore[ty:invalid-assignment]


def varnode_eq(self: pypcode.Varnode, other) -> bool:
    return (
        isinstance(other, pypcode.Varnode)
        and self.space.name == other.space.name
        and self.offset == other.offset
        and self.size == other.size
    )


pypcode.Varnode.__eq__ = varnode_eq  # type: ignore[ty:invalid-assignment]


class CachedArray(NamedTuple):
    """
    CachedArray keeps some writes unapplied to the array.

    The invariant is that anything in the cache owns that data.
    You may replace something in the cache

    >>> r1 = _TestVarnode("register", 0, 2)
    >>> e1 = _TestVarnode("register", 0, 1)
    >>> mem = CachedArray(smt.Array("mem", BV[64], BV[8]), {}, {}, 64, register=True)
    >>> mem1 = mem.store(r1, smt.BitVecVal(2, 16))
    >>> mem2 = mem1.store(e1, smt.BitVecVal(1,8))
    >>> mem2.read(e1)
    1
    >>> mem2.read(r1)
    select16le(Store(store16le(mem, &Roff0_size2, 2),
                    &Roff0_size1,
                    1),
            &Roff0_size2)
    >>> mem2.store(r1, smt.BitVecVal(3,16)).read(r1)
    3
    """

    data: smt.ArrayRef
    cache: dict[pypcode.Varnode, smt.BitVecRef]
    owner: dict[int, pypcode.Varnode]
    bits: int
    register: int = False
    le: bool = True

    def store(self, vnode: pypcode.Varnode, value: smt.BitVecRef) -> "CachedArray":
        if vnode in self.cache:
            return self._replace(cache={**self.cache, vnode: value})
        else:
            data = self.data
            offset0 = vnode.offset
            cache = self.cache.copy()
            cache[vnode] = value
            owner = self.owner.copy()
            # flush out all overlapping vnodes to data
            for i in range(vnode.size):
                vnode1 = owner.get(offset0 + i)
                if vnode1 is not None and vnode1 in cache:
                    assert vnode1 != vnode
                    for j in range(vnode1.size):
                        del owner[vnode1.offset + j]
                    if self.register:
                        offset = smt.BitVec("&" + vnode1.getRegisterName(), self.bits)
                    else:
                        offset = vnode1.offset
                    data = bv.store_concat(self.data, offset, cache[vnode1], le=self.le)
                    del cache[vnode1]
            for i in range(vnode.size):
                owner[offset0 + i] = vnode
            assert all(own in cache for own in owner.values())
            return self._replace(data=data, cache=cache, owner=owner)

    def read(self, vnode: pypcode.Varnode) -> smt.BitVecRef:
        if vnode in self.cache:
            return self.cache[vnode]
        else:
            # flush out any cached variables that may overlap to data
            offset0 = vnode.offset
            data = self.data
            owner = self.owner
            cache = self.cache
            flushed = set()
            for i in range(vnode.size):
                vnode1 = owner.get(offset0 + i)
                if vnode1 is not None and vnode1 not in flushed:
                    if self.register:
                        offset = smt.BitVec("&" + vnode1.getRegisterName(), self.bits)
                    else:
                        offset = vnode1.offset
                    data = bv.store_concat(data, offset, cache[vnode1], le=self.le)
                    flushed.add(vnode1)
            if self.register:
                offset = smt.BitVec("&" + vnode.getRegisterName(), self.bits)
            else:
                offset = vnode.offset
            return bv.select_concat(data, offset, vnode.size, le=self.le)

    def to_expr(self):
        data = self.data
        for vnode, value in self.cache.items():
            if self.register:
                offset = smt.BitVec("&" + vnode.getRegisterName(), self.bits)
            else:
                offset = vnode.offset
            data = bv.store_concat(data, offset, value, le=self.le)
        return data


class MemState(NamedTuple):
    """
    MemState is a wrapper that offers getvalue and setvalue methods

    #>>> mem.getvalue(_TestVarnode("ram", 0, 8))
    #>>> mem.setvalue(_TestVarnode("ram", 0, 8), 1)
    >>> mem = MemState.Const("mymem") #(smt.Array("mymem", BV[64], BV[8]), bits=64)

    """

    ram: smt.ArrayRef
    register: CachedArray
    unique: CachedArray
    csreg: CachedArray
    bits: int  # bitwidth of addresses
    read: smt.ArrayRef
    # write: smt.ArrayRef
    write: list[tuple[smt.BitVecRef, int]]

    @classmethod
    def Const(cls, name: str, bits: int = 64) -> "MemState":
        mem = smt.Const(name, MemStateSort[bits])
        return MemState(
            ram=mem.ram,
            register=CachedArray(mem.register, {}, bits=bits, register=True, owner={}),
            unique=CachedArray(mem.unique, {}, bits=bits, register=False, owner={}),
            csreg=CachedArray(mem.csreg, {}, bits=bits, register=False, owner={}),
            bits=bits,
            read=smt.Array(name + "_read", BV[bits], smt.BoolSort()),
            write=[],  # smt.Array(name + "_write", BV[bits], smt.BoolSort()),
        )

    def to_expr(self) -> smt.DatatypeRef:
        return MemStateSort[self.bits].mk(
            ram=self.ram,
            register=self.register,
            unique=self.unique.to_expr(),
            csreg=self.csreg.to_expr(),
        )

    def getvalue(self, vnode: pypcode.Varnode) -> smt.BitVecRef | int:
        if vnode.space.name == "const":
            return smt.BitVecVal(vnode.offset, vnode.size * 8)
        else:
            if vnode.space.name == "ram":
                return bv.select_concat(
                    self.ram, smt.BitVecVal(vnode.offset, self.bits), vnode.size
                )
            elif vnode.space.name == "register":
                return self.register.read(vnode)
            elif vnode.space.name == "unique":
                return self.unique.read(vnode)
            elif vnode.space.name == "csreg":
                return self.csreg.read(vnode)
            else:
                raise ValueError(f"Unknown memory space: {vnode.space.name}")

    def setvalue(self, vnode: pypcode.Varnode, value: smt.BitVecRef):
        offset = smt.BitVecVal(vnode.offset, self.bits)
        space = vnode.space.name
        if space == "ram":
            return self.setvalue_ram(offset, value)
        elif space == "register":
            return self._replace(register=self.register.store(vnode, value))
        elif space == "unique":
            return self._replace(unique=self.unique.store(vnode, value))
        elif space == "csreg":
            return self._replace(csreg=self.csreg.store(vnode, value))
        else:
            raise ValueError(f"Unknown memory space: {space}")

    def getvalue_ram(self, offset: smt.BitVecRef | int, size: int) -> smt.BitVecRef:
        # TODO: update read?
        return bv.select_concat(self.ram, offset, size)

    def setvalue_ram(self, offset: smt.BitVecRef | int, value: smt.BitVecRef):
        if not isinstance(offset, smt.BitVecRef):
            offset1 = smt.BitVecVal(offset, self.bits)
        else:
            offset1 = offset
        return self._replace(
            ram=bv.store_concat(self.ram, offset1, value),
            write=self.write + [(offset1, value.size())],  # fun.MultiStore(
            #     self.write, offset1, *([smt.BoolVal(True)] * value.size())
            # ),
        )

    def get_reg(self, ctx: "BinaryContext", regname: str) -> smt.BitVecRef:
        return ctx.get_reg(self, regname)

    def get_csr(self, ctx: "BinaryContext", csrname: str) -> smt.BitVecRef:
        assert ctx.ctx.language.pspec is not None
        symbol = ctx.ctx.language.pspec.find(f".//symbol[@name='{csrname}']")
        if symbol is None:
            raise KeyError(f"Unknown CSR: {csrname}")

        space, address = symbol.attrib["address"].split(":")
        if space != "csreg":
            raise ValueError(f"{csrname!r} is in {space!r}, not 'csreg'")

        size = int(symbol.attrib["size"], 0)  # Hack.
        offset = int(address, 0) * size  # Convert csreg units to byte offset

        return bv.select_concat(self.csreg.to_expr(), offset, size, le=self.csreg.le)

    def __str__(self):
        # use sexpr form which uses `let` for shared expressions.
        # Using sexpr on And expression returns both memory and ram with shared expressions lifted
        cur_ram = smt.Const("CUR_RAM", self.ram.sort())
        register = self.register.to_expr()
        cur_register = smt.Const("CUR_REGFILE", register.sort())
        return f"MemState({smt.And(cur_ram == self.ram, cur_register == register).sexpr()})"

    def __repr__(self):
        return self.__str__()


# Pure Operations


def executeUnary(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    in1 = memstate.getvalue(op.inputs[0])
    out = unop[op.opcode](in1)
    assert isinstance(out, smt.BitVecRef)
    return memstate.setvalue(op.output, out)


def executeBinary(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    in1 = memstate.getvalue(op.inputs[0])
    in2 = memstate.getvalue(op.inputs[1])
    out = binop[op.opcode](in1, in2)
    assert isinstance(out, smt.BitVecRef)
    return memstate.setvalue(op.output, out)


def executeSignExtend(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    in1 = memstate.getvalue(op.inputs[0])
    out = smt.SignExt((op.output.size - op.inputs[0].size) * 8, in1)
    return memstate.setvalue(op.output, out)


def executeZeroExtend(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    in1 = memstate.getvalue(op.inputs[0])
    out = smt.ZeroExt((op.output.size - op.inputs[0].size) * 8, in1)
    return memstate.setvalue(op.output, out)


def executeSubpiece(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    in1 = memstate.getvalue(op.inputs[0])
    assert op.inputs[1].space.name == "const"
    offset = op.inputs[1].offset * 8
    out = smt.Extract(op.output.size * 8 + offset - 1, offset, in1)
    assert out.size() == op.output.size * 8
    return memstate.setvalue(op.output, out)


def executePopcount(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    in1 = memstate.getvalue(op.inputs[0])
    assert isinstance(in1, smt.BitVecRef)
    out = bv.popcount(in1)
    outsize = op.output.size * 8
    insize = op.inputs[0].size * 8
    if outsize > insize:
        out = smt.ZeroExt(outsize - insize, out)
    elif outsize < insize:
        out = smt.Extract(outsize - 1, 0, out)
    assert out.size() == outsize
    return memstate.setvalue(op.output, out)


def executeLoad(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    assert op.output is not None
    off = memstate.getvalue(op.inputs[1])  # offset to load from
    if op.inputs[0].space.name != "const":
        raise ValueError(
            f"Expected constant space in LOAD, got {op.inputs[0].space.name}, {pretty_op(op)}"
        )
    return memstate.setvalue(op.output, memstate.getvalue_ram(off, op.output.size))


def executeStore(op: pypcode.PcodeOp, memstate: MemState) -> MemState:
    val = memstate.getvalue(op.inputs[2])  # value being stored
    assert isinstance(val, smt.BitVecRef)
    off = memstate.getvalue(op.inputs[1])  # offset to store at
    # TODO: check if space is the "ram" space
    # assert op.inputs[0].space.name == "const",
    return memstate.setvalue_ram(off, val)


def executeCBranch(op, memstate: MemState) -> smt.BoolRef | bool:
    cond = memstate.getvalue(op.inputs[1])
    return cond != 0


type PC = tuple[int, int]  # (address, pcode_pc)


def pc_of_addr(addr: int) -> PC:
    return (addr, 0)


def pretty_insn(insn: pypcode.Instruction) -> str:
    return f"{insn.addr.offset:#x}/{insn.length}: {insn.mnem} {insn.body}"


pypcode.Instruction.__repr__ = pretty_insn  # type: ignore


def pretty_op(op: pypcode.PcodeOp) -> str:
    return pypcode.PcodePrettyPrinter.fmt_op(op)


pypcode.PcodeOp.__repr__ = pretty_op  # type: ignore


@dataclass
class SimState:
    memstate: MemState
    pc: PC
    path_cond: list[smt.BoolRef]


class BinaryContext:
    """
    Almost all operations one wants to do on assembly are dependent on the binary and where it was loaded.
    BinaryContext is a class that holds the binary and provides methods to disassemble and translate instructions.
    It is the analog of an angr `Project` in some respects.

    Run `python3 -m pypcode --list` to see available langid.
    - RISCV:LE:64:default
    """

    def __init__(self, filename=None, langid="x86:LE:64:default"):
        self.pcode_cache = {}
        self.insn_cache = {}
        self.filename = None
        self.loader = None
        self.bin_hash = hash((filename, langid))
        self.ctx = pypcode.Context(langid)  # TODO: derive from cle
        ainfo = archinfo.ArchPcode(langid)
        pc: tuple[int, int] = ainfo.registers[
            "pc"
        ]  # TODO: handle different archs? Or will "pc" always work?
        for name, vnode in self.ctx.registers.items():
            if vnode.offset == pc[0] and vnode.size == pc[1]:
                self.pc = vnode
                break
        else:
            raise ValueError("Could not find PC register", pc)

        self.bits = ainfo.bits
        assert self.bits == self.pc.size * 8
        self.memory_endness = ainfo.memory_endness  # TODO
        self.register_endness = ainfo.register_endness  # TODO

        # Defintions that are used but may need to be unfolded
        # &reg is also added in load
        assert self.memory_endness in ["Iend_LE", "Iend_BE"]
        le = self.memory_endness == "Iend_LE"
        self.definitions = [
            bv.select_concats(self.bits, size, le=le) for size in [16, 32, 64]
        ]
        self.definitions.extend([bv.popcounts(size) for size in [8, 16, 32, 64]])
        self.definitions.extend(
            [bv.store_concats(self.bits, size, le=le) for size in [16, 32, 64]]
        )
        # Helpers
        self.select16 = bv.select_concats(self.bits, 16, le=le)
        self.select32 = bv.select_concats(self.bits, 32, le=le)
        self.select64 = bv.select_concats(self.bits, 64, le=le)
        self.store16 = bv.store_concats(self.bits, 16, le=le)
        self.store32 = bv.store_concats(self.bits, 32, le=le)
        self.store64 = bv.store_concats(self.bits, 64, le=le)
        if filename is not None:
            self.load(filename)

    def load(self, main_binary, **kwargs):
        """
        Load a binary file and initialize the context.
        """
        self.filename = main_binary
        self.loader = cle.loader.Loader(main_binary, **kwargs)
        # self.ctx = pypcode.Context(self.loader.arch.name) # TODO: derive from cle
        # Note: These decls need to be synchronized with the code in BinaryContext.substitute
        # The decls are used for parsing textual smtlib
        # substitute is used to convert these names into memstate expressions
        decls = {
            name: smt.BitVec(name, vnode.size * 8)
            for name, vnode in self.ctx.registers.items()
        }
        # Make offsets available as definitions. &regname is offset in regfile
        self.definitions.extend(
            kd.define_const("&" + name, smt.BitVecVal(vnode.offset, self.bits)).decl()
            for name, vnode in self.ctx.registers.items()
        )
        # support %reg names
        decls.update(
            {
                "%" + name.lower(): smt.BitVec("%" + name.lower(), vnode.size * 8)
                for name, vnode in self.ctx.registers.items()
            }
        )
        decls["ram"] = smt.Array("ram", smt.BitVecSort(self.bits), smt.BitVecSort(8))
        for b in _possible_bits:
            decls[f"ram{b}"] = smt.Array(
                f"ram{b}", smt.BitVecSort(self.bits), smt.BitVecSort(b)
            )
        self.state_vars = decls
        self.pcode_cache.clear()
        self.insn_cache.clear()

    def disassemble(self, addr):
        if addr in self.insn_cache:
            return self.insn_cache[addr]
        assert self.loader is not None, (
            "BinaryContext must be loaded before disassembling"
        )
        memory = self.loader.memory.load(addr, 0x128)  # 128 bytes? good enough?
        insns = self.ctx.disassemble(memory, addr, 0).instructions
        assert len(insns) > 0
        for insn in insns:
            self.insn_cache[insn.addr.offset] = insn
        return self.insn_cache[addr]

    def translate(self, addr):
        if addr in self.pcode_cache:
            return self.pcode_cache[addr]
        insn = self.disassemble(addr)
        assert self.loader is not None, (
            "BinaryContext must be loaded before disassembling"
        )
        memory = self.loader.memory.load(addr, insn.length)
        ops = self.ctx.translate(memory, base_address=addr, offset=0).ops
        assert len(ops) > 0
        self.pcode_cache[addr] = ops
        return ops

    def executeInsn(self, memstate, addr): ...

    def executeCurrentOp(self, op, memstate: MemState, pc: PC) -> tuple[MemState, PC]:
        opcode = op.opcode
        if opcode == pypcode.OpCode.IMARK:
            return memstate, self.fallthruOp(pc)
        elif opcode == pypcode.OpCode.LOAD:
            return executeLoad(op, memstate), self.fallthruOp(pc)
        elif opcode == pypcode.OpCode.STORE:
            return executeStore(op, memstate), self.fallthruOp(pc)
        elif opcode == pypcode.OpCode.BRANCH:
            return memstate, self.executeBranch(op, pc)
        elif opcode == pypcode.OpCode.CBRANCH:
            cond = executeCBranch(op, memstate)
            (addr1, pcode_pc1) = self.executeBranch(op, pc)
            (addr2, pcode_pc2) = self.fallthruOp(pc)
            return memstate, (
                smt.If(cond, addr1, addr2),
                smt.If(cond, pcode_pc1, pcode_pc2),
            )
        elif opcode == pypcode.OpCode.INT_SEXT:
            return executeSignExtend(op, memstate), self.fallthruOp(pc)
        elif opcode == pypcode.OpCode.INT_ZEXT:
            return executeZeroExtend(op, memstate), self.fallthruOp(pc)
        elif opcode == pypcode.OpCode.SUBPIECE:
            return executeSubpiece(op, memstate), self.fallthruOp(pc)
        elif opcode == pypcode.OpCode.POPCOUNT:
            return executePopcount(op, memstate), self.fallthruOp(pc)
        elif opcode in unop:
            return executeUnary(op, memstate), self.fallthruOp(pc)
        elif opcode in binop:
            return executeBinary(op, memstate), self.fallthruOp(pc)
        else:
            raise NotImplementedError("Opcode not implemented: ", op.opcode)

    def fallthruOp(self, pc: PC):
        addr, pcode_pc = pc
        pcode_pc += 1
        if pcode_pc >= len(self.translate(addr)):
            addr += self.disassemble(addr).length
            return (addr, 0)
        else:
            return (addr, pcode_pc)

    def executeBranch(self, op: pypcode.PcodeOp, pc: PC) -> PC:
        addr, pcode_pc = pc
        destaddr = op.inputs[0]
        if destaddr.space.name == "const":
            pcode_pc += destaddr.offset
            if pcode_pc == len(self.translate(addr)):
                return self.fallthruOp((addr, pcode_pc))
            elif pcode_pc < 0 or pcode_pc >= len(self.translate(addr)):
                raise ValueError(
                    f"Lowlevel Error. Bad intra-instruction branch: {pcode_pc}"
                )
            else:
                return (addr, pcode_pc)
        elif destaddr.space.name == "ram":
            return (destaddr.offset, 0)
        else:
            raise ValueError(f"Unknown branch target: {destaddr.space.name}")

    def execute1(self, memstate: MemState, pc: PC) -> tuple[MemState, PC]:
        """
        Execute a single PCode instruction at addr, returning the new memstate and pc.
        """
        addr = pc[0]
        op = self.translate(addr)[pc[1]]
        return self.executeCurrentOp(op, memstate, pc)

    def execute1_schema(self, pc: PC) -> kd.Proof:
        """
        For a given concrete PC and binary, we can generate an axiomatic description of how execution
        of a single instruction at that PC will change the memory state and program counter.
        """
        assert (
            isinstance(pc, tuple)
            and len(pc) == 2
            and isinstance(pc[0], int)
            and isinstance(pc[1], int)
        )
        argsorts = [
            smt.IntSort(),  # hash of context
            MemStateSort,  # memstate
            smt.IntSort(),  # address
            smt.IntSort(),  # pcode_pc
        ]
        next_pcode_pc = smt.Function(
            "next_pcode_pc",
            *argsorts,
            smt.IntSort(),
        )
        next_addr = smt.Function("next_addr", *argsorts, smt.IntSort())
        next_mem = smt.Function(
            "next_mem",
            *argsorts,
            MemStateSort,
        )
        mem = MemState.Const("mem")
        mem1, pc1 = self.execute1(mem, pc)
        mem, mem1 = mem.to_expr(), mem1.to_expr()
        execute_ax = kd.axiom(
            smt.ForAll(
                [mem],
                smt.And(
                    next_mem(
                        self.bin_hash,
                        mem,
                        pc[0],
                        pc[1],
                    )
                    == mem1,
                    next_addr(
                        self.bin_hash,
                        mem,
                        pc[0],
                        pc[1],
                    )
                    == pc1[0],
                    next_pcode_pc(
                        self.bin_hash,
                        mem,
                        pc[0],
                        pc[1],
                    )
                    == pc1[1],
                ),
            )
        )

        return execute_ax

    def sym_execute(
        self,
        memstate: MemState,
        addr: int,
        path_cond: Optional[list[smt.BoolRef]] = None,
        max_insns=1,
        breakpoints=[],
        verbose=False,
    ) -> list[SimState]:
        """
        Symbolically execute a real instruction at addr, returning a list of SimState objects.
        A single instruction may contain multiple Pcode instructions or even pcode loops.
        Hence a symbolic execution may be required for even a single instruction.
        """
        pc0: tuple[int, int] = (addr, 0)
        if path_cond is None:
            path_cond = []
        todo: list[tuple[MemState, PC, int, list[smt.BoolRef]]] = [
            (memstate, pc0, max_insns, path_cond)
        ]
        res = []
        while todo:
            memstate, pc, max_insns, path_cond = todo.pop()
            if verbose:
                print(
                    f"Executing {pretty_insn(self.disassemble(pc[0]))} at {pc} PCODE {pretty_op(self.translate(pc[0])[pc[1]])}"
                )
            memstate1, pc1 = self.execute1(memstate, pc)
            if isinstance(
                pc1[0], smt.ExprRef
            ):  # PC has become symbolic, requiring branching
                assert isinstance(pc1[1], smt.ExprRef)
                fresh_pc = (
                    smt.FreshConst(pc1[0].sort()),
                    smt.FreshConst(pc1[1].sort()),
                )
                s = smt.Solver()
                s.add([self.unfold(c) for c in path_cond])
                s.add(
                    self.unfold(smt.Eq(pc1[0], fresh_pc[0]))
                )  # To seed them in the model
                s.add(self.unfold(smt.Eq(pc1[1], fresh_pc[1])))
                while s.check() != smt.unsat:
                    m = s.model()  # smt.unknown should crash
                    vaddr, vpcode_pc = m.eval(fresh_pc[0]), m.eval(fresh_pc[1])
                    s.add(
                        smt.Not(smt.And(fresh_pc[0] == vaddr, fresh_pc[1] == vpcode_pc))
                    )  # outlaw this model for next example
                    addr, pcode_pc = vaddr.as_long(), vpcode_pc.as_long()
                    assert isinstance(addr, int) and isinstance(pcode_pc, int)
                    if pcode_pc == 0:
                        max_insns1 = max_insns - 1
                        # pcode does not have explicit PC updates, but we want them
                        memstate2 = memstate1.setvalue(
                            self.pc, smt.BitVecVal(addr, self.pc.size * 8)
                        )
                    else:
                        max_insns1 = max_insns
                        memstate2 = memstate1
                    next_pc = (addr, pcode_pc)
                    path_cond1 = path_cond + [
                        smt.Eq(pc1[0], vaddr),
                        smt.Eq(pc1[1], vpcode_pc),
                    ]
                    if addr in breakpoints:
                        res.append(SimState(memstate2, next_pc, path_cond1))
                    elif max_insns1 <= 0:
                        res.append(SimState(memstate2, next_pc, path_cond1))
                    else:
                        todo.append((memstate2, next_pc, max_insns1, path_cond1))
            else:  # PC is concrete
                if (
                    pc1[1] == 0
                ):  # pcode_pc == 0 means we are at the start of an instruction. Kind of. There are some edge cases, TODO
                    max_insns -= 1
                    # pcode does not have explicit PC updates, but we want them
                    memstate1 = memstate1.setvalue(
                        self.pc, smt.BitVecVal(pc1[0], self.pc.size * 8)
                    )
                if pc1[0] in breakpoints:
                    res.append(SimState(memstate1, pc1, path_cond))
                elif max_insns <= 0:
                    res.append(SimState(memstate1, pc1, path_cond))
                else:
                    todo.append((memstate1, pc1, max_insns, path_cond))
        return res

    def execute_simstate(
        self, simstate: SimState, max_insns=1, breakpoints=[]
    ) -> list[SimState]:
        return self.sym_execute(
            simstate.memstate,
            simstate.pc[0],
            path_cond=simstate.path_cond,
            max_insns=max_insns,
            breakpoints=breakpoints,
        )

    def execute_block(self, memstate: MemState, addr: int) -> list[SimState]:
        path_cond = None
        while True:
            states = self.sym_execute(memstate, addr, path_cond=path_cond)
            if len(states) != 1 or states[0].pc[0] < addr:
                return states
            else:
                memstate = states[0].memstate
                (addr, pc) = states[0].pc
                assert pc == 0
                path_cond = states[0].path_cond

    def resolve_addr(self, addr: str | int) -> int:
        loader = self.loader
        assert loader is not None, (
            "BinaryContext must be loaded before executing trace frags"
        )
        if isinstance(addr, str):
            res_addr = loader.find_symbol(addr)
            if res_addr is None:
                raise ValueError(f"Could not find symbol: {addr}")
            else:
                return res_addr.rebased_addr
        elif isinstance(addr, int):
            return addr
        else:
            raise ValueError(f"Expected int or string addr: {addr} : {type(addr)}")

    def execute_trace_frags(
        self,
        memstate0: MemState,
        entries: list[str | int] = [],
        exits: list[str | int] = [],
        cuts: list[str | int] = [],
    ) -> dict[tuple[str | int, str | int], list[SimState]]:
        breakpoints = {self.resolve_addr(addr): addr for addr in exits + cuts}
        breakpoint_addrs = list(breakpoints.keys())
        start_addrs = [self.resolve_addr(addr) for addr in entries + cuts]
        assert len(set(start_addrs)) == len(start_addrs), "Duplicate start addrs"
        assert len(set(breakpoint_addrs)) == len(breakpoint_addrs), (
            "Duplicate breakpoints"
        )
        results = {}
        for start_addr in entries + cuts:
            addr = self.resolve_addr(start_addr)
            for simstate in self.sym_execute(
                memstate0, addr, max_insns=1
            ):  # Move single instruction past cut
                results[start_addr] = self.execute_simstate(
                    simstate, max_insns=100000000, breakpoints=breakpoint_addrs
                )
        results1 = defaultdict(list)
        for start_addr, simstates in results.items():
            for simstate in simstates:
                results1[(start_addr, breakpoints[simstate.pc[0]])].append(simstate)
        return results1

    def bisim_obligations(
        self,
        high_low: Callable[[int, MemState], smt.ExprRef],
        step: Callable[[smt.ExprRef], smt.ExprRef],
        entries=[],
        cuts=[],
        exits=[],
        invariant=None,
    ) -> dict[
        tuple[str | int, str | int],
        list[tuple[smt.BoolRef, smt.ExprRef, smt.ExprRef, smt.ExprRef]],
    ]:
        memstate0 = self.init_mem()
        obls = {}
        for (start, end), simstates in self.execute_trace_frags(
            memstate0, entries=entries, cuts=cuts, exits=exits
        ).items():
            start_addr = self.resolve_addr(start)
            init_high = high_low(start_addr, memstate0)
            props = []
            obls[(start, end)] = props
            for simstate in simstates:
                end_addr = self.resolve_addr(end)
                lowstep = high_low(end_addr, simstate.memstate)
                highstep = step(init_high)
                if invariant is None:
                    preconds = smt.And(simstate.path_cond)
                    property = smt.Implies(preconds, lowstep == highstep)
                else:
                    start_inv = invariant(start_addr, memstate0)
                    end_inv = invariant(end_addr, simstate.memstate)
                    start_inv = (
                        start_inv if start_inv is not None else smt.BoolVal(True)
                    )
                    end_inv = end_inv if end_inv is not None else smt.BoolVal(True)
                    # possibly check for nonemptyiness of start_inv?
                    # start_inv on entry points is really a precondition
                    # on exit points is a post conditions
                    # Perhhaps we need to verify that there always exists a low state for every high state.
                    preconds = smt.And(simstate.path_cond + [start_inv])
                    property = smt.Implies(
                        preconds, smt.And(end_inv, lowstep == highstep)
                    )
                props.append(
                    (
                        property,
                        init_high,
                        lowstep,
                        highstep,
                    )
                )

        return obls

    def bisim(
        self,
        high_low: Callable[[int, MemState], smt.ExprRef],
        step: Callable[[smt.ExprRef], smt.ExprRef],
        entries=[],
        cuts=[],
        exits=[],
        invariant=None,
        **kwargs,
    ):
        obls = self.bisim_obligations(
            high_low, step, entries=entries, cuts=cuts, exits=exits, invariant=invariant
        )
        for (start, end), obls0 in obls.items():
            for obl_info in obls0:
                obl, init_high, lowstep, highstep = obl_info
                try:
                    if isinstance(step, smt.FuncDeclRef):
                        obl = kd.rewrite.unfold(obl, decls=[step])
                        assert isinstance(obl, smt.BoolRef)
                    self.prove(obl, **kwargs)
                except Exception as e:
                    model = e.args[2]
                    init_high = self.unfold(init_high)
                    lowstep = self.unfold(lowstep)
                    highstep = self.unfold(highstep)
                    if isinstance(step, smt.FuncDeclRef):
                        lowstep = kd.rewrite.unfold(lowstep, decls=[step])
                        highstep = kd.rewrite.unfold(highstep, decls=[step])
                    print(
                        "Counterexample found for bisimulation between high and low at \n",
                        start,
                        " ---> ",
                        end,
                    )
                    print(
                        "Initial state:\n",
                        model.eval(init_high),
                        "\nsteps to in low\n",
                        model.eval(lowstep),
                        "\nsteps to in high\n",
                        model.eval(highstep),
                    )

                    raise Exception("bisimulation failed") from None
        print("Bisimulation proof succeeded  over all paths", list(obls.keys()))

    def model_check(
        self,
        memstate0: Optional[MemState] = None,
        low_asserts: Callable[[int, MemState], Optional[smt.BoolRef]] = (
            lambda addr, memstate: None
        ),
        entries: list[str | int] = [],
        cuts: list[str | int] = [],
        exits: list[str | int] = [],
        insns=25,
        high_low: Optional[Callable[[int, MemState], smt.ExprRef]] = None,
        high_asserts=[],
    ):
        if memstate0 is None:
            memstate0 = self.init_mem()
        init_insns = insns
        simstates = []
        exit_addrs = [self.resolve_addr(addr) for addr in exits]
        for start_addr in entries:
            addr = self.resolve_addr(start_addr)
            simstates.append(SimState(memstate0, (addr, 0), []))
        while True:
            newsimstates = []
            while simstates:
                simstate = simstates.pop()
                for simstate1 in self.execute_simstate(simstate, max_insns=1):
                    addr, memstate1 = simstate1.pc[0], simstate1.memstate
                    prop = low_asserts(addr, memstate1)
                    if prop is not None:
                        try:
                            self.prove(smt.Implies(smt.And(simstate.path_cond), prop))
                        except Exception as e:
                            """
                            # TODO: better countermodels via high_low
                            if high_low is not None:
                                model = e.args[2]
                                init_high = self.unfold(high_low(self.resolve_addr[entries[0]], memstate0))
                                end_high = self.unfold(high_low(addr, memstate1)
                                if isinstance(step, smt.FuncDeclRef):
                                    lowstep = kd.rewrite.unfold(lowstep, decls=[step])
                                    highstep = kd.rewrite.unfold(highstep, decls=[step])
                                    print(
                                        "Initial state:",
                                        model.eval(init_high),
                                        "steps to in low",
                                        model.eval(lowstep),
                                        "steps to in high",
                                        model.eval(highstep),
                                    )
                            """
                            print("Counterexample found for property: ", prop)
                            print("addr", hex(simstate.pc[0]))
                            raise e
                    print(hex(simstate1.pc[0]))
                    if simstate1.pc[0] not in exit_addrs:
                        newsimstates.append(simstate1)
            if len(newsimstates) == 0:
                return True
            elif insns <= 0:
                print("Instruction limit hit. No counterexample found in ", init_insns)
                return True
            else:
                insns -= 1
                simstates = newsimstates

    def get_reg(self, memstate: MemState, regname: str) -> smt.BitVecRef:
        """
        Get the value of a register from the memstate.

        >>> ctx = BinaryContext()
        >>> memstate = MemState.Const("test_mem")
        >>> memstate = ctx.set_reg(memstate, "RAX", smt.BitVec("RAX", 64))
        >>> ctx.simplify(ctx.get_reg(memstate, "RAX"))
        RAX
        """
        vnode = self.ctx.registers[regname]
        return smt.simplify(memstate.getvalue(vnode))

    def set_reg(
        self, memstate: MemState, regname: str, value: smt.BitVecRef
    ) -> MemState:
        """
        Set the value of a register in the memstate.
        """
        vnode = self.ctx.registers[regname]
        return memstate.setvalue(vnode, value)

    def init_mem(self) -> MemState:
        """
        Initialize the memory state with empty memory.

        >>> ctx = BinaryContext()
        >>> memstate = ctx.init_mem()
        >>> ctx.get_reg(memstate, "RAX")
        select64le(register(state0), &RAX)
        """
        memstate = MemState.Const("state0", bits=self.bits)
        return memstate
        # Old code to initialize memory with dummy regnames. Maybe still useful?
        """
        free_offset = 0
        for name, vnode in self.ctx.registers.items():
            # interestingness heuristic on length of name
            # and only store free space registers in order to speed up.
            if vnode.offset >= free_offset and len(name) <= 4:
                memstate = self.set_reg(
                    memstate,
                    name,
                    smt.FreshConst(smt.BitVecSort(vnode.size * 8), prefix=name),
                )
                free_offset = vnode.offset + vnode.size
        return memstate
    """

    def get_regs(self, memstate: MemState) -> dict[str, smt.BitVecRef]:
        """
        Get the state of the registers from the memstate.
        """
        return {
            regname: self.get_reg(memstate, regname)
            for regname in self.ctx.registers.keys()
        }

    def substitute(self, memstate: MemState, expr: StateExpr) -> smt.BoolRef:
        """
        Substitute the values in memstate into the expression `expr`.
        `expr` uses the short register names and `ram`
        """
        # Note: These substs need to be synchronized with the decls in BinaryContext.loads
        # Much faster typically to pull only those constants that are used in the expression
        # Hmm. This seems be quite slow again
        consts = {t.decl().name(): t for t in kd.utils.consts(expr)}
        substs: list[tuple[smt.ExprRef, smt.ExprRef]] = [
            (t, self.get_reg(memstate, regname))
            for regname, t in consts.items()
            if regname in self.ctx.registers
        ]
        # substitute in registers of form %reg
        substs.extend(
            [
                (t, self.get_reg(memstate, regname[1:].upper()))
                for regname, t in consts.items()
                if regname[0] == "%" and regname[1:].upper() in self.ctx.registers
            ]
        )
        if "ram" in consts:
            substs.append((smt.Array("ram", BV[self.bits], BV[8]), memstate.ram))
        for n in _possible_bits:
            ramn = f"ram{n}"
            if ramn in consts:
                addr = smt.BitVec("addr", self.bits)
                substs.append(
                    (
                        smt.Array(ramn, BV[self.bits], BV[n]),
                        smt.Lambda([addr], memstate.getvalue_ram(addr, n // 8)),
                    )
                )

        return smt.substitute(expr, *substs)

    # def state_lam(self, expr : smt.ExprRef) -> smt.QuantifierRef:
    #    mem =

    def unfold(self, expr: smt.ExprRef) -> smt.ExprRef:
        """
        Fully unpacked, the expressions are not readable. But definitions are opaque to z3 until unfolded.
        This unfolds helper definitions used during constraint production.

        >>> x = smt.BitVec("x", 64)
        >>> ctx = BinaryContext()
        >>> ctx.unfold(x)
        x
        >>> from kdrag.contrib.pcode import bitvec as bv
        >>> ram = smt.Array("ram", BV[64], BV[8])
        >>> smt.simplify(ctx.unfold(bv.select_concat(ram, x, 2)))
        Concat(ram[1 + x], ram[x])
        """
        return kd.definitions.unfold(expr, self.definitions)[0]

    def simplify(self, expr: smt.ExprRef) -> smt.ExprRef:
        """
        Call simplify and unfold if unfolding makes expression smaller.
        """
        e1 = smt.simplify(expr)
        e2 = smt.simplify(self.unfold(expr))
        if len(e2.sexpr()) < len(e1.sexpr()):
            return e2
        else:
            return e1

    def prove(self, expr: smt.BoolRef, **kwargs) -> kd.Proof:
        thm = self.unfold(expr)
        assert isinstance(thm, smt.BoolRef)
        return kd.prove(thm, **kwargs)
        # TODO: reinterpret countermodel back to registers?

    def model_registers(
        self,
        model: smt.ModelRef,
        memstate: MemState,
    ) -> dict[str, smt.BitVecRef]:
        """
        Get values of all registers in model.
        """
        return {
            regname: model.eval(self.get_reg(memstate, regname))
            for regname in self.ctx.registers.keys()
        }


def test_pcode():
    ctx = pypcode.Context("x86:LE:64:default")
    # tx = ctx.translate(b"\x48\x35\x78\x56\x34\x12\xc3")

    tx = ctx.translate(b"\xf7\xd8")  # neg %eax
    for op in tx.ops:
        pass
