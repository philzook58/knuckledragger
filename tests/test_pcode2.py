import ctypes
import mmap
import re
import platform
import random
import shutil
import subprocess
import tempfile
from pathlib import Path

import hypothesis
import hypothesis.strategies as st
import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import _eval, memory, reflect
from kdrag.contrib.pcode2.binary import load_binary
from kdrag.contrib.pcode2.proof import CheckFailed, bmc, prove_meets_spec

X86 = "x86:LE:64:default"
RV64 = "RISCV:LE:64:default"
BASE = 0x1000

# pcode-lean's examples/routines.S, and isla-lean's RV64I ports of them.
X86_CODE = {
    "inc64": "488d4701c3",
    "umax64": "4889f84839f7480f42c6c3",
    "count64": "31c04885ff740848ffc048ffcf75f8c3",
    "add128": "4889f84801d04889f24811cac3",
    "afgap64": "31c0b00f04019f0fb6c4c3",
    # examples/pcode2/fill_u64.c, by gcc -O2 -fno-tree-vectorize
    "fill_u64": "4885f6742b488d04f783e6017412488917"
    "4883c7084839c77417660f1f440000488917"
    "4883c710488957f84839c775f0c3c3",
}
RV64_CODE = {
    "inc64": "1305150067800000",
    "count64": "9302000063080500938212001305f5ffe31c05fe1385020067800000",
    "scan64": "93020000630c050003b30500b3e26200938585001305f5ffe31805fe1385020067800000",
    # refine_assembly's mycpybad: a byte copy loop missing the len == 0 check
    "mycpybad": "830205002380550013051500938515001306f6ffe31606fe67800000",
}


def x86(name):
    return reflect(
        bytes.fromhex(X86_CODE[name]), X86, [BASE], base=BASE, name=f"x86.{name}"
    )


def rv64(name):
    return reflect(
        bytes.fromhex(RV64_CODE[name]), RV64, [BASE], base=BASE, name=f"rv64.{name}"
    )


def value(e):
    return smt.simplify(e).as_long()


def test_definitions_read_like_the_listing():
    p = x86("inc64")
    assert list(p.blocks) == [BASE]
    assert {"RAX", "RSP", "RDI", "RIP", "RBX"} <= set(p.registers)  # RBX: callee-saved
    text = p.pretty()
    assert "LEA RAX,[RDI + 0x1]" in text
    assert "RAX := s.RDI + #x0000000000000001" in text
    assert "RIP := load64(s.mem, s.RSP)" in text


def test_subregisters_are_slices():
    # and esi,1; mov ah,5; ret: ESI and AH are slices of the RSI and RAX fields
    p = reflect(
        bytes.fromhex("83e601b405c3"), X86, [BASE], base=BASE, name="x86.slices"
    )
    assert "ESI" not in p.registers and p.subregisters["AH"] == ("RAX", 8, 8)
    text = p.pretty(pcode=True)
    assert "| RSI = zext(ESI)" in text
    assert "RSI := zero_extend[32](s.ESI & #x00000001)" in text
    assert "RAX := concat(concat(extract[63, 16](s.RAX), #x05), s.AL)" in text


def test_blocks_split_at_branch_targets():
    assert list(x86("count64").blocks) == [0x1000, 0x1007, 0x100F]
    # cmovb branches to its own fall-through, which does not end a block
    assert list(x86("umax64").blocks) == [0x1000]
    assert list(rv64("scan64").blocks) == [0x1000, 0x1008, 0x101C]


def test_rv64_concrete_runs():
    p = rv64("count64")
    out = p.execute(p.state(pc=BASE, a0=7, ra=0x2000))
    assert (value(p["a0"](out)), value(p.pc(out))) == (7, 0x2000)

    p = rv64("scan64")
    limbs = [0x10, 0x300, 0x8000000000000001]
    data = b"".join(x.to_bytes(8, "little") for x in limbs)
    out = p.execute(p.state(pc=BASE, a0=3, a1=0x4000, ra=0x2000, mem={0x4000: data}))
    assert value(p["a0"](out)) == 0x8000000000000311


_mappings: list[mmap.mmap] = []


def _native(code: bytes):
    buf = mmap.mmap(
        -1, len(code), prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC
    )
    buf.write(code)
    fn = ctypes.CFUNCTYPE(ctypes.c_uint64, *[ctypes.c_uint64] * 4)(
        ctypes.addressof(ctypes.c_char.from_buffer(buf))
    )
    _mappings.append(buf)  # keep the mapping alive
    return fn


native_x86 = pytest.mark.skipif(
    not (platform.system() == "Linux" and platform.machine() == "x86_64"),
    reason="runs the bytes natively on x86-64 Linux",
)


def _run_x86(p, *args):
    regs = dict(zip(["RDI", "RSI", "RDX", "RCX"], args))
    regs = {k: v for k, v in regs.items() if k in p.registers}
    ret = (0x9000).to_bytes(8, "little")
    out = p.execute(p.state(RIP=BASE, RSP=0x8000, mem={0x8000: ret}, **regs))
    assert value(p.pc(out)) == 0x9000
    return value(p["RAX"](out))


@native_x86
@pytest.mark.parametrize("name", ["inc64", "umax64", "count64", "add128"])
def test_x86_matches_native(name):
    p, fn = x86(name), _native(bytes.fromhex(X86_CODE[name]))
    rng = random.Random(0)
    for _ in range(10):
        args = [rng.getrandbits(64) for _ in range(4)]
        if name == "count64":
            args[0] %= 20
        assert _run_x86(p, *args) == fn(*args)


@native_x86
@pytest.mark.xfail(strict=True, reason="SLEIGH does not model AF (found by pcode-lean)")
def test_x86_auxiliary_carry():
    p, fn = x86("afgap64"), _native(bytes.fromhex(X86_CODE["afgap64"]))
    assert _run_x86(p) == fn(0, 0, 0, 0) == 18


GPRS = ["RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI"]
GPRS += [f"R{i}" for i in range(8, 16)]
# RFLAGS bits. SLEIGH reads AF but never computes it (test_x86_auxiliary_carry),
# so AF is an input only.
FLAGS = {"CF": 0, "PF": 2, "AF": 4, "ZF": 6, "SF": 7, "OF": 11}
COMPARED = [*GPRS, *(f for f in FLAGS if f != "AF"), "RIP"]


class OneInstruction:
    """One x86-64 instruction, run on this CPU from any registers and flags.

    A page of code loads the registers and RFLAGS from ``in_regs``, jumps to
    the instruction, and lands on a stub that records where it went, saves
    the registers and RFLAGS to ``out_regs``, and returns. Memory operands and
    the stack point into ``scratch``.
    """

    # The page: code, then the data it loads and saves, then the scratch bytes
    SLOT, RECORD, RET_STUB, SAVE = 0x800, 0x900, 0xC00, 0x1000
    IN, OUT, LANDED, SAVED_RSP = 0x1800, 0x1900, 0x1A00, 0x1A08
    SCRATCH, SIZE = 0x1C00, 256

    def __init__(self, code: bytes, target: int | None):
        """``target``: the branch target, as an offset from the instruction."""
        landings = {self.SLOT + len(code), self.RET_STUB}
        if target is not None:
            landings.add(self.SLOT + target)
        # Gas places each piece at its offset, and refuses overlapping ones.
        pieces = {self.SLOT: "slot: .byte " + ",".join(map(str, code))}
        for i, a in enumerate(sorted(landings)):  # a jump, to record where it landed
            pieces[a] = f"jmp record_{i}"
            pieces[self.RECORD + 16 * i] = (
                f"record_{i}: mov word ptr [rip + landed], {a}\njmp save"
            )
        load = "\n".join(
            f"mov {r}, [rip + in_regs + {8 * i}]" for i, r in enumerate(GPRS)
        )
        save = "\n".join(
            f"mov [rip + out_regs + {8 * i}], {r}" for i, r in enumerate(GPRS)
        )
        source = f"""
            .intel_syntax noprefix
            push rbx; push rbp; push r12; push r13; push r14; push r15
            mov [rip + saved_rsp], rsp
            push qword ptr [rip + in_regs + 128]
            popfq
            {load}
            jmp slot
            {"".join(f".org {a}\n{t}\n" for a, t in sorted(pieces.items()))}
            .org {self.SAVE}
            save:
            {save}
            mov rsp, [rip + saved_rsp]
            pushfq
            pop qword ptr [rip + out_regs + 128]
            pop r15; pop r14; pop r13; pop r12; pop rbp; pop rbx
            ret
            .org {self.IN}; in_regs:
            .org {self.OUT}; out_regs:
            .org {self.LANDED}; landed:
            .org {self.SAVED_RSP}; saved_rsp:
            .org {self.SCRATCH + self.SIZE}
        """
        with tempfile.TemporaryDirectory() as d:
            Path(d, "one.s").write_text(source)
            subprocess.run(["as", "-o", f"{d}/one.o", f"{d}/one.s"], check=True)
            subprocess.run(
                ["objcopy", "-O", "binary", "-j", ".text", f"{d}/one.o", f"{d}/one"],
                check=True,
            )
            page = Path(d, "one").read_bytes()
        self.buf = mmap.mmap(
            -1, len(page), prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC
        )
        self.buf.write(page)
        self.base = ctypes.addressof(ctypes.c_char.from_buffer(self.buf))
        self.fn = ctypes.CFUNCTYPE(None)(self.base)
        self.scratch = self.base + self.SCRATCH

    def __call__(self, regs: dict[str, int], rflags: int, scratch: bytes):
        """The registers, RFLAGS, scratch and landing address after the instruction."""
        words = [regs[r] for r in GPRS] + [rflags]
        ctypes.memmove(
            self.base + self.IN, b"".join(w.to_bytes(8, "little") for w in words), 136
        )
        ctypes.memmove(self.scratch, scratch, self.SIZE)
        self.fn()
        out = ctypes.string_at(self.base + self.OUT, 136)
        words = [int.from_bytes(out[i : i + 8], "little") for i in range(0, 136, 8)]
        landed = int.from_bytes(ctypes.string_at(self.base + self.LANDED, 2), "little")
        after = ctypes.string_at(self.scratch, self.SIZE)
        return dict(zip(GPRS, words)), words[-1], after, landed


def x86_instructions():
    """Each distinct instruction of the x86 routines, with the routine and address."""
    seen = {}
    for name, hex_code in X86_CODE.items():
        code = bytes.fromhex(hex_code)
        for a, insn in sorted(x86(name).instructions.items()):
            seen.setdefault(
                code[a - BASE : a - BASE + insn.length],
                f"{name}+{a - BASE:#x} {insn.text}",
            )
    return seen


def one_step(code: bytes):
    """The reflected instruction at BASE, and each field after it, as a term in ``s``."""
    p = reflect(
        code,
        X86,
        [BASE],
        base=BASE,
        name=f"x86.one_{code.hex()}",
        registers=[*GPRS, *FLAGS],
    )
    (insn,) = p.instructions.values()
    s = smt.Const("s", p.State)
    after = {r: _eval(p[r](insn.exec(s))) for r in COMPARED}
    # The memory after: stores on top of the memory before
    stores, mem = [], _eval(p.mem(insn.exec(s)))
    while smt.is_store(mem):
        mem, addr, byte = mem.children()
        stores.append((addr, byte))
    assert mem.eq(p.mem(s)), mem
    return p, insn, s, after, stores[::-1]


def evaluate(terms, values):
    """``terms`` with ``values`` substituted, as ints: one substitute and simplify."""
    v = value(smt.substitute(smt.Concat(*terms), *values))
    ints = []
    for e in reversed(terms):
        ints.append(v % 2 ** e.size())
        v >>= e.size()
    return ints[::-1]


X86_INSNS = x86_instructions()
word = st.one_of(
    st.integers(0, 2**64 - 1), st.integers(-64, 64).map(lambda x: x % 2**64)
)


@pytest.mark.slow  # about 18s on 4 workers; only matters when pcode2 or pypcode change
@pytest.mark.skipif(shutil.which("as") is None, reason="needs binutils")
@native_x86
@pytest.mark.parametrize("code", X86_INSNS, ids=X86_INSNS.get)
def test_x86_instruction_matches_cpu(code):
    """On random registers, flags and memory, the reflected instruction does what
    this CPU does: same registers, flags, memory and next instruction."""
    p, insn, s, after, stores = one_step(code)
    target = insn.targets[0] - BASE if insn.targets else None
    cpu = OneInstruction(code, target)
    # Memory operands and the stack point into the scratch bytes: the base
    # registers of the operand, not the scaled index ones.
    operand = re.search(r"\[(.*)\]", insn.text)
    pointers = {"RSP"} | set(re.findall(r"R\w+(?!\*)\b", operand[1] if operand else ""))
    pointers &= set(GPRS)
    # Every field, then the stores: one term, so one substitute and simplify
    terms = [*after.values(), *(x for store in stores for x in store)]
    # Building the scratch memory as a term is most of the time: only when read
    m = smt.FreshConst(p.mem(s).sort())
    reads = any(not smt.substitute(e, (p.mem(s), m)).eq(e) for e in terms)

    @hypothesis.settings(max_examples=300, deadline=None, database=None)
    @hypothesis.given(
        regs=st.fixed_dictionaries({r: word for r in GPRS}),
        offsets=st.fixed_dictionaries(
            {r: st.integers(64, cpu.SIZE - 64) for r in pointers}
        ),
        flags=st.fixed_dictionaries({f: st.integers(0, 1) for f in FLAGS}),
        scratch=st.binary(min_size=cpu.SIZE, max_size=cpu.SIZE),
    )
    def check(regs, offsets, flags, scratch):
        regs = regs | {r: cpu.scratch + o for r, o in offsets.items()}
        if insn.indirect:  # RET goes to the stub that saves the state
            o = offsets["RSP"]
            scratch = (
                scratch[:o]
                + (cpu.base + cpu.RET_STUB).to_bytes(8, "little")
                + scratch[o + 8 :]
            )
        rflags = 0x202 | sum(v << FLAGS[f] for f, v in flags.items())
        cpu_regs, cpu_rflags, cpu_scratch, landed = cpu(regs, rflags, scratch)

        values = (
            [(p.mem(s), p.mem(p.state(mem={cpu.scratch: scratch})))] if reads else []
        )
        values += [
            (p[r](s), smt.BitVecVal(v, p[r].range().size()))
            for r, v in (regs | flags).items()
        ]

        ints = evaluate(terms, values)
        model = dict(zip(after, ints))
        expected = cpu_regs | {
            f: cpu_rflags >> FLAGS[f] & 1 for f in COMPARED if f in FLAGS
        }
        expected["RIP"] = (
            cpu.base + landed if insn.indirect else BASE + landed - cpu.SLOT
        )
        differ = {
            r: (hex(model[r]), hex(expected[r]))
            for r in model
            if model[r] != expected[r]
        }
        assert not differ, f"(model, CPU): {differ}"
        written = bytearray(scratch)
        stored = ints[len(after) :]
        for addr, byte in zip(stored[::2], stored[1::2]):
            written[addr - cpu.scratch] = byte
        assert bytes(written) == cpu_scratch, "memory differs"

    check()


def test_faults():
    # div rcx; ret: p-code division by zero is undefined
    p = reflect(bytes.fromhex("48f7f1c3"), X86, [BASE], base=BASE, name="faults.div")
    s = smt.Const("s", p.State)
    fault = p.instructions[BASE].fault
    assert fault is not None
    kd.prove(smt.ForAll([s], fault(s) == (p["RCX"](s) == 0)), by=[fault.defn])
    # syscall; ret: a CALLOTHER always faults
    p = reflect(bytes.fromhex("0f05c3"), X86, [BASE], base=BASE, name="faults.syscall")
    s = smt.Const("s", p.State)
    fault = p.instructions[BASE].fault
    assert fault is not None
    kd.prove(smt.ForAll([s], fault(s)), by=[fault.defn])


def test_memory_lemmas():
    # the split proof keeps this fast: about 0.05 s rather than 6 s in one query
    for n in (8, 1):
        thm = memory.load_store_disjoint(64, n, 8).thm
        assert isinstance(thm, smt.QuantifierRef) and thm.is_forall()
    mem = smt.Array("mem", smt.BitVecSort(64), smt.BitVecSort(8))
    sp = smt.BitVec("sp", 64)
    found = memory.lemmas(memory.read(mem, sp, 4), memory.write(mem, sp, sp))
    assert memory.load_store_disjoint(64, 4, 8) in found


def test_failures_name_the_check():
    p = rv64("mycpybad")
    a2 = p["a2"]
    with pytest.raises(CheckFailed) as failed:
        prove_meets_spec(
            p,
            requires=lambda s0: p.pc(s0) == BASE,
            ensures=lambda s0, t: True,
            exit=lambda s0: p["ra"](s0) & ~1,
            invariants={BASE: lambda s0, s: smt.ULE(a2(s), a2(s0))},
        )
    # the loop from len 0 wraps it around
    lines = str(failed.value).splitlines()
    assert lines[:2] == [
        "0x1000 → 0x1000: the invariant at 0x1000 may not hold:",
        "    s'.a2 ≤ᵤ s0.a2",
    ]
    a2_row = next(line.split() for line in lines if line.split()[:1] == ["a2"])
    assert a2_row[2:] == ["0x0", "0xffffffffffffffff"]  # s0.a2 is any value
    # cmp rdi,0; je ret; ud2; ret
    p = reflect(bytes.fromhex("4885ff74020f0bc3"), X86, [BASE], base=BASE, name="ud2")
    with pytest.raises(
        CheckFailed, match="0x1000 → 0x1005: the block may fault at 0x1005 UD2"
    ):
        prove_meets_spec(
            p,
            requires=lambda s0: p.pc(s0) == BASE,
            ensures=lambda s0, t: True,
            exit=lambda s0: p.load(s0, p["RSP"](s0), 8),
            invariants={},
        )


def test_bmc_finds_the_missing_length_check():
    p = rv64("mycpybad")
    a2 = p["a2"]
    cex = bmc(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: True,
        exit=lambda s0: p["ra"](s0) & ~1,
        steps=4,
        invariants={BASE: lambda s0, s: smt.ULE(a2(s), a2(s0))},  # len only decreases
    )
    assert cex is not None
    assert (cex.steps, cex.initial["a2"], cex.final["a2"]) == (1, 0, 2**64 - 1)


def test_bmc_checks_the_spec():
    p = x86("count64")
    RAX, RDI, RSP = p["RAX"], p["RDI"], p["RSP"]

    def check(ensures):
        return bmc(
            p,
            requires=lambda s0: smt.And(p.pc(s0) == BASE, smt.ULT(RDI(s0), 4)),
            ensures=ensures,
            exit=lambda s0: p.load(s0, RSP(s0), 8),
            steps=8,
        )

    assert check(lambda s0, t: RAX(t) == RDI(s0)) is None
    cex = check(lambda s0, t: RAX(t) == RDI(s0) + 1)
    assert cex is not None and cex.final["RAX"] == cex.initial["RDI"]


def test_prove_rv64_inc64():
    p = rv64("inc64")
    a0, ra = p["a0"], p["ra"]
    pf = prove_meets_spec(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: a0(t) == a0(s0) + 1,
        exit=lambda s0: ra(s0) & ~1,
        invariants={BASE: lambda s0, s: s == s0},
    )
    assert pf.thm.eq(
        p.meets_spec(
            lambda s0: p.pc(s0) == BASE,
            lambda s0, t: a0(t) == a0(s0) + 1,
            lambda s0: ra(s0) & ~1,
        )
    )


def test_prove_x86_umax64_with_frame():
    p = x86("umax64")
    RAX, RDI, RSI, RSP = p["RAX"], p["RDI"], p["RSI"], p["RSP"]
    prove_meets_spec(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: smt.And(
            RAX(t) == smt.If(smt.ULT(RDI(s0), RSI(s0)), RSI(s0), RDI(s0)),
            RSP(t) == RSP(s0) + 8,
            p.unchanged(s0, t, may_change=["RAX", "RSP", "CF", "PF", "ZF", "SF", "OF"]),
        ),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        invariants={BASE: lambda s0, s: s == s0},
    )


def test_meets_spec_rejects_a_wrong_spec():
    p = rv64("inc64")
    with pytest.raises(Exception):
        prove_meets_spec(
            p,
            requires=lambda s0: p.pc(s0) == BASE,
            ensures=lambda s0, t: p["a0"](t) == p["a0"](s0) + 2,
            exit=lambda s0: p["ra"](s0) & ~1,
            invariants={BASE: lambda s0, s: s == s0},
            timeout=1000,
        )


def test_prove_x86_count64():
    """Also proves the stack adjustment and that memory is unchanged.

    Only the loop head has an invariant; the other blocks get preconditions.
    """
    p = x86("count64")
    RAX, RDI, RSP = p["RAX"], p["RDI"], p["RSP"]
    prove_meets_spec(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: smt.And(
            RAX(t) == RDI(s0), RSP(t) == RSP(s0) + 8, p.mem(t) == p.mem(s0)
        ),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        invariants={
            0x1007: lambda s0, s: smt.And(
                RSP(s) == RSP(s0), RDI(s) != 0, RAX(s) + RDI(s) == RDI(s0)
            )
        },
    )


def test_a_loop_needs_a_cut():
    p = rv64("count64")
    with pytest.raises(ValueError, match="has no cut"):
        prove_meets_spec(
            p,
            requires=lambda s0: p.pc(s0) == BASE,
            ensures=lambda s0, t: True,
            exit=lambda s0: p["ra"](s0) & ~1,
            invariants={},
        )


SUM_I32 = """
    .text
    .globl sum_i32
sum_i32:
    mv      t0, a0
    mv      t1, a1
    li      a0, 0
    beqz    t1, .done
.loop:
    lw      t2, 0(t0)
    add     a0, a0, t2
    addi    t0, t0, 4
    addi    t1, t1, -1
    bnez    t1, .loop
.done:
    ret
"""


@pytest.mark.skipif(
    shutil.which("riscv64-linux-gnu-ld") is None, reason="needs a RISC-V toolchain"
)
def test_prove_rv32_sum_i32_from_object(tmp_path):
    """asm_verify4's sum_i32, linked, with one cut at .loop."""
    (tmp_path / "sum.s").write_text(SUM_I32)
    obj, exe = tmp_path / "sum.o", tmp_path / "sum"
    as_ = ["riscv64-linux-gnu-as", "-march=rv32imac", "-mabi=ilp32"]
    subprocess.run([*as_, tmp_path / "sum.s", "-o", obj], check=True)
    with pytest.raises(NotImplementedError, match="relocations"):
        load_binary(
            str(obj), ["sum_i32"], name="rv32.sum_i32.o"
        )  # cle skips RISC-V relocations
    ld = ["riscv64-linux-gnu-ld", "-m", "elf32lriscv", "-e", "sum_i32"]
    subprocess.run([*ld, obj, "-o", exe], check=True)
    p = load_binary(str(exe), ["sum_i32"], name="rv32.sum_i32")
    assert p.address(".loop") in p.blocks

    # The spec in one-function-per-block style: an accumulator, like the loop.
    BV32 = smt.BitVecSort(32)
    mem = smt.Array("mem", BV32, smt.BitVecSort(8))
    acc, addr, n = smt.BitVecs("acc addr n", 32)
    sum_i32 = smt.Function("sum_i32", mem.sort(), BV32, BV32, BV32, BV32)
    sum_i32 = kd.define(
        "sum_i32",
        [mem, acc, addr, n],
        smt.If(
            n == 0, acc, sum_i32(mem, acc + memory.read(mem, addr, 4), addr + 4, n - 1)
        ),
    )
    a0, a1, t0, t1, ra = p["a0"], p["a1"], p["t0"], p["t1"], p["ra"]
    prove_meets_spec(
        p,
        requires=lambda s0: p.pc(s0) == p.address("sum_i32"),
        ensures=lambda s0, t: a0(t) == sum_i32(p.mem(s0), 0, a0(s0), a1(s0)),
        exit=lambda s0: ra(s0),  # RV32 SLEIGH's ret does not clear bit 0
        invariants={
            ".loop": lambda s0, s: smt.And(
                t1(s) != 0,
                sum_i32(p.mem(s), a0(s), t0(s), t1(s))
                == sum_i32(p.mem(s0), 0, a0(s0), a1(s0)),
            )
        },
        # unfold the spec once, at the loop's current arguments
        hints=lambda block, s0, s: [sum_i32.defn(p.mem(s), a0(s), t0(s), t1(s))],
    )


CALLS = """
    .text
    .globl caller
caller:
    call inc64
.ret1:
    mov %rax, %rdi
    call inc64
.ret2:
    ret
inc64:
    lea 1(%rdi), %rax
    ret
"""


@pytest.mark.skipif(
    shutil.which("as") is None or platform.machine() != "x86_64",
    reason="needs an x86-64 assembler",
)
def test_prove_x86_calls_inline(tmp_path):
    """A loop-free callee needs no invariants; each return site is a cut."""
    (tmp_path / "calls.s").write_text(CALLS)
    subprocess.run(["as", tmp_path / "calls.s", "-o", tmp_path / "calls.o"], check=True)
    p = load_binary(str(tmp_path / "calls.o"), ["caller"], name="x86.calls")
    RAX, RDI, RSP, mem = p["RAX"], p["RDI"], p["RSP"], p.mem
    r1, r2 = p.address(".ret1"), p.address(".ret2")

    def returned(s0, s, ret):  # the call's push is the only change to memory
        pushed = memory.write(mem(s0), RSP(s0) - 8, smt.BitVecVal(ret, 64))
        return smt.And(RSP(s) == RSP(s0), mem(s) == pushed)

    prove_meets_spec(
        p,
        requires=lambda s0: p.pc(s0) == p.address("caller"),
        ensures=lambda s0, t: smt.And(RAX(t) == RDI(s0) + 2, RSP(t) == RSP(s0) + 8),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        invariants={
            ".ret1": lambda s0, s: smt.And(returned(s0, s, r1), RAX(s) == RDI(s0) + 1),
            ".ret2": lambda s0, s: smt.And(returned(s0, s, r2), RAX(s) == RDI(s0) + 2),
        },
    )


@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@native_x86
def test_reflect_gcc_elf(tmp_path):
    src = tmp_path / "umax.c"
    src.write_text(
        "#include <stdint.h>\n"
        "uint64_t umax(uint64_t x, uint64_t y) { return x < y ? y : x; }\n"
    )
    exe = tmp_path / "umax"
    subprocess.run(
        ["gcc", "-O2", "-nostdlib", "-static", "-Wl,-e,umax", src, "-o", exe],
        check=True,
    )
    p = load_binary(str(exe), ["umax"], name="elf.umax")
    ret = (0x9000).to_bytes(8, "little")
    out = p.execute(
        p.state(RIP=p.address("umax"), RDI=3, RSI=9, RSP=0x8000, mem={0x8000: ret})
    )
    assert value(p["RAX"](out)) == 9


@pytest.mark.slow  # about 10 s
@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@native_x86
def test_example_fill_u64():
    """The spec and proof in examples/pcode2, for gcc -O2's fill_u64."""
    from examples.pcode2.fill_u64_spec import main

    main()


def holds_on(p, contract, s0):
    """``s0`` meets ``requires``, so the spec is not vacuous, and its run meets the rest."""
    requires, ensures, exit = contract
    kd.prove(requires(s0), unfold=10)
    t = p.execute(s0)
    kd.prove(smt.And(p.pc(t) == exit(s0), ensures(s0, t)), unfold=10)


@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@native_x86
@pytest.mark.parametrize("n", [0, 1, 2, 5])
def test_fill_u64_spec_on_a_buffer(n):
    """A real call meets fill_u64's precondition, and returns as the spec says."""
    from examples.pcode2.fill_u64_spec import ensures, p, requires
    from kdrag.contrib.pcode2.abi import contract

    buffer, stack, ret = 0x10000, 0x20000, 0x30000
    rng = random.Random(n)
    s0 = p.state(
        mem={
            stack: ret.to_bytes(8, "little"),
            buffer - 8: rng.randbytes(8 * n + 16),  # the buffer and a word either side
        },
        RIP=p.address("fill_u64"),
        RDI=buffer,
        RSI=n,
        RDX=0x0123456789ABCDEF,
        RSP=stack,
        RBX=7,  # a callee-saved register, to see it kept
    )
    holds_on(p, contract(p, "fill_u64", requires, ensures), s0)
