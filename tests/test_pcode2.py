import ctypes
import mmap
import platform
import random
import shutil
import subprocess

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.pcode2 import UnsupportedPcode, memory, reflect
from kdrag.contrib.pcode2.binary import load_binary
from kdrag.contrib.pcode2.proof import CheckFailed, bmc, prove_meets_spec

X86 = "x86:LE:64:default"
RV64 = "RISCV:LE:64:default"
MOS6502 = "6502:LE:16:default"
BASE = 0x1000

# pcode-lean's examples/routines.S, and isla-lean's RV64I ports of them.
X86_CODE = {
    "inc64": "488d4701c3",
    "umax64": "4889f84839f7480f42c6c3",
    "count64": "31c04885ff740848ffc048ffcf75f8c3",
    "add128": "4889f84801d04889f24811cac3",
    "afgap64": "31c0b00f04019f0fb6c4c3",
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


def test_extra_registers_are_whole_registers():
    # mov eax, 1; ret: an EAX field would alias RAX and never be written
    code = bytes.fromhex("b801000000c3")
    p = reflect(code, X86, [BASE], base=BASE, name="extra.eax", registers=["EAX"])
    assert "EAX" not in p.registers and "RAX" in p.registers
    assert p.subregisters["EAX"] == ("RAX", 0, 32)
    with pytest.raises(KeyError):
        reflect(code, X86, [BASE], base=BASE, name="extra.bad", registers=["XAX"])


def test_memory_space_is_named_by_the_language():
    # The 6502's memory space is "RAM", not "ram": LDA $10; STA $11; RTS.
    p = reflect(bytes.fromhex("a510851160"), MOS6502, [0x200], base=0x200, name="m6502")
    t = p.execute(p.state(PC=0x200, mem={0x10: b"\x2a"}))
    assert smt.simplify(p.load(t, smt.BitVecVal(0x11, 16), 1)).as_long() == 0x2A


def test_undecodable_bytes_name_their_source():
    # JMP $0203 into a byte the 6502 spec cannot decode.
    with pytest.raises(UnsupportedPcode, match="0x203.*reached from 0x200: JMP 0x203"):
        reflect(bytes.fromhex("4c0302ff"), MOS6502, [0x200], base=0x200, name="bad6502")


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


# No 64-bit division or widening multiply: they take 128 bits, which wasm lacks.
MIXED = """
#include <stdint.h>
#include <string.h>
__attribute__((noinline)) static uint32_t crc(uint32_t c, uint8_t b) {
  c ^= b;
  for (int k = 0; k < 8; k++) c = (c >> 1) ^ (-(c & 1) & 0xEDB88320u);
  return c;
}
uint64_t mixed(uint8_t *p, uint64_t n) {
  uint32_t c = ~0u; int16_t s = 5; int64_t t = -1; uint64_t u, h = n;
  for (uint64_t i = 0; i + 8 <= n; i++) {
    memcpy(&u, p + i, 8);
    s = (int16_t)(s * 31 + (int8_t)p[i]);
    t = (t >> 3) + s - (int64_t)((uint32_t)(u >> 9) % (c | 7));
    c = crc(c, p[i]);
    h = (h << 7 | h >> 57) + (u ^ c);
    if (t < s) p[i] ^= (uint8_t)(h >> 13);
    else { uint32_t w = (uint32_t)h / (c | 1); memcpy(p + i + 3, &w, 4); }
    if ((int32_t)c < 0 && s > 100) h -= (uint16_t)t;
  }
  return h ^ (uint64_t)t;
}
"""


@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@pytest.mark.skipif(platform.machine() != "x86_64", reason="runs the native code")
@pytest.mark.parametrize("opt", ["-O0", "-O1", "-O2", "-Os"])
def test_stepper_matches_native(tmp_path, opt):
    from kdrag.contrib.pcode2.run import stepper

    src, obj, lib = (tmp_path / f"mixed.{x}" for x in ("c", "o", "so"))
    src.write_text(MIXED)
    flags = [opt, "-fPIC", "-mgeneral-regs-only", "-fcf-protection=none"]
    subprocess.run(["gcc", *flags, "-c", src, "-o", obj], check=True)
    subprocess.run(["gcc", "-shared", obj, "-o", lib], check=True)
    native = ctypes.CDLL(str(lib)).mixed
    native.argtypes = [ctypes.c_char_p, ctypes.c_uint64]
    native.restype = ctypes.c_uint64

    p = load_binary(str(obj), ["mixed"], name=f"mixed{opt}")
    s = smt.Const("s", p.State)
    machine = stepper(p, s)
    buffer, stack, ret = 0x7F0000000FF0, 0x7FFFF000, 0xDEAD0000
    rng = random.Random(opt)
    for n in (0, 7, 8, 9, 300):
        data = rng.randbytes(n)
        machine.reset()
        machine.load(p.mem(s), buffer, data)
        machine.load(p.mem(s), stack, ret.to_bytes(8, "little"))
        entry = {"RIP": p.address("mixed"), "RSP": stack, "RDI": buffer, "RSI": n}
        for reg, x in entry.items():
            machine.write(p[reg](s), x)
        machine.run(10**6)
        assert machine.read(p.pc(s)) == ret
        c = ctypes.create_string_buffer(data, max(n, 1))
        assert machine.read(p["RAX"](s)) % 2**64 == native(c, n)
        after = bytes(machine.read(p.mem(s), buffer + k) % 256 for k in range(n))
        assert after == c.raw[:n]


def test_stepper_stops_at_a_fault():
    from kdrag.contrib.pcode2.run import stepper

    # mov eax, edi; xor edx, edx; div esi; ret
    code = bytes.fromhex("89f831d2f7f6c3")
    p = reflect(code, X86, [BASE], base=BASE, name="x86.div32")
    s = smt.Const("s", p.State)
    for divisor in (7, 0):
        machine = stepper(p, s, p.state(RIP=BASE, RDI=100, RSI=divisor))
        assert machine.run(10) == (1 if divisor else 0)
        assert machine.read(p.pc(s)) == (0 if divisor else BASE)
        if divisor:
            assert machine.read(p["RAX"](s)) == 100 // divisor


def test_faster_shifts():
    """Shifts by a constant lose the shift, all others stay."""
    from kdrag.contrib.pcode2.run import faster

    for bits in (8, 32, 64):
        x, n = smt.BitVecs("x n", bits)
        for shift in (lambda a, b: a << b, lambda a, b: a >> b, smt.LShR):
            for by in (1, bits // 2, bits - 1):
                t = shift(x, smt.BitVecVal(by, bits))
                assert not any(
                    u.decl().eq(t.decl()) for u in kd.utils.subterms(faster(t))
                )
                kd.prove(faster(t) == t)
            for by in (n, smt.BitVecVal(0, bits), smt.BitVecVal(bits, bits)):
                assert faster(shift(x, by)).eq(shift(x, by))


def test_faster_is_proved_equal():
    """The blocks a stepper runs are those of ``p.exec``, not only on tested inputs."""
    from kdrag.contrib.pcode2.run import effect

    p = x86("count64")
    s = smt.Const("s", p.State)
    for block in p.blocks.values():
        run, spec = effect(p, s, block), block.exec(s)
        defs = [block.exec.defn, *(i.exec.defn for i in block.instructions)]
        counts = {
            t.decl().get_id(): t.decl()
            for i in block.instructions
            for t in kd.utils.subterms(kd.kernel.defns[i.exec].body)
            if smt.is_app(t) and t.decl().name() == "popcount"
        }
        kd.prove(run == spec, by=[*defs, *(c.defn for c in counts.values())])
