import ctypes
import mmap
import platform
import random
import shutil
import subprocess

import pytest

pytest.importorskip("pypcode")

import kdrag as kd  # noqa: E402
from kdrag import smt  # noqa: E402
from kdrag.contrib.pcode2 import memory, reflect  # noqa: E402
from kdrag.contrib.pcode2.proof import bmc, prove_valid_nf, unfolding  # noqa: E402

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
    assert set(p.registers) == {"RAX", "RSP", "RDI", "RIP"}
    text = p.pretty()
    assert "LEA RAX,[RDI + 0x1]" in text
    assert "RAX := s.RDI + #x0000000000000001" in text
    assert "RIP := load64(s.mem, s.RSP)" in text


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


def _native(code: bytes):
    buf = mmap.mmap(
        -1, len(code), prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC
    )
    buf.write(code)
    fn = ctypes.CFUNCTYPE(ctypes.c_uint64, *[ctypes.c_uint64] * 4)(
        ctypes.addressof(ctypes.c_char.from_buffer(buf))
    )
    fn.buf = buf  # keep the mapping alive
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
    insn = p.instructions[BASE]
    assert insn.userops == ("syscall",)
    assert p.blocks[BASE].fault is not None


def test_memory_lemmas():
    # the split proof keeps this fast: about 0.05 s rather than 6 s in one query
    assert memory.load_store_disjoint(64, 8, 8).thm.is_forall()
    assert memory.load_store_disjoint(64, 1, 8).thm.is_forall()
    mem = smt.Array("mem", smt.BitVecSort(64), smt.BitVecSort(8))
    sp = smt.BitVec("sp", 64)
    found = memory.lemmas(memory.read(mem, sp, 4), memory.write(mem, sp, sp))
    assert memory.load_store_disjoint(64, 4, 8) in found


def test_bmc_finds_the_missing_length_check():
    p = rv64("mycpybad")
    a2 = p["a2"]
    cex = bmc(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: True,
        exit=lambda s0: p["ra"](s0) & ~1,
        steps=4,
        facts={BASE: lambda s0, s: smt.ULE(a2(s), a2(s0))},  # len only decreases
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
    pf = prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: a0(t) == a0(s0) + 1,
        exit=lambda s0: ra(s0) & ~1,
        facts={BASE: lambda s0, s: s == s0},
    )
    assert pf.thm.eq(
        p.valid_nf(
            lambda s0: p.pc(s0) == BASE,
            lambda s0, t: a0(t) == a0(s0) + 1,
            lambda s0: ra(s0) & ~1,
        )
    )


def test_prove_rv64_count64():
    """For every 64-bit count, without unwinding: t0 counts up as a0 counts down."""
    p = rv64("count64")
    a0, t0, ra = p["a0"], p["t0"], p["ra"]
    prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: a0(t) == a0(s0),
        exit=lambda s0: ra(s0) & ~1,
        facts={
            0x1000: lambda s0, s: s == s0,
            0x1008: lambda s0, s: smt.And(
                ra(s) == ra(s0), a0(s) != 0, t0(s) + a0(s) == a0(s0)
            ),
            0x1014: lambda s0, s: smt.And(ra(s) == ra(s0), t0(s) == a0(s0)),
        },
    )


def test_prove_x86_count64():
    """Also proves the stack adjustment and that memory is unchanged."""
    p = x86("count64")
    RAX, RDI, RSP = p["RAX"], p["RDI"], p["RSP"]

    def frame(s0, s):
        return smt.And(RSP(s) == RSP(s0), p.mem(s) == p.mem(s0))

    prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: smt.And(
            RAX(t) == RDI(s0), RSP(t) == RSP(s0) + 8, p.mem(t) == p.mem(s0)
        ),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        facts={
            0x1000: lambda s0, s: s == s0,
            0x1007: lambda s0, s: smt.And(
                frame(s0, s), RDI(s) != 0, RAX(s) + RDI(s) == RDI(s0)
            ),
            0x100F: lambda s0, s: smt.And(frame(s0, s), RAX(s) == RDI(s0)),
        },
    )


def test_prove_x86_umax64_with_frame():
    p = x86("umax64")
    RAX, RDI, RSI, RSP = p["RAX"], p["RDI"], p["RSI"], p["RSP"]
    prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: smt.And(
            RAX(t) == smt.If(smt.ULT(RDI(s0), RSI(s0)), RSI(s0), RDI(s0)),
            RSP(t) == RSP(s0) + 8,
            p.unchanged(s0, t, may_change=["RAX", "RSP", "CF", "PF", "ZF", "SF", "OF"]),
        ),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        facts={BASE: lambda s0, s: s == s0},
    )


def test_valid_nf_rejects_a_wrong_spec():
    p = rv64("inc64")
    with pytest.raises(Exception):
        prove_valid_nf(
            p,
            requires=lambda s0: p.pc(s0) == BASE,
            ensures=lambda s0, t: p["a0"](t) == p["a0"](s0) + 2,
            exit=lambda s0: p["ra"](s0) & ~1,
            facts={BASE: lambda s0, s: s == s0},
            timeout=1000,
        )


def test_prove_x86_count64_with_one_cut():
    """Only the loop head has a fact; the other blocks get preconditions."""
    p = x86("count64")
    RAX, RDI, RSP = p["RAX"], p["RDI"], p["RSP"]
    prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == BASE,
        ensures=lambda s0, t: smt.And(
            RAX(t) == RDI(s0), RSP(t) == RSP(s0) + 8, p.mem(t) == p.mem(s0)
        ),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        facts={
            0x1007: lambda s0, s: smt.And(
                RSP(s) == RSP(s0),
                p.mem(s) == p.mem(s0),
                RDI(s) != 0,
                RAX(s) + RDI(s) == RDI(s0),
            )
        },
    )


def test_a_loop_needs_a_cut():
    p = rv64("count64")
    with pytest.raises(ValueError, match="has no cut"):
        prove_valid_nf(
            p,
            requires=lambda s0: p.pc(s0) == BASE,
            ensures=lambda s0, t: True,
            exit=lambda s0: p["ra"](s0) & ~1,
            facts={},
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
    from kdrag.contrib.pcode2.binary import load_binary

    (tmp_path / "sum.s").write_text(SUM_I32)
    obj, exe = tmp_path / "sum.o", tmp_path / "sum"
    as_ = ["riscv64-linux-gnu-as", "-march=rv32imac", "-mabi=ilp32"]
    subprocess.run([*as_, tmp_path / "sum.s", "-o", obj], check=True)
    with pytest.raises(NotImplementedError, match="relocations"):
        load_binary(str(obj))  # cle does not apply RISC-V relocations
    ld = ["riscv64-linux-gnu-ld", "-m", "elf32lriscv", "-e", "sum_i32"]
    subprocess.run([*ld, obj, "-o", exe], check=True)
    p = load_binary(str(exe)).reflect(["sum_i32"], name="rv32.sum_i32")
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
    prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == p.address("sum_i32"),
        ensures=lambda s0, t: a0(t) == sum_i32(p.mem(s0), 0, a0(s0), a1(s0)),
        exit=lambda s0: ra(s0),  # RV32 SLEIGH's ret does not clear bit 0
        facts={
            ".loop": lambda s0, s: smt.And(
                ra(s) == ra(s0),
                p.mem(s) == p.mem(s0),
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
    """A loop-free callee needs no facts; each return site is a cut."""
    from kdrag.contrib.pcode2.binary import load_binary

    (tmp_path / "calls.s").write_text(CALLS)
    subprocess.run(["as", tmp_path / "calls.s", "-o", tmp_path / "calls.o"], check=True)
    p = load_binary(str(tmp_path / "calls.o")).reflect(["caller"], name="x86.calls")
    RAX, RDI, RSP, mem = p["RAX"], p["RDI"], p["RSP"], p.mem
    r1, r2 = p.address(".ret1"), p.address(".ret2")

    def returned(s0, s, ret):  # the call's push is the only change to memory
        pushed = memory.write(mem(s0), RSP(s0) - 8, smt.BitVecVal(ret, 64))
        return smt.And(RSP(s) == RSP(s0), mem(s) == pushed)

    prove_valid_nf(
        p,
        requires=lambda s0: p.pc(s0) == p.address("caller"),
        ensures=lambda s0, t: smt.And(RAX(t) == RDI(s0) + 2, RSP(t) == RSP(s0) + 8),
        exit=lambda s0: p.load(s0, RSP(s0), 8),
        facts={
            ".ret1": lambda s0, s: smt.And(returned(s0, s, r1), RAX(s) == RDI(s0) + 1),
            ".ret2": lambda s0, s: smt.And(returned(s0, s, r2), RAX(s) == RDI(s0) + 2),
        },
    )


@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@native_x86
def test_reflect_gcc_elf(tmp_path):
    from kdrag.contrib.pcode2.binary import load_binary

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
    p = load_binary(str(exe)).reflect(["umax"], name="elf.umax")
    ret = (0x9000).to_bytes(8, "little")
    out = p.execute(
        p.state(RIP=p.address("umax"), RDI=3, RSI=9, RSP=0x8000, mem={0x8000: ret})
    )
    assert value(p["RAX"](out)) == 9


FILL = """
#include <stdint.h>
void fill_u64(uint64_t *a, uint64_t n, uint64_t v) {
  for (uint64_t i = 0; i < n; i++) a[i] = v;
}
"""


@pytest.mark.slow  # about 8 s
@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@native_x86
def test_prove_gcc_fill_u64(tmp_path):
    """gcc -O2 unrolls the loop twice. The spec is an accumulator, like the loop."""
    from kdrag.contrib.pcode2.binary import load_binary

    (tmp_path / "fill.c").write_text(FILL)
    exe = tmp_path / "fill"
    subprocess.run(
        [
            "gcc",
            "-O2",
            "-fno-tree-vectorize",
            "-fcf-protection=none",
            "-nostdlib",
            "-static",
            "-Wl,-e,fill_u64",
            tmp_path / "fill.c",
            "-o",
            exe,
        ],
        check=True,
    )
    p = load_binary(str(exe)).reflect(["fill_u64"], name="gcc.fill_u64")
    RAX, RDI, RSI, RDX, RSP = (p[r] for r in ["RAX", "RDI", "RSI", "RDX", "RSP"])
    mem = p.mem
    BV = smt.BitVecSort(64)
    m = smt.Array("m", BV, smt.BitVecSort(8))
    q, k, v = smt.BitVecs("q k v", 64)
    fill = smt.Function("fill", m.sort(), BV, BV, BV, m.sort())
    fill = kd.define(
        "fill",
        [m, q, k, v],
        smt.If(k == 0, m, fill(memory.write(m, q, v), q + 8, k - 1, v)),
    )
    loop = [a for a, b in p.blocks.items() if a in b.successors][0]  # the unrolled body

    def ret(s):
        return p.load(s, RSP(s), 8)

    def requires(s0):  # the buffer lies below the return address, without wrapping
        a, n, sp = RDI(s0), RSI(s0), RSP(s0)
        return smt.And(
            p.pc(s0) == p.address("fill_u64"),
            smt.ULT(n, 2**60),
            smt.ULE(a, a + 8 * n),
            smt.ULE(a + 8 * n, sp),
            smt.ULE(sp, -16),
        )

    def at_loop(s0, s):  # an even number of limbs left; fill them to finish
        a, n, v = RDI(s0), RSI(s0), RDX(s0)
        left = smt.LShR(RAX(s) - RDI(s), 3)
        return smt.And(
            RAX(s) == a + 8 * n,
            RDX(s) == v,
            RSP(s) == RSP(s0),
            smt.ULE(a, RDI(s)),
            smt.ULT(RDI(s), RAX(s)),
            (RAX(s) - RDI(s)) & 15 == 0,
            p.load(s, RSP(s0), 8) == ret(s0),
            fill(mem(s), RDI(s), left, v) == fill(mem(s0), a, n, v),
        )

    def hints(block, s0, s):
        a, n, v, sp = RDI(s0), RSI(s0), RDX(s0), RSP(s0)
        apart = memory.load_store_disjoint(
            64, 8, 8
        )  # buffer stores miss the return slot
        stores = [i for i in block.instructions if "qword ptr" in i.text]
        if block.address == loop:  # two stores, then 16 bytes on
            t, k = block.exec(s), smt.LShR(RAX(s) - RDI(s), 3)
            once = memory.write(mem(s), RDI(s), RDX(s))
            twice = memory.write(once, RDI(s) + 8, RDX(s))
            return [
                smt.And(mem(t) == twice, RDI(t) == RDI(s) + 16, RAX(t) == RAX(s)).by(
                    *unfolding(block, s)
                ),
                smt.Implies(
                    smt.And(smt.ULT(RDI(s), RAX(s)), (RAX(s) - RDI(s)) & 15 == 0),
                    smt.And(
                        k != 0, k - 1 != 0, smt.LShR(RAX(s) - (RDI(s) + 16), 3) == k - 2
                    ),
                ).by(),
                fill.defn(mem(s), RDI(s), k, RDX(s)),
                fill.defn(once, RDI(s) + 8, k - 1, RDX(s)),
                fill.defn(twice, RDI(s) + 16, k - 2, RDX(s)),
                apart(mem(s), sp, RDI(s) - sp, v),
                apart(once, sp, RDI(s) + 8 - sp, v),
            ]
        if stores:  # odd n: one store before the loop
            return [
                fill.defn(mem(s0), a, n, v),
                fill.defn(memory.write(mem(s0), a, v), a + 8, n - 1, v),
                apart(mem(s0), sp, a - sp, v),
            ]
        if block.address == p.address("fill_u64"):  # n == 0 returns at once
            return [fill.defn(mem(s0), a, n, v)]
        # limbs left on entering the loop
        return [
            smt.Implies(
                smt.ULT(n, 2**60),
                smt.And(
                    smt.LShR(a + 8 * n - a, 3) == n,
                    smt.Implies(n != 0, smt.LShR(a + 8 * n - (a + 8), 3) == n - 1),
                ),
            ).by()
        ]

    prove_valid_nf(
        p,
        requires=requires,
        ensures=lambda s0, t: smt.And(
            mem(t) == fill(mem(s0), RDI(s0), RSI(s0), RDX(s0)), RSP(t) == RSP(s0) + 8
        ),
        exit=ret,
        facts={loop: at_loop},
        hints=hints,
    )
