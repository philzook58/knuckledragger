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
from kdrag.contrib.pcode2.proof import prove_valid_nf  # noqa: E402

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
    out = p.run(p.state(pc=BASE, a0=7, ra=0x2000))
    assert (value(p["a0"](out)), value(p.pc(out))) == (7, 0x2000)

    p = rv64("scan64")
    limbs = [0x10, 0x300, 0x8000000000000001]
    data = b"".join(x.to_bytes(8, "little") for x in limbs)
    out = p.run(p.state(pc=BASE, a0=3, a1=0x4000, ra=0x2000, mem={0x4000: data}))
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
    out = p.run(p.state(RIP=BASE, RSP=0x8000, mem={0x8000: ret}, **regs))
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
    assert memory.load_store(64, 8).thm.is_forall()
    assert memory.load_store_disjoint(64, 4, 1).thm.is_forall()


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


@pytest.mark.skipif(shutil.which("gcc") is None, reason="needs gcc")
@native_x86
def test_reflect_gcc_elf(tmp_path):
    from kdrag.contrib.pcode2.elf import load_elf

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
    elf = load_elf(str(exe))
    p = reflect(elf.image, elf.langid, [elf.symbols["umax"]], name="elf.umax")
    ret = (0x9000).to_bytes(8, "little")
    out = p.run(
        p.state(RIP=elf.symbols["umax"], RDI=3, RSI=9, RSP=0x8000, mem={0x8000: ret})
    )
    assert value(p["RAX"](out)) == 9
