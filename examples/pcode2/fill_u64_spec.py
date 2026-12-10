"""fill_u64, compiled by gcc -O2: every word of the buffer becomes v.

The call returns to its caller (``subroutine``) with the n words at a set
to v and the rest of memory as it was. The buffer must not wrap around or
overlap the return address.
"""

import subprocess
import tempfile
from pathlib import Path

import kdrag as kd
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, subroutine
from kdrag.contrib.pcode2.binary import load_binary
from kdrag.smt import And, BitVec, BoolRef, ForAll, Implies, ULE, ULT

source = Path(__file__).with_name("fill_u64.c")
exe = Path(tempfile.mkdtemp()) / "fill_u64"
subprocess.run(
    [
        "gcc",
        "-O2",
        "-fno-tree-vectorize",
        "-fcf-protection=none",
        "-nostdlib",
        "-static",
        "-Wl,-e,fill_u64",
        source,
        "-o",
        exe,
    ],
    check=True,
)
p = load_binary(str(exe)).reflect(["fill_u64"], name="fill_u64")
mem, RSP = p.mem, p["RSP"]
i = BitVec("i", 64)


def requires(s0):
    a, n, v = arguments(p, s0)[:3]
    return And(
        ULT(n, 2**60),  # 8 * n does not overflow
        ULE(a, a + 8 * n),  # the buffer does not wrap around
        memory.disjoint(a, 8 * n, RSP(s0), 8),  # nor overlap the return address
    )


def ensures(s0, t):
    a, n, v = arguments(p, s0)[:3]
    return And(
        ForAll([i], Implies(ULT(i, n), memory.read(mem(t), a + 8 * i, 8) == v)),
        memory.only_changed(mem(s0), mem(t), a, 8 * n),
    )


fill_u64_spec: BoolRef = subroutine(p, "fill_u64", requires, ensures)


def main() -> kd.Proof:
    from examples.pcode2.fill_u64_proof import prove_fill_u64

    pf = prove_fill_u64(p, requires, ensures)
    assert pf.thm.eq(fill_u64_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
