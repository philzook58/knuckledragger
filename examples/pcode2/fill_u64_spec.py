"""fill_u64, compiled by gcc -O2, does what its C loop does.

The spec is a model: ``fill``, the C loop as a function on memory
(``fill_u64_model``, which also proves what it means). The call returns to its
caller (``subroutine``) with memory ``fill(m0, a, n, v)``, where ``m0`` is
memory at the call. The buffer must not wrap around or
overlap the return address.
"""

import subprocess
import tempfile
from pathlib import Path

import kdrag as kd
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, subroutine
from kdrag.contrib.pcode2.binary import load_binary
from kdrag.smt import And, BoolRef, ULE, ULT

from examples.pcode2.fill_u64_model import fill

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
p = load_binary(str(exe), ["fill_u64"], name="fill_u64")
mem, RSP = p.mem, p["RSP"]


def requires(s0):
    a, n, v = arguments(p, s0)[:3]
    return And(
        ULT(n, 2**60),  # 8 * n does not overflow
        ULE(a, a + 8 * n),  # the buffer does not wrap around
        memory.disjoint(a, 8 * n, RSP(s0), 8),  # nor overlap the return address
    )


def ensures(s0, t):
    a, n, v = arguments(p, s0)[:3]
    return mem(t) == fill(mem(s0), a, n, v)


fill_u64_spec: BoolRef = subroutine(p, "fill_u64", requires, ensures)


def main() -> kd.Proof:
    from examples.pcode2.fill_u64_proof import prove_fill_u64

    pf = prove_fill_u64(p, requires, ensures)
    assert pf.thm.eq(fill_u64_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
