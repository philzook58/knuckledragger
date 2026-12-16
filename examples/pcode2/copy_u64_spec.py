"""copy_u64, compiled by gcc -O2, does what its C loop does.

The spec is a model: ``copy``, the C loop as a function on memory
(``copy_u64_model``, which also proves what it means). The call returns to its
caller (``subroutine``) with memory ``copy(m0, d, s, n)``, where ``m0`` is
memory at the call. The source may overlap the destination: the model says
what the loop does then. The destination must not wrap around or overlap the
return address.
"""

import subprocess
import tempfile
from pathlib import Path

import kdrag as kd
from kdrag.contrib.pcode2 import memory
from kdrag.contrib.pcode2.abi import arguments, subroutine
from kdrag.contrib.pcode2.binary import load_binary
from kdrag.smt import And, BoolRef, ULE, ULT

from examples.pcode2.copy_u64_model import copy

source = Path(__file__).with_name("copy_u64.c")
exe = Path(tempfile.mkdtemp()) / "copy_u64"
subprocess.run(
    [
        "gcc",
        "-O2",
        "-fno-tree-vectorize",
        "-fcf-protection=none",
        "-nostdlib",
        "-static",
        "-Wl,-e,copy_u64",
        source,
        "-o",
        exe,
    ],
    check=True,
)
p = load_binary(str(exe), ["copy_u64"], name="copy_u64")
mem, RSP = p.mem, p["RSP"]


def requires(s0):
    d, s, n = arguments(p, s0)[:3]
    return And(
        ULT(n, 2**60),  # 8 * n does not overflow
        ULE(d, d + 8 * n),  # the destination does not wrap around
        memory.disjoint(d, 8 * n, RSP(s0), 8),  # nor overlap the return address
    )


def ensures(s0, t):
    d, s, n = arguments(p, s0)[:3]
    return mem(t) == copy(mem(s0), d, s, n)


copy_u64_spec: BoolRef = subroutine(p, "copy_u64", requires, ensures)


def main() -> kd.Proof:
    from examples.pcode2.copy_u64_proof import prove_copy_u64

    pf = prove_copy_u64(p, requires, ensures)
    assert pf.thm.eq(copy_u64_spec)
    return pf


if __name__ == "__main__":
    print(kd.pretty_expr(main().thm))
