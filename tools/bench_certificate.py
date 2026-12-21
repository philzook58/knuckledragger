"""Batch test the Lean printer and grind on saved single-query SMT-LIB files.

Usage: python tools/bench_certificate.py DIR (with Mathlib on LEAN_PATH).
These are isolated sequents. This does not validate the original serialization.
"""

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import time

import z3
from kdrag.contrib.certificate._printer import Printer


def run(directory: Path):
    start = time.monotonic()
    header = [
        "import Mathlib.Basic.Real.Basic",
        "open Classical",
        "set_option autoImplicit false",
    ]
    queries = {}
    refused = Counter()
    for i, path in enumerate(sorted(directory.glob("*.smt2"))):
        pr = Printer()
        try:
            fs = z3.parse_smt2_file(str(path))
            goal = pr.expr(z3.Not(z3.And(list(fs))))
            if pr.lets:
                raise ValueError("name registered in kdrag")
        except (NotImplementedError, z3.Z3Exception, ValueError) as exc:
            refused[str(exc).splitlines()[0]] += 1
            continue
        line = len(header) + len(queries) + 1
        queries[line] = (
            path,
            f"theorem query{i} {' '.join(pr.params)} : {goal} := by grind",
        )

    def check(queries):
        source = "\n".join(header + [s for _, s in queries.values()]) + "\n"
        result = subprocess.run(
            ["elan", "run", "leanprover/lean4:v4.35.0", "lean", "--stdin"],
            input=source,
            text=True,
            capture_output=True,
            timeout=180,
        )
        return source, result

    print(f"{len(queries)} printable in {time.monotonic() - start:.2f}s", refused)
    _, result = check(queries)
    failed = {
        int(i) for i in re.findall(r"^<stdin>:(\d+):\d+: error", result.stdout, re.M)
    }
    if result.returncode and (not failed or not failed.issubset(queries)):
        raise RuntimeError(result.stderr + result.stdout[:1000])
    print("Failed", [queries[i][0].name for i in sorted(failed)])
    good = {i: v for i, v in queries.items() if i not in failed}
    start = time.monotonic()
    source, result = check(good)
    if result.returncode:
        raise RuntimeError(result.stderr + result.stdout[:1000])
    print(
        f"{len(good)} checked in {time.monotonic() - start:.2f}s, {len(source.encode())} Lean bytes, "
        f"{sum(p.stat().st_size for p, _ in good.values())} SMT bytes"
    )


if __name__ == "__main__":
    run(Path(sys.argv[1]))
