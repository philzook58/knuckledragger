import subprocess
import sys

import pytest


@pytest.mark.parametrize("seed", [0, 3, 7])
def test_complex_proofs(seed):
    # Fresh process per seed; every solver call must stay under 0.5s.
    subprocess.run(
        [
            sys.executable,
            "-c",
            """
import sys
import kdrag.config as config
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[1]))
import kdrag.contrib.analysis.rseq

config.timing = True
import kdrag.contrib.complex.cseq
solves = [(thm, elapsed) for tag, thm, elapsed in config.perf_log
          if tag == "solver.check"]
assert solves
for thm, elapsed in solves:
    assert elapsed < 0.5, ("solver.check", thm, elapsed)
print(len(solves), max(e for _, e in solves))
""",
            str(seed),
        ],
        check=True,
    )
