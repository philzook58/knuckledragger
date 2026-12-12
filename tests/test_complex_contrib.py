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

config.admit_enabled = False
import kdrag.contrib.analysis.ivt
import kdrag.contrib.analysis.mvt
import kdrag.contrib.analysis.funseries
import kdrag.contrib.analysis.series
import kdrag.contrib.analysis.limsup
import kdrag.contrib.analysis.root

config.timing = True
import kdrag.contrib.complex.cseq
import kdrag.contrib.complex.polar
import kdrag.contrib.complex.cubic
import kdrag.contrib.complex.cseries
import kdrag.contrib.complex.compact
import kdrag.contrib.complex.funseries
import kdrag.contrib.complex.partial
import kdrag.contrib.complex.stereographic
import kdrag.contrib.complex.circles
import kdrag.contrib.complex.polynomial
import kdrag.contrib.complex.cauchy_riemann
import kdrag.contrib.complex.powerseries
import kdrag.contrib.complex.powerseries_deriv
import kdrag.contrib.complex.powerseries_higher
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
