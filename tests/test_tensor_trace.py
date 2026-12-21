import subprocess
import sys

import numpy as np
import pytest

import kdrag.smt as smt
from kdrag.contrib.tensor import flash
from kdrag.contrib.tensor.trace import Sym


def test_flash_row_runs_on_numpy_arrays():
    # The traced functions are ordinary NumPy code; large scores would overflow
    # exp without the max.
    rng = np.random.default_rng(0)
    s, v = 50 * rng.normal(size=40), rng.normal(size=40)
    want = flash.attention_row(s, v)
    # NumPy has no max of an empty block, so both blocks are nonempty here.
    for k in (1, 17, 39):
        assert np.isclose(flash.flash_row(s, v, k), want)


def test_trace_broadcasts_and_reduces_along_an_axis():
    n, m = smt.Ints("n m")
    A = smt.Const(
        "A", smt.ArraySort(smt.IntSort(), smt.ArraySort(smt.IntSort(), smt.RealSort()))
    )
    # Row-wise softmax of an n x m matrix: the row max has shape (n, 1).
    X = Sym.array(A, n, m)
    p = np.exp(X - X.max(axis=1, keepdims=True))
    out = p / p.sum(axis=1, keepdims=True)
    assert out.shape == (n, m)
    assert out.term().sort() == A.sort()


@pytest.mark.parametrize("seed", [0, 1, 2])
def test_flash_proofs_across_seeds(seed):
    # Fresh process: the definitions are made at import.
    subprocess.run(
        [
            sys.executable,
            "-c",
            """
import sys
import kdrag.config as config
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[1]))
config.timing = True
import kdrag.contrib.tensor.flash
solves = [(thm, t) for tag, thm, t in config.perf_log if tag == "solver.check"]
assert solves
for thm, t in solves:
    assert t < 0.5, ("solver.check", thm, t)
""",
            str(seed),
        ],
        check=True,
    )
