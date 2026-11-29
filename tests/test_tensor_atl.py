import subprocess
import sys

import pytest

import kdrag.smt as smt
from kdrag.contrib.tensor import atl


def test_alpha_equal_programs_build_identically():
    n, m = smt.Ints("n m")
    a = atl.gen(n, lambda i: atl.gen(m, lambda j: atl.A[i][j] * atl.A[j][i]))
    b = atl.gen(n, lambda x: atl.gen(m, lambda y: atl.A[x][y] * atl.A[y][x]))
    assert a.eq(b)


def test_derivations_are_closed_theorems():
    assert atl.matmul_tiled.thm.num_vars() == 5
    assert atl.pipeline_fused.thm.num_vars() == 2


@pytest.mark.parametrize("seed", [0, 9, 14])
def test_atl_proofs_across_seeds(seed):
    # The column tiling step under a binder once failed under seed 14.
    subprocess.run(
        [
            sys.executable,
            "-c",
            f"""
import kdrag.smt as smt
import kdrag.theories.real.rseq
smt.set_param("smt.random_seed", {seed})
smt.set_param("sat.random_seed", {seed})
import kdrag.contrib.tensor.atl
""",
        ],
        check=True,
    )
