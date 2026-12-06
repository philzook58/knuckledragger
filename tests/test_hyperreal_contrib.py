import subprocess
import sys

import pytest

import kdrag as kd
import kdrag.smt as smt


@pytest.mark.parametrize("seed", [0, 3, 7])
def test_star_proofs(seed):
    # Import in a fresh process so U is chosen once under the given seed.
    subprocess.run(
        [
            sys.executable,
            "-c",
            """
import sys
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[1]))
import kdrag.contrib.hyperreal.star
""",
            str(seed),
        ],
        check=True,
    )


def test_choice_seq_picks_witness():
    from kdrag.contrib.hyperreal.star import U, U_mono, choice_seq, n

    pick, spec = choice_seq(smt.RealSort())
    x = smt.Real("x")
    Pn = smt.Lambda([n, x], x > smt.ToReal(n))
    X = pick(Pn)
    # Wherever a witness exists the chosen sequence is one, so it is a witness
    # almost everywhere.
    exists_x = smt.Lambda([n], smt.Exists([x], x > smt.ToReal(n)))
    picked = smt.Lambda([n], X[n] > smt.ToReal(n))
    kd.prove(
        smt.Implies(U[exists_x], U[picked]),
        by=[spec, U_mono(exists_x, picked)],
    )
