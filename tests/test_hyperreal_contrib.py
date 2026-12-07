import subprocess
import sys

import pytest

import kdrag as kd
import kdrag.smt as smt

MODULES = "star transfer hyperreal nsa hseq hlim hderiv hcont hint"


@pytest.mark.parametrize(
    "first,seed",
    [
        ("kdrag.theories.real", 0),
        ("kdrag.theories.real", 3),
        ("kdrag.contrib.analysis.deriv", 0),
        ("kdrag.contrib.analysis.deriv", 7),
    ],
)
def test_hyperreal_proofs(first, seed):
    # Fresh process: U is chosen once, and import order and seed vary.
    subprocess.run(
        [
            sys.executable,
            "-c",
            """
import importlib
import sys
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[1]))
importlib.import_module(sys.argv[2])
for m in sys.argv[3].split():
    importlib.import_module("kdrag.contrib.hyperreal." + m)
""",
            str(seed),
            first,
            MODULES,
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
    exists_x = smt.Lambda(n, smt.Exists(x, x > smt.ToReal(n)))
    picked = smt.Lambda(n, X[n] > smt.ToReal(n))
    kd.prove(
        smt.Implies(U[exists_x], U[picked]),
        by=[spec, U_mono(exists_x, picked)],
    )


def test_transfer_gives_standard_sentence():
    from kdrag.contrib.hyperreal.hyperreal import X, Y, heq, hlt
    from kdrag.contrib.hyperreal.transfer import transfer

    thm = smt.ForAll([X, Y], smt.Or(hlt(X, Y), heq(X, Y), hlt(Y, X)))
    x, y = smt.Reals("x y")
    std = smt.ForAll(x, smt.ForAll(y, smt.Or(x < y, x == y, y < x)))
    pf = transfer(thm)
    assert pf.thm.arg(0).eq(thm)
    kd.prove(pf.thm.arg(1) == std)


def test_transfer_rejects_non_pointwise_use():
    from kdrag.contrib.hyperreal.hyperreal import X
    from kdrag.contrib.hyperreal.star import U, n
    from kdrag.contrib.hyperreal.transfer import TransferError, transfer

    # X[n + 1] is a shift, not an internal (pointwise) use of X.
    shifted = smt.ForAll(X, U[smt.Lambda(n, X[n + 1] > X[n])])
    with pytest.raises(TransferError, match="other than pointwise"):
        transfer(shifted)
