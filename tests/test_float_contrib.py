import shutil
import subprocess
import sys

import pytest


@pytest.mark.parametrize("seed", [0, 3, 7])
def test_float_proofs(seed):
    # Fresh process per seed; every solver call must stay fast.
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
import kdrag.contrib.float.flt as flt
import kdrag.contrib.float.eft
import kdrag.contrib.float.cosine
import kdrag.contrib.float.discriminant
import kdrag.contrib.float.summation
import kdrag.contrib.float.dot
import kdrag.contrib.float.anysum
import kdrag.contrib.float.fixed as fixed
for fmt in [flt.binary16, flt.binary32, flt.binary64]:
    flt.rnd_n_pt_error(fmt)
for n, k in [(8, 4), (16, 15), (32, 16)]:
    fixed.fx_real_mem_fix(n)
    fixed.fx_add_exact(n)
    fixed.rnd_dn_pt_fx_mul_trunc(n, k)
    fixed.rnd_n_pt_fx_mul_round(n, k)
solves = [(thm, elapsed) for tag, thm, elapsed in config.perf_log
          if tag == "solver.check"]
assert solves
for thm, elapsed in solves:
    assert elapsed < 0.5, ("solver.check", thm, elapsed)
""",
            str(seed),
        ],
        check=True,
    )


def test_bitwuzla_sterbenz_binary64():
    import kdrag as kd
    import kdrag.smt as smt
    from kdrag.smt import And, Implies, Or, RNE, RTN, RTP

    S = smt.Float64()
    x, y = smt.FPs("x y", S)
    two = smt.FPVal(2.0, S)

    def finite(z):
        return Or(smt.fpIsNormal(z), smt.fpIsSubnormal(z), smt.fpIsZero(z))

    # Sterbenz: y/2 <= x <= 2y makes x - y exact, i.e. both directed roundings agree.
    kd.prove(
        smt.ForAll(
            [x, y],
            Implies(
                And(
                    finite(x),
                    finite(y),
                    smt.fpLEQ(smt.fpDiv(RNE(), y, two), x),
                    smt.fpLEQ(x, smt.fpMul(RNE(), two, y)),
                ),
                smt.fpEQ(smt.fpSub(RTN(), x, y), smt.fpSub(RTP(), x, y)),
            ),
        ),
        solver="bitwuzla",
        timeout=10_000,
    )


def test_bitwuzla_fast2sum_binary16():
    """Bit-level twin of `eft.fast2sum`: both later operations of Fast2Sum are exact."""
    import kdrag as kd
    import kdrag.smt as smt
    from kdrag.smt import And, Implies, Or, RNE, RTN, RTP

    def finite(z):
        return Or(smt.fpIsNormal(z), smt.fpIsSubnormal(z), smt.fpIsZero(z))

    def exact(op, *args):
        return smt.fpEQ(op(RTN(), *args), op(RTP(), *args))

    x, y = smt.FPs("x y", smt.Float16())
    rh = smt.fpAdd(RNE(), x, y)
    t = smt.fpSub(RNE(), x, rh)
    kd.prove(
        smt.ForAll(
            [x, y],
            Implies(
                And(
                    finite(x),
                    finite(y),
                    finite(rh),
                    smt.fpLEQ(smt.fpAbs(y), smt.fpAbs(x)),
                ),
                And(exact(smt.fpSub, x, rh), exact(smt.fpAdd, y, t)),
            ),
        ),
        solver="bitwuzla",
        timeout=20_000,
    )


@pytest.mark.slow
def test_bitwuzla_twosum_binary16():
    """Bit-level twin of `eft.twosum`: every step after t = RN(rh - x) is exact (about 20 s)."""
    import kdrag as kd
    import kdrag.smt as smt
    from kdrag.smt import And, Implies, Or, RNE, RTN, RTP

    def finite(z):
        return Or(smt.fpIsNormal(z), smt.fpIsSubnormal(z), smt.fpIsZero(z))

    def exact(op, *args):
        return smt.fpEQ(op(RTN(), *args), op(RTP(), *args))

    x, y = smt.FPs("x y", smt.Float16())
    rh = smt.fpAdd(RNE(), x, y)
    t = smt.fpSub(RNE(), rh, x)
    v = smt.fpSub(RNE(), rh, t)
    dx = smt.fpSub(RNE(), x, v)
    dy = smt.fpSub(RNE(), y, t)
    # finiteness of the intermediates rules out the overflow case where 2Sum fails
    no_overflow = And(finite(rh), finite(t), finite(v), finite(dx), finite(dy))
    kd.prove(
        smt.ForAll(
            [x, y],
            Implies(
                And(finite(x), finite(y), no_overflow),
                And(
                    exact(smt.fpSub, rh, t),
                    exact(smt.fpSub, x, v),
                    exact(smt.fpSub, y, t),
                    exact(smt.fpAdd, dx, dy),
                ),
            ),
        ),
        solver="bitwuzla",
        timeout=120_000,
    )


@pytest.mark.skipif(
    shutil.which("gappa") is None, reason="Gappa binary is not installed"
)
def test_gappa_cosine_rounding():
    """Gappa bounds the rounding error of the binary32 cosine program by 1025 * 2^-35."""
    from fractions import Fraction

    import kdrag.smt as smt
    import kdrag.solvers.gappa as gappa
    from kdrag.contrib.float.cosine import half, program, x

    s = gappa.GappaSolver()
    s.add(smt.And(x >= smt.RealVal("-1/32"), x <= smt.RealVal("1/32")))
    lo, hi = s.bound(program - (1 - x * x * half))
    assert hi <= Fraction(1025, 2**35) and lo >= -Fraction(1025, 2**35)
