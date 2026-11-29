import pytest
import subprocess
import sys

import kdrag as kd
import kdrag.smt as smt
import kdrag.real as real
from kdrag.real.cont import has_lim_at_add, has_lim_at_mul


def test_limits_at_removable_discontinuities():
    # The values at zero differ from the limits, so continuity cannot be assumed.
    zero, two, three = smt.RealVal(0), smt.RealVal(2), smt.RealVal(3)
    f = smt.Store(smt.K(smt.RealSort(), two), zero, 1)
    g = smt.Store(smt.K(smt.RealSort(), three), zero, 4)
    lf = kd.prove(
        real.has_lim_at(f, zero, two), by=[real.has_lim_at.defn, real.abs.defn]
    )
    lg = kd.prove(
        real.has_lim_at(g, zero, three), by=[real.has_lim_at.defn, real.abs.defn]
    )
    sum_limit = has_lim_at_add(f, g, zero, two, three)(lf, lg)
    product_limit = has_lim_at_mul(f, g, zero, two, three)(lf, lg)
    # Pointwise addition creates fresh lambda binders on each call, so compare
    # the proven proposition semantically rather than requiring identical ASTs.
    kd.prove(real.has_lim_at(f + g, zero, 5), by=[sum_limit])
    kd.prove(real.has_lim_at(f * g, zero, 6), by=[product_limit])


@pytest.mark.parametrize(
    "modules,seed",
    [
        ("kdrag.real.cont", 0),
        ("kdrag.contrib.analysis.cont", 0),
        ("kdrag.real.rseq", 0),
        ("deriv", 0),
        ("integral", 0),
        ("cont deriv rseq finsum integral ftc", 0),
        ("ftc integral finsum rseq deriv cont", 1),
        ("rseq integral cont finsum deriv ftc", 7),
        ("sin cos", 0),
        ("cos sin", 7),
        ("exp log inverse_trig differentiable polynomial sqrt", 0),
        ("inverse_trig log differentiable", 7),
        ("all differentiable", 0),
        ("cauchy", 0),
        ("contraction", 0),
        ("compact", 0),
        ("connected", 0),
        ("ivt", 0),
        ("darboux", 0),
        ("mvt", 0),
        ("funseq", 0),
        ("diff_limit", 0),
        ("funseries", 2),
        ("powerseries", 2),
        ("power_series_derivative", 2),
        ("taylor", 2),
        ("weierstrass interpolation", 2),
        ("null_union lebesgue_criterion darboux_ftc darboux_limit", 2),
        ("cauchy finsum rseq series contraction", 1),
        (
            "lhopital sine ftc cauchy contraction compact connected "
            "ivt darboux mvt funseq diff_limit funseries powerseries power_series_derivative taylor "
            "interpolation weierstrass darboux_interval darboux_discontinuity darboux_split "
            "darboux_algebra darboux_limit darboux_ftc oscillation lebesgue_criterion "
            "lebesgue_necessity",
            7,
        ),
        ("series lhopital", 0),
        ("lhopital sine", 7),
    ],
)
def test_analysis_proofs(modules, seed):
    # Import in a fresh process: re-executing rseq would redefine its chosen lim.
    subprocess.run(
        [sys.executable, "-c", """
import importlib
import sys
import kdrag.config as config
import kdrag.smt as smt
smt.set_param("smt.random_seed", int(sys.argv[2]))
import kdrag.real
import kdrag.int

config.timing = True
for module in sys.argv[1].split():
    importlib.import_module(module if "." in module else "kdrag.contrib.analysis." + module)
assert not any(name.startswith("kdrag.contrib.junk_drawer") for name in sys.modules)
solves = [(thm, elapsed) for tag, thm, elapsed in config.perf_log
          if tag == "solver.check"]
assert solves
durations = [elapsed for _, elapsed in solves]
print(f"Z3 checks: {len(solves)}, total {sum(durations):.4f}s, max {max(durations):.4f}s")
for thm, elapsed in solves:
    assert elapsed < 0.5, ("solver.check", thm, elapsed)
""", modules, str(seed)],
        check=True,
    )


def test_lim_lemma_composes_limit_rules():
    import kdrag.real.rseq as seq
    from kdrag.contrib.analysis.rseq import lim_lemma

    a, b, c = smt.Consts("lim_a lim_b lim_c", real.RSeq)
    e = a * b + seq.smul(2, a)
    # Leaves get limits in order of first occurrence.
    pf = lim_lemma(e)(smt.RealVal(1), smt.RealVal(2))
    kd.prove(
        smt.Implies(smt.And(seq.has_lim(a, 1), seq.has_lim(b, 2)), seq.has_lim(e, 4)),
        by=[pf],
    )
    # Side conditions of the rules become premises.
    quot = lim_lemma(a / (c + seq.const(1)))
    assert "!= 0" in str(quot.thm)


def test_lim_lemma_on_real_terms_in_index():
    import kdrag.real.rseq as seq
    from kdrag.contrib.analysis.rseq import lim_lemma

    a = smt.Const("lim_a", real.RSeq)
    n = smt.Int("lim_n")
    e = 1 + 2 * a[n] / (1 + 3 * a[n] - 4 * a[n] ** 2)
    pf = lim_lemma(e, n)(smt.RealVal(0))
    kd.prove(
        smt.Implies(seq.has_lim(a, 0), seq.has_lim(smt.Lambda([n], e), 1)), by=[pf]
    )
    # 1/n has a known limit, so only a needs a premise.
    inv = lim_lemma(a[n] + smt.RealVal(1) / n, n)
    assert inv.thm.num_vars() == 1
    # Unrecognized terms in n, such as a shifted sequence, are atoms.
    shifted = lim_lemma(a[n + 1] - a[n], n)
    assert "Lambda" in str(shifted.thm.body().arg(0))



def test_babylonian_sqrt_bounds():
    from kdrag.contrib.analysis.sqrt import sqrt_bnd

    for depth in (0, 3):
        bounds = sqrt_bnd(depth)
        for value in (smt.RealVal(0), smt.RealVal(2)):
            kd.prove(
                smt.And(
                    real.sqrt_lower(depth, value) <= real.sqrt(value),
                    real.sqrt(value) <= real.sqrt_upper(value, depth),
                ),
                by=[bounds(value)],
            )


def test_rw_finsum_comm_higher_order_pattern():
    from kdrag.contrib.analysis.finsum import finsum_comm
    from kdrag.real.rseq import finsum

    # The body A[i, j] * B[j, k] is not literally F[i, j]; rw must solve for F.
    M = smt.ArraySort(smt.IntSort(), smt.IntSort(), smt.RealSort())
    A, B = smt.Consts("A B", M)
    i, j, k, m, n = smt.Ints("i j k m n")
    body = A[i, j] * B[j, k]
    lhs = finsum(smt.Lambda([i], finsum(smt.Lambda([j], body), m)), n)
    rhs = finsum(smt.Lambda([j], finsum(smt.Lambda([i], body), n)), m)
    l = kd.Lemma(smt.ForAll([A, B, k, m, n], lhs == rhs))
    l.fixes()
    l.rw(finsum_comm)
    l.auto()
    l.qed()
