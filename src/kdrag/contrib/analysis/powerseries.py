"""Convergence of real power series centered at zero."""

from kdrag import Theorem, define
from kdrag.smt import ForAll, Exists, If, Int, IntVal, Lambda, RealVal, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .cauchy import exists_cauchy_cutoff
from .funseries import has_uniform_sum_on, weierstrass_m_test
from .funseq import f
from .series import (
    has_sum_geom,
    is_summable_iff_is_cauchy_cumsum,
    is_summable_of_eventually_abs_le,
)

a = rseq.a
n = Int("n")
x, y, c, eps = Reals("x y c eps")


def power_series_at(a, x):
    return Lambda(n, a[n] * real.pownat(x, n))


power_series_terms = define(
    "analysis.power_series_terms",
    [a],
    Lambda(n, Lambda(x, a[n] * real.pownat(x, n))),
)


@Theorem(ForAll([x, n], x >= 0, n >= 0, real.pownat(x, n) >= 0))
def pownat_nonneg(l):
    x, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x)])
    k = l.fix()
    l.intros()
    l.auto(by=[real.pownat_succ(x, k)])


@Theorem(
    ForAll(
        [x, y, n],
        y != 0,
        n >= 0,
        real.abs(real.pownat(x, n))
        == real.abs(real.pownat(y, n)) * real.pownat(real.abs(x / y), n),
    )
)
def abs_pownat_eq_scaled(l):
    x, y, n = l.fixes()
    l.intros()
    ratio = real.abs(x / y)
    l.have(
        real.abs(x) == real.abs(y) * ratio, by=[real.abs_div(x, y), real.abs_pos_iff(y)]
    )
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x), real.pownat_zero(y), real.pownat_zero(ratio)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[
            real.pownat_succ(x, k),
            real.pownat_succ(y, k),
            real.pownat_succ(ratio, k),
            real.abs_mul(x, real.pownat(x, k)),
            real.abs_mul(y, real.pownat(y, k)),
        ]
    )


@Theorem(
    ForAll(
        [a, eps],
        rseq.is_summable(a),
        eps > 0,
        Exists(n, ForAll(rseq.i, rseq.i >= n, real.abs(a[rseq.i]) < eps)),
    )
)
def exists_abs_term_lt_of_summable(l):
    """The individual terms of a convergent series tend to zero."""
    a, eps = l.fixes()
    _, positive = l.intros()
    sums = rseq.cumsum(a)
    cauchy = l.have(rseq.is_cauchy(sums), by=[is_summable_iff_is_cauchy_cumsum(a)])
    cutoff, close = l.obtain(
        l.specialize(exists_cauchy_cutoff, sums, eps, cauchy, positive)
    )
    l.exists(cutoff + 1)
    i = l.fix()
    l.intro()
    l.specialize(close, i + 1, i)
    l.auto(by=[rseq.cumsum_succ(a, i)])


@Theorem(
    ForAll(
        [a, x, y],
        real.abs(x) < real.abs(y),
        rseq.is_summable(power_series_at(a, y)),
        rseq.is_summable(rseq.abs(power_series_at(a, x))),
    )
)
def power_series_abs_summable_of_summable(l):
    """Abbott 6.5.1. Convergence at y gives absolute convergence inside |y|."""
    a, x, y = l.fixes()
    _, summable = l.intros()
    outer = power_series_at(a, y)
    inner = power_series_at(a, x)
    one_positive = l.have(RealVal(1) > 0, by=[])
    cutoff, bounded = l.obtain(
        l.specialize(exists_abs_term_lt_of_summable, outer, 1, summable, one_positive)
    )
    ratio = real.abs(x / y)
    majorant = rseq.geom(ratio)
    start = If(cutoff >= 0, cutoff, IntVal(0))
    l.have(y != 0, by=[real.abs_pos(x), real.abs_pos_iff(y)])
    l.have(ratio < 1, by=[real.abs_div(x, y), real.abs_pos_iff(y)])
    l.have(rseq.is_summable(majorant))
    with l:
        l.unfold(rseq.is_summable)
        l.exists(1 / (1 - ratio))
        l.auto(by=[has_sum_geom(ratio), real.abs_pos(x / y), real.abs_idem(x / y)])

    absolute = rseq.abs(inner)
    l.have(ForAll(n, n >= start, real.abs(absolute[n]) <= majorant[n]))
    with l:
        k = l.fix()
        l.intro()
        l.specialize(bounded, k)
        xp, yp = real.pownat(x, k), real.pownat(y, k)
        power = real.pownat(ratio, k)
        l.have(real.abs(inner[k]) == real.abs(outer[k]) * power)
        with l:
            l.beta()
            l.auto(
                by=[
                    abs_pownat_eq_scaled(x, y, k),
                    real.abs_mul(a[k], xp),
                    real.abs_mul(a[k], yp),
                ]
            )
        l.auto(
            by=[
                rseq.geom.defn(ratio),
                rseq.abs_ext(inner, k),
                real.abs_idem(inner[k]),
                pownat_nonneg(ratio, k),
                real.abs_pos(x / y),
            ]
        )
    l.auto(by=[is_summable_of_eventually_abs_le(absolute, majorant, start)])


@Theorem(
    ForAll(
        [x, y, n],
        real.abs(x) <= real.abs(y),
        n >= 0,
        real.abs(real.pownat(x, n)) <= real.abs(real.pownat(y, n)),
    )
)
def abs_pownat_le(l):
    x, y, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.pownat_zero(x), real.pownat_zero(y)])
    k = l.fix()
    l.intros()
    xp, yp = real.pownat(x, k), real.pownat(y, k)
    l.auto(
        by=[
            real.pownat_succ(x, k),
            real.pownat_succ(y, k),
            real.abs_mul(x, xp),
            real.abs_mul(y, yp),
            real.abs_pos(x),
            real.abs_pos(yp),
        ]
    )


@Theorem(
    ForAll(
        [a, c],
        rseq.is_summable(rseq.abs(power_series_at(a, c))),
        Exists(
            f,
            has_uniform_sum_on(
                power_series_terms(a), f, real.icc(-real.abs(c), real.abs(c))
            ),
        ),
    )
)
def power_series_uniform_of_abs_summable(l):
    """Abbott 6.5.2. Absolute convergence at c controls the full symmetric interval."""
    a, c = l.fixes()
    l.intro()
    radius = real.abs(c)
    domain = real.icc(-radius, radius)
    majorant = rseq.abs(power_series_at(a, c))
    l.have(
        ForAll(
            x,
            domain[x],
            ForAll(n, n >= 0, real.abs(power_series_terms(a)[n][x]) <= majorant[n]),
        )
    )
    with l:
        point = l.fix()
        l.intro()
        index = l.fix()
        l.intro()
        l.have(
            real.abs(point) <= real.abs(c),
            by=[real.icc.defn(-radius, radius), real.abs.defn(point)],
        )
        l.auto(
            by=[
                power_series_terms.defn(a),
                rseq.abs_ext(power_series_at(a, c), index),
                abs_pownat_le(point, c, index),
                real.abs_mul(a[index], real.pownat(point, index)),
                real.abs_mul(a[index], real.pownat(c, index)),
                real.abs_pos(a[index]),
            ]
        )
    l.auto(by=[weierstrass_m_test(power_series_terms(a), majorant, domain)])
