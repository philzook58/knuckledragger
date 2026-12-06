"""Sine and cosine defined by convergent power series."""

from kdrag import Theorem, define
from kdrag.smt import Exists, ForAll, If, Int, Lambda, Real, RealVal, ToInt, ToReal
from kdrag.theories.int import fact, fact_ge_1, induct_nat
from kdrag.contrib.junk_drawer.real import rseq

from . import real
from .deriv import cont_at_of_has_deriv_at, has_deriv_at
from .power_series_derivative import deriv_coefficients, has_deriv_at_power_series_sum
from .powerseries import power_series_at, power_series_sum
from .series import (
    exists_has_sum_of_geometric_decay,
    has_sum_error_of_geometric_decay,
    is_summable_of_eventually_abs_le,
)

__all__ = [
    "sin",
    "cos",
    "sin_coefficients",
    "cos_coefficients",
    "sin_series_summable",
    "sin_zero",
    "cos_zero",
    "has_deriv_at_sin",
    "sin_is_cont",
    "has_lim_at_sin_div_zero",
]


x, total = Real("x"), Real("total")
n = Int("n")
t = Real("t")
half = RealVal("1/2")

sin_coefficients = Lambda(
    n, If(n % 2 == 1, real.pownat(RealVal(-1), n / 2) / ToReal(fact(n)), 0)
)
cos_coefficients = deriv_coefficients(sin_coefficients)

sin = define("analysis.sin", x, power_series_sum(sin_coefficients)[x])
cos = define("analysis.cos", x, power_series_sum(cos_coefficients)[x])


@Theorem(ForAll(n, n >= 0, real.abs(real.pownat(RealVal(-1), n)) == 1))
def _abs_sign_power(l):
    index = l.fix()
    l.intro()
    l.induct(index, using=induct_nat)
    l.auto(by=[real.pownat_zero(RealVal(-1)), real.abs.defn(1)])
    k = l.fix()
    l.intro()
    l.auto(by=[real.pownat_succ(RealVal(-1), k), real.abs.defn])


@Theorem(ForAll(x, rseq.is_summable(power_series_at(sin_coefficients, x))))
def sin_series_summable(l):
    point = l.fix()
    terms = power_series_at(sin_coefficients, point)
    majorant = Lambda(n, real.abs(real.pownat(point, n)) / ToReal(fact(n)))
    cutoff = 2 * ToInt(real.abs(point)) + 2
    l.have(
        ForAll(
            n, n >= cutoff, real.abs(majorant[n + 1]) <= half * real.abs(majorant[n])
        )
    )
    with l:
        k = l.fix()
        l.intro()
        l.have(k >= 0, by=[real.abs_pos(point)])
        l.have(2 * real.abs(point) <= ToReal(k + 1), by=[])
        l.have(
            ToReal(fact(k + 1)) == ToReal(k + 1) * ToReal(fact(k)),
            by=[fact.defn(k + 1)],
        )
        l.have(
            real.abs(real.pownat(point, k + 1))
            == real.abs(point) * real.abs(real.pownat(point, k)),
            by=[real.pownat_succ(point, k), real.abs_mul(point, real.pownat(point, k))],
        )
        l.auto(by=[fact_ge_1(k), fact_ge_1(k + 1), real.abs.defn])
    l.have(
        Exists(total, rseq.has_sum(majorant, total)),
        by=[exists_has_sum_of_geometric_decay(majorant, half, cutoff)],
    )
    l.have(rseq.is_summable(majorant), by=[rseq.is_summable.defn(majorant)])
    l.have(ForAll(n, n >= 0, real.abs(terms[n]) <= majorant[n]))
    with l:
        k = l.fix()
        l.intro()
        l.have(
            real.abs(real.pownat(RealVal(-1), k / 2)) == 1, by=[_abs_sign_power(k / 2)]
        )
        l.auto(by=[fact_ge_1(k), real.abs.defn])
    l.auto(by=[is_summable_of_eventually_abs_le(terms, majorant, 0)])


@Theorem(ForAll(x, has_deriv_at(Lambda(t, sin(t)), cos(x), x)))
def has_deriv_at_sin(l):
    point = l.fix()
    larger = real.abs(point) + 1
    f = power_series_sum(sin_coefficients)
    l.have(Lambda(x, sin(x)) == f, by=[sin.defn])
    l.auto(
        by=[
            has_deriv_at_power_series_sum(sin_coefficients, point, larger),
            sin_series_summable(larger),
            cos.defn(point),
            real.abs.defn(larger),
            real.abs_pos(point),
        ]
    )


@Theorem(real.is_cont(Lambda(x, sin(x))))
def sin_is_cont(l):
    l.unfold(real.is_cont)
    point = l.fix()
    f = Lambda(x, sin(x))
    l.auto(by=[has_deriv_at_sin(point), cont_at_of_has_deriv_at(f, point, cos(point))])


@Theorem(ForAll(rseq.a, power_series_sum(rseq.a)[0] == rseq.a[0]))
def _power_series_at_zero(l):
    coeffs = l.fix()
    terms = power_series_at(coeffs, RealVal(0))
    partial = rseq.cumsum(terms)
    value = coeffs[0]
    l.have(partial[0] == 0, by=[rseq.cumsum.defn(terms)])
    l.have(partial[1] == value, by=[rseq.cumsum_succ(terms, 0), real.pownat_zero(0)])
    l.have(ForAll(n, n >= 1, terms[n] == 0))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[real.pownat_succ(0, k - 1)])
    l.have(ForAll(n, n >= 1, real.abs(terms[n + 1]) <= half * real.abs(terms[n])))
    with l:
        l.fix()
        l.intro()
        l.auto(by=[real.abs.defn(0)])
    h = l.have(
        Exists(total, rseq.has_sum(terms, total)),
        by=[exists_has_sum_of_geometric_decay(terms, half, 1)],
    )
    actual, _ = l.obtain(h)
    l.have(
        partial[1] == value, by=[rseq.cumsum_succ(terms, 0), rseq.cumsum.defn(terms)]
    )
    l.have(
        actual == value,
        by=[has_sum_error_of_geometric_decay(terms, half, 1, actual), real.abs.defn],
    )
    l.have(rseq.has_lim(partial, actual), by=[rseq.has_sum.defn(terms, actual)])
    l.have(rseq.is_conv(partial), by=[rseq.is_conv.defn(partial)])
    l.auto(
        by=[
            power_series_sum.defn(coeffs),
            rseq.lim_defn.forall([rseq.A])(partial),
            rseq.lim_unique(partial, actual, rseq.lim(partial)),
        ]
    )


@Theorem(sin(0) == 0)
def sin_zero(l):
    l.auto(by=[sin.defn(0), _power_series_at_zero(sin_coefficients)])


@Theorem(cos(0) == 1)
def cos_zero(l):
    l.auto(
        by=[
            cos.defn(0),
            _power_series_at_zero(cos_coefficients),
            deriv_coefficients.defn(sin_coefficients),
            real.pownat_zero(-1),
            fact.defn(1),
            fact.defn(0),
        ]
    )


@Theorem(real.has_lim_at(Lambda(t, sin(t) / t), 0, 1))
def has_lim_at_sin_div_zero(l):
    f = Lambda(t, sin(t))
    l.auto(
        by=[has_deriv_at_sin(0), sin_zero, cos_zero, has_deriv_at.defn(f, cos(0), 0)]
    )
