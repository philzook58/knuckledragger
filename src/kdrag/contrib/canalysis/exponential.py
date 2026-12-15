"""Certified exponential and logarithm via a power series and its inverse."""

from kdrag import Theorem, define_const, kernel, prove, smt
from kdrag.contrib.analysis.deriv import cont_on_of_has_deriv_at
from kdrag.contrib.analysis.exp import (
    exp,
    exp_add,
    exp_coefficients,
    exp_lower,
    exp_series_summable,
    exp_strict_mono,
    exp_zero,
    has_deriv_at_exp,
)
from kdrag.contrib.analysis.ivt import intermediate_value_of_nested_intervals
from kdrag.contrib.analysis.powerseries import power_series_at, power_series_sum
from kdrag.contrib.analysis.rseq import lim_eq_of_has_lim
from kdrag.contrib.analysis.series import has_sum_error_of_geometric_decay
from kdrag.int import fact, fact_ge_1
import kdrag.real as R
from kdrag.real import rseq

from .bounds import _rational, refine
from .inverse import inverse_bounds
from .modulus import lower_slope_on

x, y = smt.Reals("x y")
n = smt.Int("n")
terms = power_series_at(exp_coefficients, x)
half = smt.RealVal("1/2")


@Theorem(smt.ForAll([x, n], n >= 0, terms[n + 1] == terms[n] * x / smt.ToReal(n + 1)))
def exp_term_succ(l):
    point, k = l.fixes()
    l.intro()
    l.auto(
        by=[R.pownat_succ(point, k), fact.defn(k + 1), fact_ge_1(k), fact_ge_1(k + 1)]
    )


@Theorem(smt.ForAll(x, rseq.has_sum(terms, exp(x))))
def exp_has_sum(l):
    point = l.fix()
    series = power_series_at(exp_coefficients, point)
    value = smt.FreshReal()
    total, _ = l.obtain(
        l.have(
            smt.Exists(value, rseq.has_sum(series, value)),
            by=[exp_series_summable(point), rseq.is_summable.defn(series)],
        )
    )
    l.auto(
        by=[
            exp.defn(point),
            power_series_sum.defn(exp_coefficients),
            rseq.has_sum.defn(series, total),
            lim_eq_of_has_lim(rseq.cumsum(series), total),
        ]
    )


@Theorem(
    smt.ForAll(
        [x, n],
        x >= 0,
        x <= 1,
        n >= 1,
        R.abs(exp(x) - rseq.cumsum(terms)[n]) <= 2 * R.abs(terms[n]),
    )
)
def exp_tail(l):
    """For n retained terms, twice the first omitted term bounds the tail."""
    point, k = l.fixes()
    l.intros()
    series = power_series_at(exp_coefficients, point)
    l.have(smt.ForAll(n, n >= k, R.abs(series[n + 1]) <= half * R.abs(series[n])))
    with l:
        j = l.fix()
        l.intro()
        l.auto(
            by=[
                exp_term_succ(point, j),
                R.abs.defn(series[j]),
                R.abs.defn(series[j + 1]),
            ]
        )
    l.auto(
        by=[
            exp_has_sum(point),
            has_sum_error_of_geometric_decay(series, half, k, exp(point)),
        ]
    )


def exp_bounds(q):
    """Yield rational enclosures of exp(q) for exact rational 0 <= q <= 1."""
    q = _rational(q)
    if not 0 <= q.as_fraction() <= 1:
        raise ValueError("exponential argument outside [0,1]")
    series = power_series_at(exp_coefficients, q)
    sums = rseq.cumsum(series)
    term, total = smt.RealVal(1), smt.RealVal(0)
    term_eq = prove(series[0] == term, by=[R.pownat_zero(q), fact.defn(0)])
    sum_eq = prove(sums[0] == total, by=[rseq.cumsum.defn(series)])
    i = 0
    while True:
        total = smt.simplify(total + term)
        sum_eq = prove(
            sums[i + 1] == total, by=[sum_eq, term_eq, rseq.cumsum_succ(series, i)]
        )
        term = smt.simplify(term * q / (i + 1))
        term_eq = prove(series[i + 1] == term, by=[term_eq, exp_term_succ(q, i)])
        i += 1
        lo, hi = smt.simplify(total - 2 * term), smt.simplify(total + 2 * term)
        yield prove(
            R.icc(lo, hi)[exp(q)],
            by=[
                exp_tail(q, i),
                sum_eq,
                term_eq,
                R.abs.defn(series[i]),
                R.abs.defn(exp(q) - sums[i]),
                R.icc.defn(lo, hi),
            ],
        )


_exp = smt.Lambda(x, exp(x))
_unit = R.icc(0, 1)


@Theorem(lower_slope_on(_exp, _unit, 1))
def exp_unit_lower_slope(l):
    l.unfold(lower_slope_on)
    l.split()
    l.auto()
    u, v = l.fixes()
    l.intros()
    l.have(exp(u) >= 1, by=[R.icc.defn(0, 1), exp_lower(u)])
    l.have(exp(v - u) >= 1 + v - u, by=[exp_lower(v - u)])
    l.auto(by=[exp_add(u, v - u)])


_exp_one_bound = refine(exp_bounds(1), "1/4")
_exp_one_lo, _exp_one_hi = _exp_one_bound.thm.arg(0).children()
_exp_one_gt_two = prove(
    exp(1) > 2, by=[_exp_one_bound, R.icc.defn(_exp_one_lo, _exp_one_hi)]
)
_log2_exists = prove(
    smt.Exists(x, _unit[x], exp(x) == 2),
    by=[
        intermediate_value_of_nested_intervals(_exp, 0, 1, 2),
        cont_on_of_has_deriv_at(_exp, _exp, 0, 1),
        has_deriv_at_exp,
        R.icc.defn(0, 1),
        exp_zero,
        _exp_one_gt_two,
    ],
)
_log2_exists_thm = _log2_exists.thm
assert isinstance(_log2_exists_thm, smt.QuantifierRef)
(_log2_witness,), _log2_choice = kernel.obtain(_log2_exists_thm)
log2 = define_const("canalysis.log2", _log2_witness)
log2_spec = prove(
    smt.And(_unit[log2], exp(log2) == 2), by=[_log2_exists, _log2_choice, log2.defn]
)


log2_unique = prove(
    smt.ForAll(x, exp(x) == 2, x == log2), by=[log2_spec, exp_strict_mono]
)


def log2_bounds():
    """Yield rational enclosures of the unique x in [0,1] with exp(x) == 2."""
    two = smt.RealVal(2)
    exact = prove(R.icc(two, two)[two], by=[R.icc.defn(two, two)])
    for universal in inverse_bounds(
        _exp,
        0,
        1,
        two,
        1,
        by=[exp_unit_lower_slope, exp_zero, _exp_one_gt_two],
        evaluate=lambda q, width: refine(exp_bounds(q), width),
        approximate=lambda _: exact,
    ):
        instance = kernel.instan([log2], universal)
        # The two premises are membership in [0,1] and exp(log2) == 2.
        enclosure = instance.thm.arg(1).arg(1)
        yield prove(enclosure, by=[instance, log2_spec])
