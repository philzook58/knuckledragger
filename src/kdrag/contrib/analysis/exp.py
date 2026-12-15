"""The exponential function defined by its globally convergent power series."""

from kdrag import Theorem, define, prove
from kdrag.int import fact, fact_ge_1, induct_nat
import kdrag.real as real
from kdrag.real import rseq
from kdrag.smt import Exists, ForAll, Int, Lambda, Reals, ToReal

from .cont import cont_on
from ._factorial_series import factorial_series_summable, power_series_at_zero
from .deriv import (
    cont_on_of_has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_const,
    has_deriv_at,
    has_deriv_at_comp,
    has_deriv_at_id,
    has_deriv_at_const_mul,
    has_deriv_at_mul,
    has_deriv_at_unique,
)
from .mvt import constant_by_mvt, mean_value_theorem
from .power_series_derivative import (
    deriv_coefficients,
    deriv_coefficients_at,
    has_deriv_at_power_series_sum,
)
from .powerseries import power_series_at, power_series_sum
from .rseq import has_lim_congr_nonneg, lim_eq_of_has_lim

x, y, t = Reals("x y t")
n = Int("n")
exp_coefficients = Lambda(n, 1 / ToReal(fact(n)))
exp = define("analysis.exp", x, power_series_sum(exp_coefficients)[x])
_exp = Lambda(t, exp(t))


@Theorem(ForAll(x, rseq.is_summable(power_series_at(exp_coefficients, x))))
def exp_series_summable(l):
    x = l.fix()
    bound = l.have(
        ForAll(n, n >= 0, real.abs(exp_coefficients[n]) <= 1 / ToReal(fact(n)))
    )
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[fact_ge_1(k), real.abs.defn(exp_coefficients[k])])
    l.specialize(factorial_series_summable, exp_coefficients, x, bound)
    l.auto(by=[])


@Theorem(
    ForAll(n, n >= 0, deriv_coefficients(exp_coefficients)[n] == exp_coefficients[n])
)
def _exp_deriv_coefficients(l):
    k = l.fix()
    l.intro()
    l.rw(deriv_coefficients_at(exp_coefficients, k))
    l.auto(by=[fact.defn(k + 1), fact_ge_1(k)])


@Theorem(
    ForAll(
        [x, n],
        n >= 0,
        rseq.cumsum(power_series_at(exp_coefficients, x))[n]
        == rseq.cumsum(power_series_at(deriv_coefficients(exp_coefficients), x))[n],
    )
)
def _exp_partial_sums(l):
    x, k = l.fixes()
    l.intro()
    source = power_series_at(exp_coefficients, x)
    target = power_series_at(deriv_coefficients(exp_coefficients), x)
    l.induct(k, using=induct_nat)
    l.auto(by=[rseq.cumsum.defn(source), rseq.cumsum.defn(target)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[
            rseq.cumsum_succ(source, k),
            rseq.cumsum_succ(target, k),
            _exp_deriv_coefficients(k),
        ]
    )


@Theorem(ForAll(x, has_deriv_at(_exp, exp(x), x)))
def has_deriv_at_exp(l):
    x = l.fix()
    source = power_series_at(exp_coefficients, x)
    target_coeffs = deriv_coefficients(exp_coefficients)
    target = power_series_at(target_coeffs, x)
    source_sums, target_sums = rseq.cumsum(source), rseq.cumsum(target)
    agreement = l.have(ForAll(n, n >= 0, source_sums[n] == target_sums[n]))
    with l:
        k = l.fix()
        l.intro()
        l.auto(by=[_exp_partial_sums(x, k)])
    existence = l.have(
        Exists(t, rseq.has_sum(source, t)),
        by=[exp_series_summable(x), rseq.is_summable.defn(source)],
    )
    value, _ = l.obtain(existence)
    source_limit = l.have(
        rseq.has_lim(source_sums, value), by=[rseq.has_sum.defn(source, value)]
    )
    target_limit = l.specialize(
        has_lim_congr_nonneg, source_sums, target_sums, value, source_limit, agreement
    )
    l.clear(agreement)
    l.specialize(lim_eq_of_has_lim, source_sums, value, source_limit)
    l.specialize(lim_eq_of_has_lim, target_sums, value, target_limit)
    larger = real.abs(x) + 1
    l.have(_exp == power_series_sum(exp_coefficients), by=[exp.defn])
    l.auto(
        by=[
            has_deriv_at_power_series_sum(exp_coefficients, x, larger),
            power_series_sum.defn(exp_coefficients),
            power_series_sum.defn(target_coeffs),
            exp_series_summable(larger),
            real.abs.defn(larger),
            real.abs_pos(x),
        ]
    )


exp_zero = prove(
    exp(0) == 1, by=[exp.defn(0), power_series_at_zero(exp_coefficients), fact.defn(0)]
)


@Theorem(ForAll([x, y], exp(x + y) * exp(-y) == exp(x)))
def _exp_shift_product(l):
    x, y = l.fixes()
    shift, negate = Lambda(t, x + t), Lambda(t, -t)
    left, right = Lambda(t, exp(shift[t])), Lambda(t, exp(negate[t]))
    product = Lambda(t, left[t] * right[t])
    derivatives = l.have(ForAll(t, has_deriv_at(product, 0, t)))
    with l:
        p = l.fix()
        l.have(
            has_deriv_at(shift, 1, p),
            by=[
                has_deriv_at_id(p),
                has_deriv_at_const(x, p),
                has_deriv_at_add(Lambda(t, x), Lambda(t, t), p, 0, 1),
            ],
        )
        l.have(
            has_deriv_at(negate, -1, p),
            by=[has_deriv_at_id(p), has_deriv_at_const_mul(-1, Lambda(t, t), p, 1)],
        )
        for inner, func, slope in ((shift, left, 1), (negate, right, -1)):
            l.have(
                has_deriv_at(func, slope * exp(inner[p]), p),
                by=[
                    has_deriv_at_exp(inner[p]),
                    has_deriv_at_comp(inner, _exp, p, slope, exp(inner[p])),
                ],
            )
        l.auto(by=[has_deriv_at_mul(left, right, p, left[p], -right[p])])
    l.specialize(constant_by_mvt, product, 0, y, derivatives)
    l.auto(by=[exp_zero])


@Theorem(ForAll(x, exp(x) * exp(-x) == 1))
def exp_div(l):
    x = l.fix()
    # Give the instance: the quantified shift lemma sends E-matching into a loop on some seeds (#235).
    l.auto(by=[_exp_shift_product(0, x), exp_zero])


exp_nzero = prove(ForAll(x, exp(x) != 0), by=[exp_div])
exp_inv = prove(ForAll(x, exp(-x) == 1 / exp(x)), by=[exp_div, exp_nzero])


@Theorem(ForAll([x, y], exp(x + y) == exp(x) * exp(y)))
def exp_add(l):
    x, y = l.fixes()
    l.auto(by=[_exp_shift_product(x, y), exp_div(y)])


@Theorem(ForAll(x, exp(x) > 0))
def exp_pos(l):
    x = l.fix()
    l.auto(by=[exp_add(x / 2, x / 2), exp_nzero(x / 2)])


exp_range = exp_pos


@Theorem(
    ForAll([x, y], x < y, Exists(t, x < t, t < y, exp(y) - exp(x) == (y - x) * exp(t)))
)
def _exp_secant(l):
    x, y = l.fixes()
    l.intro()
    l.have(
        cont_on(_exp, real.icc(x, y)),
        by=[cont_on_of_has_deriv_at(_exp, _exp, x, y), has_deriv_at_exp],
    )
    secant = (exp(y) - exp(x)) / (y - x)
    witness = l.have(
        Exists(t, x < t, t < y, has_deriv_at(_exp, secant, t)),
        by=[mean_value_theorem(_exp, _exp, x, y), has_deriv_at_exp],
    )
    p, _ = l.obtain(witness)
    l.have(
        secant == exp(p),
        by=[has_deriv_at_exp(p), has_deriv_at_unique(_exp, p, exp(p), secant)],
    )
    l.exists(p)
    l.auto(by=[])


@Theorem(ForAll([x, y], x < y, exp(x) < exp(y)))
def exp_strict_mono(l):
    x, y = l.fixes()
    l.intro()
    p, _ = l.obtain(
        l.have(
            Exists(t, x < t, t < y, exp(y) - exp(x) == (y - x) * exp(t)),
            by=[_exp_secant(x, y)],
        )
    )
    l.auto(by=[exp_pos(p)])


exp_mono = prove(ForAll([x, y], x <= y, exp(x) <= exp(y)), by=[exp_strict_mono])


@Theorem(ForAll(x, exp(x) >= 1 + x))
def exp_lower(l):
    x = l.fix()
    l.cases(x == 0, x > 0, x < 0)
    l.auto(by=[exp_zero])
    for a, b in ((0, x), (x, 0)):
        p, _ = l.obtain(
            l.have(
                Exists(t, a < t, t < b, exp(b) - exp(a) == (b - a) * exp(t)),
                by=[_exp_secant(a, b)],
            )
        )
        l.auto(by=[exp_zero, exp_mono(0, p), exp_mono(p, 0)])


exp_pos_ge_one = prove(ForAll(x, x >= 0, exp(x) >= 1), by=[exp_lower])
exp_neg_le_1 = prove(ForAll(x, x <= 0, exp(x) <= 1), by=[exp_mono, exp_zero])
