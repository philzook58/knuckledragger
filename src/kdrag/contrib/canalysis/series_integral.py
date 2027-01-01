"""Integrate a finite power series and certify the error with a uniform tail."""

from fractions import Fraction
from math import factorial

from kdrag import Theorem, define, prove, smt
from kdrag.contrib.analysis.cont import (
    cont_on,
    cont_within_at,
    cont_within_at_of_cont_at,
    exists_limit_radius,
    has_lim_at_div,
    has_lim_at_id,
)
from kdrag.contrib.analysis.darboux_algebra import (
    has_darboux_integral_add,
    has_darboux_integral_const,
)
from kdrag.contrib.analysis.darboux_ftc import darboux_integral_eq_sub_of_has_deriv_at
from kdrag.contrib.analysis.darboux_integral import (
    exists_darboux_integral_of_cont_on,
    has_darboux_integral,
)
from kdrag.contrib.analysis.darboux_limit import (
    abs_sub_darboux_integral_le_of_uniform_error,
)
from kdrag.contrib.analysis.deriv import (
    cont_on_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_const_mul,
)
from kdrag.contrib.analysis.exp import has_deriv_at_exp
from kdrag.contrib.analysis.power_series_derivative import has_deriv_at_pownat_succ
from kdrag.contrib.analysis.powerseries import (
    abs_pownat_le,
    is_cont_monomial,
    pownat_one,
)
from kdrag.contrib.analysis.sine import (
    cont_at_sin,
    has_lim_at_sin_series_div_zero,
    sin_series,
    sin_terms,
)
from kdrag.int import fact, fact_ge_1, induct_nat
import kdrag.real as R
from kdrag.real.cont import cont_at_update_of_has_lim_at, has_lim_at_of_cont_at
from kdrag.real import rseq

from .bounds import _rational, sin_tail
from .exponential import exp, exp_tail, terms as exp_terms

x, y, a, b, I, J, error, c = smt.Reals("x y a b I J error c")
n = smt.Int("n")
f, g = smt.Consts("f g", R.RFun)
zero, one, minus_one = map(smt.RealVal, (0, 1, -1))
unit = R.icc(0, 1)


@Theorem(
    smt.ForAll(
        [f, g, a, b, J, error],
        a <= b,
        cont_on(f, R.icc(a, b)),
        has_darboux_integral(g, a, b, J),
        smt.ForAll(x, R.icc(a, b)[x], R.abs(f[x] - g[x]) <= error),
        smt.Exists(
            I,
            has_darboux_integral(f, a, b, I),
            R.icc(J - error * (b - a), J + error * (b - a))[I],
        ),
    )
)
def integral_of_uniform_approximation(l):
    F, G, left, right, value, tol = l.fixes()
    l.intros()
    actual, _ = l.obtain(
        l.have(
            smt.Exists(I, has_darboux_integral(F, left, right, I)),
            by=[exists_darboux_integral_of_cont_on(F, left, right)],
        )
    )
    l.exists(actual)
    radius = tol * (right - left)
    l.auto(
        by=[
            abs_sub_darboux_integral_le_of_uniform_error(
                F, G, left, right, actual, value, tol
            ),
            R.abs.defn(actual - value),
            R.icc.defn(value - radius, value + radius),
        ]
    )


_monomial = smt.Lambda(y, c * R.pownat(y, n))


@Theorem(
    smt.ForAll(
        [c, n], n >= 0, has_darboux_integral(_monomial, 0, 1, c / smt.ToReal(n + 1))
    )
)
def _monomial_integral(l):
    coefficient, degree = l.fixes()
    l.intro()
    fun = smt.Lambda(y, coefficient * R.pownat(y, degree))
    primitive = smt.Lambda(
        y, (coefficient / smt.ToReal(degree + 1)) * R.pownat(y, degree + 1)
    )
    l.have(smt.ForAll(x, has_deriv_at(primitive, fun[x], x)))
    with l:
        p = l.fix()
        power = smt.Lambda(y, R.pownat(y, degree + 1))
        derivative = smt.ToReal(degree + 1) * R.pownat(p, degree)
        l.auto(
            by=[
                has_deriv_at_pownat_succ(degree, p),
                has_deriv_at_const_mul(
                    coefficient / smt.ToReal(degree + 1), power, p, derivative
                ),
            ]
        )
    l.have(cont_on(primitive, unit), by=[cont_on_of_has_deriv_at(primitive, fun, 0, 1)])
    l.have(cont_on(fun, unit))
    with l:
        l.unfold(cont_on)
        p = l.fix()
        l.intro()
        l.auto(
            by=[
                is_cont_monomial(coefficient, degree),
                R.is_cont.defn(fun),
                cont_within_at_of_cont_at(fun, unit, p),
            ]
        )
    value, _ = l.obtain(
        l.have(
            smt.Exists(I, has_darboux_integral(fun, 0, 1, I)),
            by=[exists_darboux_integral_of_cont_on(fun, 0, 1)],
        )
    )
    l.have(
        value == primitive[1] - primitive[0],
        by=[darboux_integral_eq_sub_of_has_deriv_at(primitive, fun, 0, 1, value)],
    )
    l.auto(by=[pownat_one(degree + 1), R.pownat_succ(0, degree)])


@Theorem(smt.ForAll([x, n], x >= 0, x <= 1, n >= 0, R.abs(R.pownat(x, n)) <= 1))
def _unit_power_bound(l):
    p, j = l.fixes()
    l.intros()
    l.auto(by=[abs_pownat_le(p, 1, j), pownat_one(j), R.abs.defn(p), R.abs.defn(1)])


def _exp_terms_at(p):
    return smt.substitute(exp_terms, (x, p))


@Theorem(
    smt.ForAll(
        [x, n],
        x >= 0,
        x <= 1,
        n >= 1,
        R.abs(exp(x) - rseq.cumsum(exp_terms)[n]) <= 2 * (1 / smt.ToReal(fact(n))),
    )
)
def _exp_uniform_tail(l):
    p, j = l.fixes()
    l.intros()
    l.have(
        R.abs(_exp_terms_at(p)[j]) <= 1 / smt.ToReal(fact(j)),
        by=[
            _unit_power_bound(p, j),
            fact_ge_1(j),
            R.abs_mul(1 / smt.ToReal(fact(j)), R.pownat(p, j)),
            R.abs.defn(1 / smt.ToReal(fact(j))),
        ],
    )
    l.have(
        R.abs(exp(p) - rseq.cumsum(_exp_terms_at(p))[j])
        <= 2 * R.abs(_exp_terms_at(p)[j]),
        by=[exp_tail(p, j)],
    )
    l.auto()


sinc = define("canalysis.sinc", x, smt.If(x == 0, one, sin_series(x) / x))
sinc_terms = define(
    "canalysis.sinc_terms",
    x,
    smt.Lambda(
        n, R.pownat(minus_one, n) * R.pownat(x, 2 * n) / smt.ToReal(fact(2 * n + 1))
    ),
)


@Theorem(cont_on(smt.Lambda(x, sinc(x)), unit))
def _sinc_continuous(l):
    l.unfold(cont_on)
    p = l.fix()
    l.intro()
    sine = smt.Lambda(x, sin_series(x))
    identity = smt.Lambda(x, x)
    quotient = smt.Lambda(x, sin_series(x) / x)
    extended = smt.Lambda(x, sinc(x))
    l.cases(p == 0, p != 0)
    with l.case(p == 0):
        l.have(extended == smt.Store(quotient, zero, one), by=[sinc.defn])
        l.auto(
            by=[
                has_lim_at_sin_series_div_zero,
                cont_at_update_of_has_lim_at(quotient, 0, 1),
                cont_within_at_of_cont_at(extended, unit, p),
            ]
        )
    with l.case(p != 0):
        l.have(
            R.has_lim_at(sine, p, sin_series(p)),
            by=[cont_at_sin(p), has_lim_at_of_cont_at(sine, p)],
        )
        limit = l.have(
            R.has_lim_at(quotient, p, sin_series(p) / p),
            by=[has_lim_at_id(p), has_lim_at_div(sine, identity, p, sin_series(p), p)],
        )
        l.unfold(cont_within_at)
        eps = l.fix()
        l.intro()
        value = sin_series(p) / p
        positive = l.have(zero < eps, by=[])
        h = l.specialize(exists_limit_radius, quotient, p, value, eps, limit, positive)
        radius, _ = l.obtain(h)
        l.exists(R.min(radius, R.abs(p)))
        l.split()
        l.auto(by=[R.min.defn(radius, R.abs(p)), R.abs.defn(p)])
        z = l.fix()
        l.intros()
        l.auto(
            by=[
                R.min.defn(radius, R.abs(p)),
                R.abs.defn(p),
                R.abs.defn(z - p),
                R.abs.defn(p - z),
                R.abs.defn(extended[p] - extended[z]),
                R.abs.defn(quotient[z] - value),
                sinc.defn(p),
                sinc.defn(z),
            ]
        )


@Theorem(smt.ForAll([x, n], n >= 0, x * sinc_terms(x)[n] == sin_terms(x)[n]))
def _sinc_term_scaled(l):
    p, j = l.fixes()
    l.intro()
    l.have(
        R.pownat(p, 2 * j + 1) == p * R.pownat(p, 2 * j), by=[R.pownat_succ(p, 2 * j)]
    )
    l.auto(by=[sinc_terms.defn(p), sin_terms.defn(p), fact_ge_1(2 * j + 1)])


@Theorem(
    smt.ForAll(
        [x, n],
        n >= 0,
        x * rseq.cumsum(sinc_terms(x))[n] == rseq.cumsum(sin_terms(x))[n],
    )
)
def _sinc_prefix_scaled(l):
    p, j = l.fixes()
    l.intro()
    normal, original = sinc_terms(p), sin_terms(p)
    l.induct(j, using=induct_nat)
    l.auto(by=[rseq.cumsum.defn(normal), rseq.cumsum.defn(original)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[
            rseq.cumsum_succ(normal, k),
            rseq.cumsum_succ(original, k),
            _sinc_term_scaled(p, k),
        ]
    )


@Theorem(smt.ForAll(n, n >= 0, rseq.cumsum(sinc_terms(0))[n + 1] == 1))
def _sinc_prefix_at_zero(l):
    j = l.fix()
    l.intro()
    terms = sinc_terms(0)
    l.induct(j, using=induct_nat)
    l.auto(
        by=[
            rseq.cumsum_succ(terms, 0),
            rseq.cumsum.defn(terms),
            sinc_terms.defn(0),
            R.pownat_zero(0),
            R.pownat_zero(-1),
            fact.defn(1),
            fact.defn(0),
        ]
    )
    k = l.fix()
    l.intros()
    l.have(R.pownat(0, 2 * (k + 1)) == 0, by=[R.pownat_succ(0, 2 * (k + 1) - 1)])
    l.have(terms[k + 1] == 0, by=[sinc_terms.defn(0), fact_ge_1(2 * (k + 1) + 1)])
    l.auto(by=[rseq.cumsum_succ(terms, k + 1)])


@Theorem(
    smt.ForAll(
        [x, n],
        x >= 0,
        x <= 1,
        n >= 1,
        R.abs(sinc(x) - rseq.cumsum(sinc_terms(x))[n])
        <= smt.RealVal("6/5") * (1 / smt.ToReal(fact(2 * n + 1))),
    )
)
def _sinc_uniform_tail(l):
    p, j = l.fixes()
    l.intros()
    denom = smt.ToReal(fact(2 * j + 1))
    partial = rseq.cumsum(sinc_terms(p))[j]
    l.have(denom >= 1, by=[fact_ge_1(2 * j + 1)])
    l.cases(p == 0, p > 0)
    with l.case(p == 0):
        l.auto(by=[_sinc_prefix_at_zero(j - 1), sinc.defn(p), R.abs.defn(0)])
    with l.case(p > 0):
        term = sinc_terms(p)[j]
        coeff = R.pownat(minus_one, j) / denom
        power = R.pownat(p, 2 * j)
        l.have(
            R.abs(coeff) <= 1 / denom,
            by=[
                abs_pownat_le(-1, 1, j),
                pownat_one(j),
                R.abs.defn(-1),
                R.abs.defn(1),
                R.abs_div(R.pownat(minus_one, j), denom),
                R.abs.defn(denom),
            ],
        )
        l.have(
            R.abs(term) <= 1 / denom,
            by=[
                sinc_terms.defn(p),
                R.abs_mul(coeff, power),
                _unit_power_bound(p, 2 * j),
                R.abs_pos(coeff),
                R.abs_pos(power),
            ],
        )
        original_error = sin_series(p) - rseq.cumsum(sin_terms(p))[j]
        l.have(
            p * (sinc(p) - partial) == original_error,
            by=[sinc.defn(p), _sinc_prefix_scaled(p, j)],
        )
        l.have(
            R.abs(original_error) <= 6 * R.abs(sin_terms(p)[j]) / 5,
            by=[sin_tail(p, j), R.abs.defn(p)],
        )
        l.have(
            R.abs(sin_terms(p)[j]) == p * R.abs(term),
            by=[_sinc_term_scaled(p, j), R.abs_mul(p, term), R.abs.defn(p)],
        )
        l.have(
            R.abs(original_error) == p * R.abs(sinc(p) - partial),
            by=[R.abs_mul(p, sinc(p) - partial), R.abs.defn(p)],
        )
        l.auto()


family = smt.Const("family", smt.ArraySort(R.R, R.RSeq))


@Theorem(
    smt.ForAll(family, smt.Lambda(x, rseq.cumsum(family[x])[0]) == smt.Lambda(x, zero))
)
def _prefix_zero(l):
    T = l.fix()
    l.ext()
    p = l.fix()
    l.auto(by=[rseq.cumsum.defn(T[p])])


@Theorem(
    smt.ForAll(
        [family, n],
        n >= 0,
        smt.ForAll(
            x, rseq.cumsum(family[x])[n + 1] == rseq.cumsum(family[x])[n] + family[x][n]
        ),
    )
)
def _prefix_succ(l):
    T, j = l.fixes()
    l.intro()
    p = l.fix()
    l.auto(by=[rseq.cumsum_succ(T[p], j)])


def _series_integral(
    function,
    continuous,
    terms_at,
    term_definition,
    uniform_tail,
    width,
    *,
    degree_step,
    factorial_offset,
    alternating,
    tail_factor,
):
    requested = _rational(width).as_fraction()
    if requested <= 0:
        raise ValueError("expected a positive enclosure width")
    count = 1
    while (
        2 * tail_factor / factorial(degree_step * count + factorial_offset) > requested
    ):
        count += 1

    # The host computes candidate coefficients. Check each factorial by recurrence.
    factorial_proofs = [prove(fact(0) == 1, by=[fact.defn(0)])]
    for j in range(1, degree_step * count + factorial_offset + 1):
        factorial_proofs.append(
            prove(fact(j) == factorial(j), by=[factorial_proofs[-1], fact.defn(j)])
        )

    series = terms_at(x)
    sums = rseq.cumsum(series)
    T = smt.Lambda(x, series)
    polynomial = smt.Lambda(x, sums[0])
    integral = prove(
        has_darboux_integral(polynomial, 0, 1, zero),
        by=[has_darboux_integral_const(0, 1, 0), _prefix_zero(T)],
    )
    total = Fraction(0)
    sign_eq = (
        prove(R.pownat(-1, 0) == 1, by=[R.pownat_zero(-1)]) if alternating else None
    )
    for i in range(count):
        degree = degree_step * i
        factorial_index = degree + factorial_offset
        coefficient = Fraction(
            (-1) ** i if alternating else 1, factorial(factorial_index)
        )
        coefficient_term = _rational(coefficient)
        value = _rational(coefficient / (degree + 1))
        monomial = smt.Lambda(x, coefficient_term * R.pownat(x, degree))
        facts = [factorial_proofs[factorial_index], *term_definition]
        if sign_eq is not None:
            facts.append(sign_eq)
        term_eq = prove(smt.ForAll(x, series[i] == monomial[x]), by=facts)
        next_poly = smt.Lambda(x, sums[i + 1])
        recurrence = prove(
            smt.ForAll(x, sums[i + 1] == sums[i] + series[i]), by=[_prefix_succ(T, i)]
        )
        sum_eq = prove(
            next_poly == smt.Lambda(x, polynomial[x] + monomial[x]),
            by=[term_eq, recurrence],
        )
        next_total = total + coefficient / (degree + 1)
        term_integral = prove(
            has_darboux_integral(monomial, 0, 1, value),
            by=[_monomial_integral(coefficient_term, degree)],
        )
        integral = prove(
            has_darboux_integral(next_poly, 0, 1, _rational(next_total)),
            by=[
                integral,
                term_integral,
                sum_eq,
                has_darboux_integral_add(
                    polynomial, monomial, 0, 1, _rational(total), value
                ),
            ],
        )
        polynomial, total = next_poly, next_total
        if sign_eq is not None:
            sign_eq = prove(
                R.pownat(-1, i + 1) == (-1) ** (i + 1),
                by=[sign_eq, R.pownat_succ(-1, i)],
            )

    radius = tail_factor / factorial(degree_step * count + factorial_offset)
    tolerance = _rational(radius)
    uniform = prove(
        smt.ForAll(x, unit[x], R.abs(function[x] - polynomial[x]) <= tolerance),
        by=[
            R.icc.defn(0, 1),
            prove(
                smt.ForAll(
                    x, x >= 0, x <= 1, R.abs(function[x] - polynomial[x]) <= tolerance
                ),
                by=[uniform_tail, factorial_proofs[-1]],
            ),
        ],
    )
    lo, hi = _rational(total - radius), _rational(total + radius)
    return prove(
        smt.Exists(I, has_darboux_integral(function, 0, 1, I), R.icc(lo, hi)[I]),
        by=[
            integral,
            uniform,
            integral_of_uniform_approximation(
                function, polynomial, 0, 1, _rational(total), tolerance
            ),
            continuous,
            R.icc.defn(lo, hi),
        ],
    )


def exp_integral(width):
    """Certify an enclosure of the integral of exp on [0, 1]."""
    function = smt.Lambda(x, exp(x))
    continuous = prove(
        cont_on(function, unit),
        by=[cont_on_of_has_deriv_at(function, function, 0, 1), has_deriv_at_exp],
    )
    return _series_integral(
        function,
        continuous,
        _exp_terms_at,
        [],
        _exp_uniform_tail,
        width,
        degree_step=1,
        factorial_offset=0,
        alternating=False,
        tail_factor=Fraction(2),
    )


def sinc_integral(width):
    """Certify an enclosure of the integral of sinc on [0, 1], with sinc(0) = 1."""
    return _series_integral(
        smt.Lambda(x, sinc(x)),
        _sinc_continuous,
        sinc_terms,
        [sinc_terms.defn],
        _sinc_uniform_tail,
        width,
        degree_step=2,
        factorial_offset=1,
        alternating=True,
        tail_factor=Fraction(6, 5),
    )
