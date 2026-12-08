"""Homework 6: applications of the derivative (Stewart §§3.1-3.2, 4.1, 4.3, 4.7)."""

from kdrag import Theorem
from kdrag.smt import And, Consts, Exists, ForAll, Lambda, Or, RealVal, Reals
from kdrag.theories.real import RFun, icc
from kdrag.contrib.analysis.cont import cont_on, cont_within_at_of_cont_at
from kdrag.contrib.analysis.deriv import (
    cont_at_of_has_deriv_at,
    deriv_lemma,
    has_deriv_at,
    has_deriv_at_unique,
)
from kdrag.contrib.analysis.mvt import mean_value_theorem

x, p, a, b = Reals("x p a b")
f, df = Consts("f df", RFun)


# 3.2 #? Quotient rule: differentiate (x^2 + 1) / (x - 2).
# Before `has_deriv_at_div` there was no quotient rule at all.
@Theorem(
    ForAll(
        p,
        p != 2,
        has_deriv_at(
            Lambda(x, (x**2 + 1) / (x - 2)), (p**2 - 4 * p - 1) / (p - 2) ** 2, p
        ),
    )
)
def deriv_quotient(l):
    l.auto(by=[deriv_lemma((x**2 + 1) / (x - 2), x)])


# 3.1 #? Tangent line to y = x / (x + 1) at (1, 1/2): slope 1/4, so
# y = 1/2 + (x - 1)/4.
@Theorem(has_deriv_at(Lambda(x, x / (x + 1)), RealVal(1) / 4, 1))
def tangent_slope(l):
    l.auto(by=[deriv_lemma(x / (x + 1), x)(1)])


# 4.1 #? The critical numbers of x^3 - 3x are exactly 1 and -1.
# "Critical number" here means f'(p) = 0; f is differentiable everywhere.
@Theorem(
    ForAll(p, has_deriv_at(Lambda(x, x**3 - 3 * x), 0, p) == Or(p == 1, p == -1))
)
def critical_numbers(l):
    p = l.fix()
    F = Lambda(x, x**3 - 3 * x)
    l.have(has_deriv_at(F, 3 * p * p - 3, p), by=[deriv_lemma(x**3 - 3 * x, x)])
    l.auto(by=[has_deriv_at_unique(F, p, 0, 3 * p * p - 3)])


# 4.3 The Increasing Test, for an arbitrary f: f' > 0 makes f increasing.
# (For a polynomial such as x^3 + x, z3 shows it is increasing directly.)
@Theorem(
    ForAll(
        [f, df, a, b],
        ForAll(x, has_deriv_at(f, df[x], x)),
        ForAll(x, df[x] > 0),
        a < b,
        f[a] < f[b],
    )
)
def increasing_of_deriv_pos(l):
    f, df, a, b = l.fixes()
    l.intros()
    l.have(
        cont_on(f, icc(a, b)),
        by=[cont_on.defn, cont_at_of_has_deriv_at, cont_within_at_of_cont_at],
    )
    # The MVT gives c with f(b) - f(a) = f'(c) (b - a) > 0.
    slope = (f[b] - f[a]) / (b - a)
    c, _ = l.obtain(
        Exists(x, And(a < x, x < b, has_deriv_at(f, slope, x))),
        by=[mean_value_theorem(f, df, a, b)],
    )
    l.auto(by=[has_deriv_at_unique(f, c, df[c], slope)])


# 4.7 #? Two positive numbers with product 100 and minimal sum: 10 and 10.
# The calculus argument is f(x) = x + 100/x, f'(x) = 1 - 100/x^2. z3 decides
# the inequality outright.
@Theorem(ForAll(x, x > 0, x + 100 / x >= 20))
def min_sum_product_100(l):
    l.auto()
