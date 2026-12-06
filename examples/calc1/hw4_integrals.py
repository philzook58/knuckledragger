"""Homework 4: the fundamental theorem of calculus (Stewart §§5.3-5.4).

`integral(f, a, b)` is the gauge integral of `kdrag.contrib.analysis.integral`.
"""

from kdrag import Theorem
from kdrag.smt import ForAll, Lambda, Real, RealVal
from kdrag.contrib.analysis.deriv import deriv_lemma, has_deriv_at
from kdrag.contrib.analysis.ftc import integral_eq_sub_of_has_deriv_at
from kdrag.contrib.analysis.integral import integral

x = Real("x")


# 5.3 #? Evaluate the integral of x^2 from 0 to 1. Antiderivative x^3 / 3.
# One `auto` with the FTC and deriv_lemma returned unknown: the FTC's premise
# is itself a ∀, which z3 won't prove inside an implication. State it first.
# The first statement said `== 1 / 3`, which is the Python float 0.333...;
# z3 reads it as 3333333333333333/10000000000000000 and the goal is false.
@Theorem(integral(Lambda(x, x**2), 0, 1) == RealVal(1) / 3)
def integral_sq(l):
    F, f = Lambda(x, x**3 / 3), Lambda(x, x**2)
    l.have(ForAll(x, has_deriv_at(F, f[x], x)), by=[deriv_lemma(x**3 / 3, x)])
    l.auto(by=[integral_eq_sub_of_has_deriv_at(F, f, 0, 1)])


# 5.3 #? Evaluate the integral of 3x^2 - 2x + 1 from 1 to 2.
@Theorem(integral(Lambda(x, 3 * x**2 - 2 * x + 1), 1, 2) == 5)
def integral_poly(l):
    F, f = Lambda(x, x**3 - x**2 + x), Lambda(x, 3 * x**2 - 2 * x + 1)
    l.have(ForAll(x, has_deriv_at(F, f[x], x)), by=[deriv_lemma(x**3 - x**2 + x, x)])
    l.auto(by=[integral_eq_sub_of_has_deriv_at(F, f, 1, 2)])
