"""Homework 3: the mean value theorem and L'Hopital's rule (Stewart §§4.2, 4.4)."""

from kdrag import Theorem
from kdrag.smt import And, Consts, Exists, ForAll, Lambda, RealVal, Reals
from kdrag.theories.real import RFun, icc
from kdrag.contrib.analysis.cont import cont_on, cont_within_at_of_cont_at
from kdrag.contrib.analysis.deriv import (
    cont_at_of_has_deriv_at,
    deriv_lemma,
    has_deriv_at,
    has_deriv_at_unique,
)
from kdrag.contrib.analysis.lhopital import lhopital_zero_of_has_deriv_at
from kdrag.contrib.analysis.mvt import mean_value_theorem, rolle
from kdrag.theories.real import has_lim_at

x, a, b, c = Reals("x a b c")
f, df = Consts("f df", RFun)


# 4.2 #? Show x^3 + x - 1 = 0 has exactly one real root.
# The intended proof is IVT + Rolle, but z3 decides polynomial arithmetic.
@Theorem(ForAll([a, b], a**3 + a - 1 == 0, b**3 + b - 1 == 0, a == b))
def cubic_root_unique(l):
    l.auto()


# The same argument for an arbitrary function, where z3 can't shortcut:
# if f' is never 0, f takes each value at most once.
# The student needed `cont_on` from differentiability; there is no lemma for it,
# so it goes through cont_at_of_has_deriv_at and cont_within_at_of_cont_at.
@Theorem(
    ForAll(
        [f, df, a, b],
        ForAll(x, has_deriv_at(f, df[x], x)),
        ForAll(x, df[x] != 0),
        f[a] == f[b],
        a <= b,
        a == b,
    )
)
def eq_of_deriv_ne_zero(l):
    f, df, a, b = l.fixes()
    deriv, nonzero, same, _ = l.intros()
    l.cases(a == b)
    l.auto()
    # Otherwise a < b, and Rolle gives a point with derivative 0.
    l.have(
        cont_on(f, icc(a, b)),
        by=[cont_on.defn, cont_at_of_has_deriv_at, cont_within_at_of_cont_at],
    )
    # `l.obtain(rolle(...))` was rejected: obtain wants an ∃ formula, not a Proof.
    critical = Exists(x, And(a < x, x < b, has_deriv_at(f, 0, x)))
    c, _ = l.obtain(critical, by=[rolle(f, df, a, b)])
    l.auto(by=[has_deriv_at_unique(f, c, df[c], 0)])


# 4.2 #? If f'(x) = 0 for all x, then f is constant.
@Theorem(ForAll([f, a, b], ForAll(x, has_deriv_at(f, 0, x)), a < b, f[a] == f[b]))
def eq_of_deriv_zero(l):
    f, a, b = l.fixes()
    deriv, _ = l.intros()
    zero = Lambda(x, RealVal(0))
    l.have(
        cont_on(f, icc(a, b)),
        by=[cont_on.defn, cont_at_of_has_deriv_at, cont_within_at_of_cont_at],
    )
    slope = (f[b] - f[a]) / (b - a)
    secant = Exists(x, And(a < x, x < b, has_deriv_at(f, slope, x)))
    c, _ = l.obtain(secant, by=[mean_value_theorem(f, zero, a, b)])
    # The secant slope is a derivative at c, so it is 0.
    l.auto(by=[has_deriv_at_unique(f, c, 0, slope)])


# 4.4 #? lim_{x->1} (x^3 - 1) / (x^2 - 1) = 3/2.
@Theorem(has_lim_at(Lambda(x, (x**3 - 1) / (x**2 - 1)), 1, 3 / 2))
def lim_lhopital(l):
    top, bot = Lambda(x, x**3 - 1), Lambda(x, x**2 - 1)
    l.auto(
        by=[
            lhopital_zero_of_has_deriv_at(top, bot, 1, 3, 2),
            deriv_lemma(x**3 - 1, x)(1),
            deriv_lemma(x**2 - 1, x)(1),
        ]
    )
