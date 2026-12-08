"""Homework 2: derivatives (Stewart §§2.7-2.8, 3.1-3.4).

`has_deriv_at(f, d, p)` says f has derivative d at p.
"""

from kdrag import Theorem
from kdrag.smt import Consts, ForAll, Implies, And, Lambda, Real
from kdrag.theories.real import RFun, abs, has_lim_at
from kdrag.contrib.analysis.cont import has_lim_at_congr
from kdrag.contrib.analysis.deriv import has_deriv_at, deriv_lemma

x, p = Real("x"), Real("p")
f, g = Consts("f g", RFun)


# 2.7 #? Find f'(p) from the definition, f(x) = x^2 - 3x.
# `l.auto()` after unfolding: "z3 returned unknown" on the 0/0 quotient.
# The textbook move is to cancel x - p. `has_lim_at_congr` says a limit at p
# ignores the value at p, so the cancelled quotient x + p - 3 has the same limit.
# Proving that limit in one `have` (letting z3 find delta) passed in a scratch
# file and timed out here, where more modules are loaded; give delta = eps.
@Theorem(ForAll(p, has_deriv_at(Lambda(x, x**2 - 3 * x), 2 * p - 3, p)))
def deriv_def_quadratic(l):
    p = l.fix()
    l.unfold(has_deriv_at)
    cancelled = Lambda(x, x + p - 3)
    l.have(has_lim_at(cancelled, p, 2 * p - 3))
    with l:
        l.unfold(has_lim_at)
        eps = l.fix()
        l.intro()
        l.exists(eps)
        l.auto(by=[abs.defn])
    l.auto(by=[has_lim_at_congr])


# 3.1 #? Differentiate 3x^2 + 5x - 7.
# Passing every rule (has_deriv_at_add, _const_mul, _sq, ...) to `auto` timed
# out: the rules are about lambdas, so z3 would have to guess the pieces.
# Chaining them by hand took six `have`s, and the last step still failed
# because has_deriv_at_sq is about `t * t` and the problem says `x**2`.
# `deriv_lemma` does the chaining.
@Theorem(ForAll(p, has_deriv_at(Lambda(x, 3 * x**2 + 5 * x - 7), 6 * p + 5, p)))
def deriv_poly(l):
    l.auto(by=[deriv_lemma(3 * x**2 + 5 * x - 7, x)])


# 3.2 #? Product rule: (x^2 + 1)(x^3 - x).
@Theorem(
    ForAll(
        p,
        has_deriv_at(Lambda(x, (x**2 + 1) * (x**3 - x)), 5 * p**4 - 1, p),
    )
)
def deriv_product(l):
    l.auto(by=[deriv_lemma((x**2 + 1) * (x**3 - x), x)])


# 3.4 #? If F(x) = f(g(x)), g(5) = -2, g'(5) = 6 and f'(-2) = 4, find F'(5).
# `deriv_lemma` leaves the derivatives of the unknown f and g as premises.
@Theorem(
    Implies(
        And(g[5] == -2, has_deriv_at(g, 6, 5), has_deriv_at(f, 4, -2)),
        has_deriv_at(Lambda(x, f[g[x]]), 24, 5),
    )
)
def chain_rule_values(l):
    l.intro()
    l.auto(by=[deriv_lemma(f[g[x]], x)(5, 4, 6)])
