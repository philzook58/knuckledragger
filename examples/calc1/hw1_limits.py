"""Homework 1: limits and continuity (Stewart §§2.2-2.5).

Each problem keeps a note of what was tried first. `kd.PTheorem` was used while
working; it prints the goal, the solver's complaint and library suggestions.
"""

import kdrag as kd
from kdrag import Theorem
from kdrag.smt import And, Exists, ForAll, Lambda, Real
import kdrag.theories.real as real
from kdrag.theories.real import abs, cont_at, has_lim_at, min
from kdrag.contrib.analysis.cont import cont_lemma, cont_within_at_of_cont_at, cont_on
from kdrag.contrib.analysis.connected import intermediate_value
from kdrag.contrib.analysis.cos import cont_at_cos
from kdrag.contrib.analysis.sin import cont_at_sin

x, p = Real("x"), Real("p")


# 2.4 #19. Prove lim_{x->3} (4x - 5) = 7.
# `l.auto()` on the goal: "z3 returned unknown". z3 can't invent delta.
# After giving delta, plain `l.auto()` said "z3 found a countermodel" (|.| is a
# definition, so z3 is free to interpret it), and then the diagnosis printed
# "passes with by=[real.abs.defn]".
@Theorem(has_lim_at(Lambda(x, 4 * x - 5), 3, 7))
def lim_linear(l):
    l.unfold(has_lim_at)
    eps = l.fix()
    l.intro()
    l.exists(eps / 4)
    l.auto(by=[abs.defn])


# 2.4 #25. Prove lim_{x->2} x^2 = 4. The textbook trick: first ask |x - 2| < 1.
@Theorem(has_lim_at(Lambda(x, x**2), 2, 4))
def lim_square(l):
    l.unfold(has_lim_at)
    eps = l.fix()
    l.intro()
    l.exists(min(1, eps / 5))
    l.auto(by=[abs.defn, min.defn])


# 2.3 #63 (squeeze). lim_{x->0} x^2 sin(1/x) = 0.
# There is no squeeze theorem for functions; `search(has_lim_at)` only showed
# the definition. Doing it by hand with delta = min(1, eps) works in one step.
# Splitting it into careful `have`s was *worse*: proving
# |y^2 sin(1/y)| <= y^2 with by=[abs_mul, abs.defn] timed out until abs_mul
# was instantiated by hand.
@Theorem(has_lim_at(Lambda(x, x**2 * real.sin(1 / x)), 0, 0))
def lim_squeeze(l):
    l.unfold(has_lim_at)
    eps = l.fix()
    l.intro()
    l.exists(min(1, eps))
    l.auto(by=[abs.defn, min.defn, real.sin_range])


# 2.5 #? x^3 + x - 1 = 0 has a root in (0, 1).
# The intended solution is the IVT, but z3 decides polynomial arithmetic over
# the reals, so the statement alone is enough.
@Theorem(Exists(x, And(0 < x, x < 1, x**3 + x - 1 == 0)))
def exists_root_cubic(l):
    l.auto()


# 2.5 #? cos x = x has a solution. Now the IVT is needed.
# Continuity of cos x - x: `cont_lemma` breaks it into pieces; cos comes from
# `cont_at_cos`. The IVT wants `cont_on` over a closed interval.
@Theorem(Exists(x, And(0 < x, x < real.pi, real.cos(x) == x)))
def exists_cos_eq_self(l):
    f = Lambda(x, real.cos(x) - x)
    cont = cont_lemma(real.cos(x) - x, x, by=[cont_at_cos])
    interval = real.icc(0, real.pi)
    l.have(cont_on(f, interval), by=[cont_on.defn, cont, cont_within_at_of_cont_at])
    # f(0) = 1 > 0 and f(pi) = -1 - pi < 0, so the IVT finds a zero.
    l.have(
        Exists(x, And(0 < x, x < real.pi, f[x] == 0)),
        by=[intermediate_value(f, 0, real.pi, 0), real.cos_0, real.cos_pi, real.pi_bnd],
    )
    l.auto()


# 2.5 #? Where is f continuous? f(x) = x^2 sin(x) + 3: everywhere.
@Theorem(ForAll(p, cont_at(Lambda(x, x**2 * real.sin(x) + 3), p)))
def cont_poly_sin(l):
    l.auto(by=[cont_lemma(x**2 * real.sin(x) + 3, x, by=[cont_at_sin])])


if __name__ == "__main__":
    for thm in [lim_linear, lim_square, lim_squeeze, exists_cos_eq_self]:
        print(kd.pretty_expr(thm.thm))
