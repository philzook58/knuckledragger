"""
The derivative (Goldblatt §8.1).

`contrib.analysis.deriv.has_deriv_at(f, a, p)` is the limit of the difference
quotient, so its nonstandard form is §7.3 applied to that quotient.
"""

import kdrag.smt as smt
from kdrag import Theorem
from kdrag.smt import And, Const, ForAll, Implies, Not, Real
from kdrag.theories.real import RFun
from kdrag.contrib.analysis.deriv import has_deriv_at, quot

from .hyperreal import X, heq, star_of, starfun
from .hlim import has_lim_at_iff_approx
from .nsa import approx

f = Const("f", RFun)
a, p = Real("a"), Real("p")


@Theorem(
    ForAll(
        [f, a, p],
        smt.Eq(
            has_deriv_at(f, a, p),
            ForAll(
                X,
                Implies(
                    And(approx(X, star_of(p)), Not(heq(X, star_of(p)))),
                    approx(starfun(quot(f, p), X), star_of(a)),
                ),
            ),
        ),
    )
)
def has_deriv_at_iff_approx(l):
    """Theorem 8.1.1 (Isabelle `NSDERIV_DERIV_iff`): a is the derivative iff
    every difference quotient at a point infinitely close to p is ≈ a."""
    f, a, p = l.fixes()
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_iff_approx(quot(f, p), p, a)])
