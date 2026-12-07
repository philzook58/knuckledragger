"""Exponential growth and decay as the IVP y′ = k y.

Run with `python -m examples.ode.exponential`.
"""

from kdrag import Theorem
from kdrag.contrib.analysis.deriv import has_deriv_at_const, has_deriv_at_scaled_shift
from kdrag.smt import Const, Eq, ForAll, Lambda, Reals, RealVal
from kdrag.theories import real

from kdrag.contrib.analysis.linear_ode import (
    integrating_factor_solution,
    integrating_primitives,
    solution,
    solves_ivp,
)

y = Const("y", real.RFun)
k, t, t0, y0, a, b = Reals("k t t0 y0 a b")


def exponential(k, t0, y0):
    return Lambda(t, y0 * real.exp(k * (t - t0)))


@Theorem(
    ForAll(
        [k, t0, y0, y],
        Eq(
            solves_ivp(y, Lambda(t, -k), Lambda(t, RealVal(0)), t0, y0),
            y == exponential(k, t0, y0),
        ),
    )
)
def exponential_growth_and_decay(l):
    """One formula solves the IVP for positive, zero, and negative rates."""
    k, t0, y0, y = l.fixes()
    p = Lambda(t, -k)
    zero = Lambda(t, RealVal(0))
    P = Lambda(t, -k * (t - t0))
    l.have(integrating_primitives(P, zero, p, zero, t0))
    with l:
        l.unfold(integrating_primitives)
        l.split()
        l.auto(by=[])
        l.auto(by=[])
        point = l.fix()
        l.auto(by=[has_deriv_at_scaled_shift(-k, t0, point)])
        point = l.fix()
        l.auto(by=[has_deriv_at_const(0, point)])
    l.have(solution(P, zero, y0) == exponential(k, t0, y0))
    with l:
        l.ext()
        l.fix()
        l.auto(by=[])
    l.auto(by=[integrating_factor_solution(P, zero, p, zero, t0, y0, y)])


@Theorem(ForAll([a, b], a < b, real.exp(a) < real.exp(b)))
def _exp_strictly_increasing(l):
    a, b = l.fixes()
    l.intro()
    l.have(real.exp(b) == real.exp(a) * real.exp(b - a), by=[real.exp_add(a, b - a)])
    l.auto(by=[real.exp_lower(b - a), real.exp_pos(a)])


@Theorem(
    ForAll(
        [k, t0, y0, a, b],
        k > 0,
        y0 > 0,
        a < b,
        exponential(k, t0, y0)[a] < exponential(k, t0, y0)[b],
    )
)
def positive_rate_grows(l):
    k, t0, y0, a, b = l.fixes()
    l.intros()
    l.auto(by=[_exp_strictly_increasing(k * (a - t0), k * (b - t0))])


@Theorem(
    ForAll(
        [k, t0, y0, a, b],
        k < 0,
        y0 > 0,
        a < b,
        exponential(k, t0, y0)[b] < exponential(k, t0, y0)[a],
    )
)
def negative_rate_decays(l):
    k, t0, y0, a, b = l.fixes()
    l.intros()
    l.auto(by=[_exp_strictly_increasing(k * (b - t0), k * (a - t0))])


if __name__ == "__main__":
    for proof in (
        exponential_growth_and_decay,
        positive_rate_grows,
        negative_rate_decays,
    ):
        print(proof)
