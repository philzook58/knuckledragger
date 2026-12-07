"""A constant-forcing example of the integrating-factor solution.

Run with `python -m examples.ode.integrating_factor`.
"""

from kdrag import Theorem
from kdrag.contrib.analysis.deriv import (
    has_deriv_at,
    has_deriv_at_const,
    has_deriv_at_scaled_shift,
    has_deriv_at_sub,
)
from kdrag.contrib.analysis.exp import has_deriv_at_exp_comp
from kdrag.contrib.analysis.linear_ode import (
    integrating_factor_exists as integrating_factor_exists,
    integrating_factor_solution,
    integrating_factor_unique as integrating_factor_unique,
    integrating_primitives,
    integrating_primitives_exist as integrating_primitives_exist,
    linear_initial_value_problem,
    solution,
    solves_ivp,
)
from kdrag.smt import Const, Eq, ForAll, Lambda, Reals, RealVal
from kdrag.theories import real

y = Const("y", real.RFun)
t, t0, y0 = Reals("t t0 y0")
one = Lambda(t, RealVal(1))


@Theorem(
    ForAll(
        [t0, y0, y],
        Eq(
            solves_ivp(y, one, one, t0, y0),
            y == Lambda(t, 1 + (y0 - 1) * real.exp(-(t - t0))),
        ),
    )
)
def constant_input_solution(l):
    """Compute the solution for the constant forcing y′ + y = 1."""
    t0, y0, y = l.fixes()
    P = Lambda(t, t - t0)
    factor = Lambda(t, real.exp(t - t0))
    Q = Lambda(t, factor[t] - 1)
    l.have(integrating_primitives(P, Q, one, one, t0))
    with l:
        l.unfold(integrating_primitives)
        l.split()
        l.auto(by=[])
        l.auto(by=[real.exp_zero])
        point = l.fix()
        l.auto(by=[has_deriv_at_scaled_shift(1, t0, point)])
        point = l.fix()
        l.have(has_deriv_at(P, 1, point), by=[has_deriv_at_scaled_shift(1, t0, point)])
        l.have(
            has_deriv_at(factor, real.exp(P[point]), point),
            by=[has_deriv_at_exp_comp(P, 1, point)],
        )
        l.auto(
            by=[
                has_deriv_at_const(1, point),
                has_deriv_at_sub(factor, one, point, factor[point], 0),
            ]
        )
    l.have(solution(P, Q, y0) == Lambda(t, 1 + (y0 - 1) * real.exp(-(t - t0))))
    with l:
        l.ext()
        point = l.fix()
        l.auto(by=[real.exp_div(point - t0, 0)])
    l.auto(by=[integrating_factor_solution(P, Q, one, one, t0, y0, y)])


if __name__ == "__main__":
    print(integrating_factor_solution)
    print(linear_initial_value_problem)
    print(constant_input_solution)
