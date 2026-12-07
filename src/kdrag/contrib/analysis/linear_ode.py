"""Integrating-factor solutions for scalar linear ODEs on the real line."""

from kdrag import Theorem, define
from kdrag.contrib.analysis.deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_mul,
)
from kdrag.smt import And, Consts, Eq, Exists, ForAll, Lambda, Reals
from kdrag.theories import real
from kdrag.theories.real.cont import is_cont_mul

from .darboux_ftc import exists_normalized_primitive
from .exp import has_deriv_at_exp_comp
from .mvt import equal_of_same_initial_value_and_derivative


y, z, p, q, P, Q = Consts("y z p q P Q", real.RFun)
t, t0, y0 = Reals("t t0 y0")

solves_ivp = define(
    "linear_ode.solves_ivp",
    [y, p, q, t0, y0],
    And(y[t0] == y0, ForAll(t, has_deriv_at(y, q[t] - p[t] * y[t], t))),
)

integrating_primitives = define(
    "linear_ode.integrating_primitives",
    [P, Q, p, q, t0],
    And(
        P[t0] == 0,
        Q[t0] == 0,
        ForAll(t, has_deriv_at(P, p[t], t)),
        ForAll(t, has_deriv_at(Q, real.exp(P[t]) * q[t], t)),
    ),
)


def solution(P, Q, y0):
    """P is the integral of p and Q the integral of exp(P) q, both from t₀."""
    return Lambda(t, real.exp(-P[t]) * (y0 + Q[t]))


@Theorem(
    ForAll(
        [P, Q, p, q, t0, y0],
        integrating_primitives(P, Q, p, q, t0),
        solves_ivp(solution(P, Q, y0), p, q, t0, y0),
    )
)
def integrating_factor_exists(l):
    P, Q, p, q, t0, y0 = l.fixes()
    l.unfold(integrating_primitives)
    _, _, dP, dQ = l.andE(l.intro())
    l.unfold(solves_ivp)
    l.split()
    l.auto(by=[real.exp_zero])

    point = l.fix()
    l.specialize(dP, point)
    l.specialize(dQ, point)
    negative = Lambda(t, -P[t])
    inverse = Lambda(t, real.exp(-P[t]))
    offset = Lambda(t, y0 + Q[t])
    l.have(
        has_deriv_at(negative, -p[point], point),
        by=[
            has_deriv_at_const_mul(-1, P, point, p[point]),
        ],
    )
    d_inverse = -p[point] * inverse[point]
    l.have(
        has_deriv_at(inverse, d_inverse, point),
        by=[
            has_deriv_at_exp_comp(negative, -p[point], point),
        ],
    )
    d_offset = real.exp(P[point]) * q[point]
    l.have(
        has_deriv_at(offset, d_offset, point),
        by=[
            has_deriv_at_const(y0, point),
            has_deriv_at_add(Lambda(t, y0), Q, point, 0, d_offset),
        ],
    )
    candidate = solution(P, Q, y0)
    curve_eq = l.have(
        candidate == inverse * offset, by=[real.fmul.defn(inverse, offset)]
    )
    product_derivative = d_inverse * offset[point] + inverse[point] * d_offset
    l.have(
        has_deriv_at(inverse * offset, product_derivative, point),
        by=[
            has_deriv_at_mul(inverse, offset, point, d_inverse, d_offset),
        ],
    )
    derivative_eq = l.have(
        product_derivative
        == q[point] - p[point] * (real.exp(-P[point]) * (y0 + Q[point])),
        by=[real.exp_div(P[point], 0)],
    )
    l.rw(curve_eq, beta=False)
    l.rw(derivative_eq, rev=True, beta=False)
    l.assumption()


@Theorem(
    ForAll(
        [P, Q, p, q, t0, y0, y],
        integrating_primitives(P, Q, p, q, t0),
        solves_ivp(y, p, q, t0, y0),
        y == solution(P, Q, y0),
    )
)
def integrating_factor_unique(l):
    P, Q, p, q, t0, y0, y = l.fixes()
    l.unfold(integrating_primitives, solves_ivp)
    primitives, initial_value = l.intros()
    _, _, dP, dQ = l.andE(primitives)
    _, dy = l.andE(initial_value)
    factor = Lambda(t, real.exp(P[t]))
    weighted = factor * y
    offset = Lambda(t, y0 + Q[t])
    forcing = Lambda(t, real.exp(P[t]) * q[t])
    l.have(ForAll(t, has_deriv_at(weighted, forcing[t], t)))
    with l:
        point = l.fix()
        l.specialize(dP, point)
        l.specialize(dy, point)
        derivative = p[point] * factor[point]
        l.have(
            has_deriv_at(factor, derivative, point),
            by=[has_deriv_at_exp_comp(P, p[point], point)],
        )
        l.auto(
            by=[
                has_deriv_at_mul(
                    factor, y, point, derivative, q[point] - p[point] * y[point]
                )
            ]
        )
    l.have(ForAll(t, has_deriv_at(offset, forcing[t], t)))
    with l:
        point = l.fix()
        l.specialize(dQ, point)
        l.auto(
            by=[
                has_deriv_at_const(y0, point),
                has_deriv_at_add(Lambda(t, y0), Q, point, 0, forcing[point]),
            ]
        )
    l.have(weighted[t0] == offset[t0], by=[real.fmul.defn(factor, y), real.exp_zero])
    l.have(
        weighted == offset,
        by=[equal_of_same_initial_value_and_derivative(weighted, offset, forcing, t0)],
    )
    l.ext()
    point = l.fix()
    l.have(
        real.exp(P[point]) * y[point] == offset[point], by=[real.fmul.defn(factor, y)]
    )
    l.auto(by=[real.exp_div(P[point], 0)])


@Theorem(
    ForAll(
        [P, Q, p, q, t0, y0, y],
        integrating_primitives(P, Q, p, q, t0),
        Eq(solves_ivp(y, p, q, t0, y0), y == solution(P, Q, y0)),
    )
)
def integrating_factor_solution(l):
    P, Q, p, q, t0, y0, y = l.fixes()
    l.intro()
    l.auto(
        by=[
            integrating_factor_exists(P, Q, p, q, t0, y0),
            integrating_factor_unique(P, Q, p, q, t0, y0, y),
        ]
    )


@Theorem(
    ForAll(
        [p, q, t0],
        real.is_cont(p),
        real.is_cont(q),
        Exists([P, Q], integrating_primitives(P, Q, p, q, t0)),
    )
)
def integrating_primitives_exist(l):
    p, q, t0 = l.fixes()
    continuous_p, _ = l.intros()
    P, primitive = l.obtain(
        l.specialize(exists_normalized_primitive, p, t0, continuous_p)
    )
    _, dP = l.andE(primitive)
    factor = Lambda(t, real.exp(P[t]))
    l.have(real.is_cont(factor))
    with l:
        l.unfold(real.is_cont)
        point = l.fix()
        l.specialize(dP, point)
        derivative = p[point] * real.exp(P[point])
        l.have(
            has_deriv_at(factor, derivative, point),
            by=[
                has_deriv_at_exp_comp(P, p[point], point),
            ],
        )
        l.auto(by=[cont_at_of_has_deriv_at(factor, point, derivative)])
    forcing = Lambda(t, real.exp(P[t]) * q[t])
    l.have(forcing == factor * q, by=[real.fmul.defn(factor, q)])
    continuous_forcing = l.have(real.is_cont(forcing), by=[is_cont_mul(factor, q)])
    Q, _ = l.obtain(
        l.specialize(exists_normalized_primitive, forcing, t0, continuous_forcing)
    )
    l.exists(P, Q)
    l.auto(by=[integrating_primitives.defn(P, Q, p, q, t0)])


@Theorem(
    ForAll(
        [p, q, t0, y0],
        real.is_cont(p),
        real.is_cont(q),
        Exists(
            y,
            solves_ivp(y, p, q, t0, y0),
            ForAll(z, solves_ivp(z, p, q, t0, y0), z == y),
        ),
    )
)
def linear_initial_value_problem(l):
    """Continuous coefficients give a unique solution for all real time."""
    p, q, t0, y0 = l.fixes()
    continuous_p, continuous_q = l.intros()
    (P, Q), _ = l.obtain(
        l.specialize(integrating_primitives_exist, p, q, t0, continuous_p, continuous_q)
    )
    l.exists(solution(P, Q, y0))
    l.split()
    l.auto(by=[integrating_factor_exists(P, Q, p, q, t0, y0)])
    z = l.fix()
    l.intro()
    l.auto(by=[integrating_factor_unique(P, Q, p, q, t0, y0, z)])
