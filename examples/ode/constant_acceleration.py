"""Free particles and free fall as constant-acceleration IVPs in one dimension.

Run with `python -m examples.ode.constant_acceleration`.
"""

from kdrag import Theorem, define
from kdrag.contrib.analysis.deriv import (
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_comp,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_scaled_shift,
    has_deriv_at_sq,
)
from kdrag.smt import And, Consts, Eq, ForAll, Lambda, Reals, RealVal
from kdrag.theories import real

from kdrag.contrib.analysis.mvt import equal_of_same_initial_value_and_derivative

x, v = Consts("x v", real.RFun)
a, gravity, t, t0, x0, v0 = Reals("a gravity t t0 x0 v0")

solves_ivp = define(
    "acceleration.solves_ivp",
    [x, v, a, t0, x0, v0],
    And(
        x[t0] == x0,
        v[t0] == v0,
        ForAll(t, has_deriv_at(x, v[t], t)),
        ForAll(t, has_deriv_at(v, a, t)),
    ),
)


def trajectory(a, t0, x0, v0):
    """Position and velocity after elapsed time t − t₀."""
    return (
        Lambda(t, x0 + v0 * (t - t0) + (a / 2) * ((t - t0) * (t - t0))),
        Lambda(t, v0 + a * (t - t0)),
    )


@Theorem(ForAll([a, t0, x0, v0], solves_ivp(*trajectory(a, t0, x0, v0), a, t0, x0, v0)))
def constant_acceleration_exists(l):
    a, t0, x0, v0 = l.fixes()
    position, velocity = trajectory(a, t0, x0, v0)
    l.unfold(solves_ivp)
    l.split()
    l.auto(by=[])
    l.auto(by=[])

    point = l.fix()
    elapsed = Lambda(t, t - t0)
    square = Lambda(t, t * t)
    elapsed_sq = Lambda(t, square[elapsed[t]])
    l.have(
        has_deriv_at(elapsed_sq, 2 * elapsed[point], point),
        by=[
            has_deriv_at_scaled_shift(1, t0, point),
            has_deriv_at_sq(elapsed[point]),
            has_deriv_at_comp(elapsed, square, point, 1, 2 * elapsed[point]),
        ],
    )
    linear = Lambda(t, x0 + v0 * (t - t0))
    quadratic = Lambda(t, (a / 2) * elapsed_sq[t])
    l.have(
        has_deriv_at(linear, v0, point),
        by=[
            has_deriv_at_const(x0, point),
            has_deriv_at_scaled_shift(v0, t0, point),
            has_deriv_at_add(Lambda(t, x0), Lambda(t, v0 * (t - t0)), point, 0, v0),
        ],
    )
    l.have(
        has_deriv_at(quadratic, a * elapsed[point], point),
        by=[
            has_deriv_at_const_mul(a / 2, elapsed_sq, point, 2 * elapsed[point]),
        ],
    )
    l.have(position == linear + quadratic)
    with l:
        l.ext()
        l.fix()
        l.auto(by=[])
    l.auto(by=[has_deriv_at_add(linear, quadratic, point, v0, a * elapsed[point])])

    point = l.fix()
    l.auto(
        by=[
            has_deriv_at_const(v0, point),
            has_deriv_at_scaled_shift(a, t0, point),
            has_deriv_at_add(Lambda(t, v0), Lambda(t, a * (t - t0)), point, 0, a),
        ]
    )


def _solution_formula(a, t0, x0, v0, x, v):
    position, velocity = trajectory(a, t0, x0, v0)
    return Eq(solves_ivp(x, v, a, t0, x0, v0), And(x == position, v == velocity))


@Theorem(ForAll([a, t0, x0, v0, x, v], _solution_formula(a, t0, x0, v0, x, v)))
def constant_acceleration_solution(l):
    a, t0, x0, v0, x, v = l.fixes()
    position, velocity = trajectory(a, t0, x0, v0)
    l.split()
    with l:
        l.unfold(solves_ivp)
        _, _, dx, _ = l.andE(l.intro())
        l.have(
            v == velocity,
            by=[
                constant_acceleration_exists(a, t0, x0, v0),
                solves_ivp.defn(position, velocity, a, t0, x0, v0),
                equal_of_same_initial_value_and_derivative(
                    v, velocity, Lambda(t, a), t0
                ),
            ],
        )
        explicit = l.have(
            solves_ivp(position, velocity, a, t0, x0, v0),
            by=[constant_acceleration_exists(a, t0, x0, v0)],
        )
        l.unfold(solves_ivp, at=explicit)
        _, _, position_derivative, _ = l.andE(l.top_goal().ctx[-1])
        initial = l.have(x[t0] == position[t0], by=[])
        same_derivative = l.have(ForAll(t, has_deriv_at(x, velocity[t], t)))
        with l:
            point = l.fix()
            l.specialize(dx, point)
            l.auto(by=[])
        explicit_derivative = l.have(ForAll(t, has_deriv_at(position, velocity[t], t)))
        with l:
            point = l.fix()
            l.specialize(position_derivative, point)
            l.auto(by=[])
        l.specialize(
            equal_of_same_initial_value_and_derivative,
            x,
            position,
            velocity,
            t0,
            initial,
            same_derivative,
            explicit_derivative,
        )
        l.auto(by=[])
    with l:
        l.intro()
        l.auto(by=[constant_acceleration_exists(a, t0, x0, v0)])


@Theorem(ForAll([t0, x0, v0, x, v], _solution_formula(RealVal(0), t0, x0, v0, x, v)))
def free_particle(l):
    t0, x0, v0, x, v = l.fixes()
    l.exact(constant_acceleration_solution(0, t0, x0, v0, x, v))


@Theorem(
    ForAll(
        [gravity, t0, x0, v0, x, v],
        gravity > 0,
        _solution_formula(-gravity, t0, x0, v0, x, v),
    )
)
def free_fall(l):
    """Constant downward gravity with the vertical coordinate pointing up."""
    gravity, t0, x0, v0, x, v = l.fixes()
    l.intro()
    l.auto(by=[constant_acceleration_solution(-gravity, t0, x0, v0, x, v)])


if __name__ == "__main__":
    for proof in (free_particle, free_fall):
        print(proof)
