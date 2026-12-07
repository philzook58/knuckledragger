"""A forced oscillator by variation of constants and the sine kernel.

The force at time s contributes in proportion to sin(omega * (t - s)) / omega
at time t. The sine-difference identity splits this kernel into two products,
so we can verify the solution by differentiating two ordinary primitives.

Run with `python -m examples.ode.forced_sho`.
"""

from kdrag import Theorem, define, prove
from kdrag.contrib.analysis.darboux_algebra import (
    has_darboux_integral_linear_combination,
)
from kdrag.contrib.analysis.darboux_ftc import (
    exists_normalized_primitive,
    has_darboux_integral_of_primitive,
)
from kdrag.contrib.analysis.darboux_integral import (
    has_darboux_integral,
    has_darboux_integral_congr,
)
from kdrag.contrib.analysis.deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_const,
    has_deriv_at_linear_combination,
    has_deriv_at_mul,
    has_deriv_at_scaled_shift,
    has_deriv_at_sub,
    linear_combination,
)
from kdrag.contrib.analysis.trig import (
    cos,
    cos_zero,
    has_deriv_at_cos,
    has_deriv_at_cos_comp,
    has_deriv_at_sin,
    has_deriv_at_sin_comp,
    sin,
    sin_sq_add_cos_sq,
    sin_sub,
    sin_zero,
)
from kdrag.smt import And, Consts, Eq, Exists, ForAll, Lambda, Reals, RealVal
from kdrag.theories import real
from kdrag.theories.real.cont import is_cont_mul

from examples.ode import sho

x, v, other_x, other_v, f, g, C, S, c, s = Consts(
    "x v other_x other_v f g C S c s", real.RFun
)
omega, t0, x0, v0, t, source = Reals("omega t0 x0 v0 t source")

_product_value = prove(
    ForAll([x, v, t], (x * v)[t] == x[t] * v[t]), by=[real.fmul.defn]
)
a, b, other_x0, other_v0 = Reals("a b other_x0 other_v0")
_one = RealVal(1)
_zero_force = Lambda(t, RealVal(0))

solves_ivp = define(
    "forced_sho.solves_ivp",
    [x, v, f, omega, t0, x0, v0],
    And(
        x[t0] == x0,
        v[t0] == v0,
        ForAll(t, has_deriv_at(x, v[t], t)),
        ForAll(t, has_deriv_at(v, f[t] - omega * omega * x[t], t)),
    ),
)


def sine_kernel(omega, lag):
    """The position at this lag after a unit change in initial velocity."""
    return sin(omega * lag) / omega


def kernel_forcing(omega, f, time):
    return Lambda(source, sine_kernel(omega, time - source) * f[source])


# The two coordinates of the rotating basis.
def _basis(omega, t0):
    return Lambda(t, cos(omega * (t - t0))), Lambda(t, sin(omega * (t - t0)))


@Theorem(
    ForAll(
        [omega, t0, t],
        And(
            has_deriv_at(_basis(omega, t0)[0], -omega * sin(omega * (t - t0)), t),
            has_deriv_at(_basis(omega, t0)[1], omega * cos(omega * (t - t0)), t),
        ),
    )
)
def _basis_derivatives(l):
    omega, t0, point = l.fixes()
    phase = Lambda(t, omega * (t - t0))
    l.have(
        has_deriv_at(phase, omega, point),
        by=[has_deriv_at_scaled_shift(omega, t0, point)],
    )
    l.split()
    l.auto(by=[has_deriv_at_cos_comp(phase, omega, point)])
    l.auto(by=[has_deriv_at_sin_comp(phase, omega, point)])


def _weighted_forcing(omega, t0, f):
    c, s = _basis(omega, t0)
    return Lambda(t, c[t] * f[t]), Lambda(t, s[t] * f[t])


@Theorem(
    ForAll(
        [omega, t0, f],
        real.is_cont(f),
        And(
            real.is_cont(_weighted_forcing(omega, t0, f)[0]),
            real.is_cont(_weighted_forcing(omega, t0, f)[1]),
        ),
    )
)
def _weighted_forcing_is_continuous(l):
    omega, t0, f = l.fixes()
    l.intro()
    c, s = _basis(omega, t0)
    for basis, derivative in ((c, -omega * s[t]), (s, omega * c[t])):
        l.have(real.is_cont(basis))
        with l:
            l.unfold(real.is_cont)
            point = l.fix()
            value = Lambda(t, derivative)[point]
            l.have(
                has_deriv_at(basis, value, point),
                by=[_basis_derivatives(omega, t0, point)],
            )
            l.auto(by=[cont_at_of_has_deriv_at(basis, point, value)])
    l.split()
    for basis in (c, s):
        l.auto(by=[is_cont_mul(basis, f), real.fmul.defn(basis, f)])


def _rotate_back(omega, c, s, C, S):
    """Rotate the accumulated forcing back into position and velocity."""
    return (
        linear_combination(1 / omega, s * C, -1 / omega, c * S),
        linear_combination(_one, c * C, _one, s * S),
    )


@Theorem(
    ForAll(
        [omega, c, s, f, C, S, t],
        omega > 0,
        c[t] * c[t] + s[t] * s[t] == 1,
        has_deriv_at(c, -omega * s[t], t),
        has_deriv_at(s, omega * c[t], t),
        has_deriv_at(C, c[t] * f[t], t),
        has_deriv_at(S, s[t] * f[t], t),
        And(
            has_deriv_at(
                _rotate_back(omega, c, s, C, S)[0],
                _rotate_back(omega, c, s, C, S)[1][t],
                t,
            ),
            has_deriv_at(
                _rotate_back(omega, c, s, C, S)[1],
                f[t] - omega * omega * _rotate_back(omega, c, s, C, S)[0][t],
                t,
            ),
        ),
    )
)
def _differentiate_particular(l):
    """Rotate back and cancel the unforced part by the product rule."""
    omega, c, s, f, C, S, point = l.fixes()
    l.intros()
    position, velocity = _rotate_back(omega, c, s, C, S)
    dc, ds = -omega * s[point], omega * c[point]
    dC, dS = c[point] * f[point], s[point] * f[point]

    # Differentiate the four products once, then form the two coordinates.
    products = []
    for left, right, dl, dr in (
        (s, C, ds, dC),
        (c, S, dc, dS),
        (c, C, dc, dC),
        (s, S, ds, dS),
    ):
        product = left * right
        derivative = dl * right[point] + left[point] * dr
        l.have(
            has_deriv_at(product, derivative, point),
            by=[
                has_deriv_at_mul(left, right, point, dl, dr),
            ],
        )
        l.specialize(_product_value, left, right, point)
        products.append((product, derivative))

    sine_C, cosine_S, cosine_C, sine_S = products
    l.split()
    for a, b, left, right, target in (
        (1 / omega, -1 / omega, sine_C, cosine_S, velocity[point]),
        (
            _one,
            _one,
            cosine_C,
            sine_S,
            f[point] - omega * omega * position[point],
        ),
    ):
        left_product, dl = left
        right_product, dr = right
        l.have(a * dl + b * dr == target, by=[])
        l.auto(
            by=[
                has_deriv_at_linear_combination(
                    a,
                    left_product,
                    b,
                    right_product,
                    point,
                    dl,
                    dr,
                )
            ]
        )


def _normalized_primitives(omega, t0, f, C, S):
    cos_force, sin_force = _weighted_forcing(omega, t0, f)
    return And(
        C[t0] == 0,
        S[t0] == 0,
        ForAll(t, has_deriv_at(C, cos_force[t], t)),
        ForAll(t, has_deriv_at(S, sin_force[t], t)),
    )


@Theorem(
    ForAll(
        [omega, t0, f],
        real.is_cont(f),
        Exists([C, S], _normalized_primitives(omega, t0, f, C, S)),
    )
)
def _exists_forcing_primitives(l):
    omega, t0, f = l.fixes()
    continuous = l.intro()
    cos_force, sin_force = _weighted_forcing(omega, t0, f)
    continuous_cos, continuous_sin = l.andE(
        l.specialize(_weighted_forcing_is_continuous, omega, t0, f, continuous)
    )
    C, _ = l.obtain(
        l.specialize(exists_normalized_primitive, cos_force, t0, continuous_cos)
    )
    S, _ = l.obtain(
        l.specialize(exists_normalized_primitive, sin_force, t0, continuous_sin)
    )
    l.exists(C, S)
    l.auto(by=[])


@Theorem(
    ForAll(
        [omega, t0, f, C, S],
        omega > 0,
        _normalized_primitives(omega, t0, f, C, S),
        solves_ivp(*_rotate_back(omega, *_basis(omega, t0), C, S), f, omega, t0, 0, 0),
    )
)
def particular_solution(l):
    """The two primitives give the response with zero initial data."""
    omega, t0, f, C, S = l.fixes()
    l.unfold(solves_ivp)
    _, primitives = l.intros()
    _, _, dC, dS = l.andE(primitives)
    c, s = _basis(omega, t0)
    position, velocity = _rotate_back(omega, c, s, C, S)
    equations = l.have(
        ForAll(
            t,
            And(
                has_deriv_at(position, velocity[t], t),
                has_deriv_at(velocity, f[t] - omega * omega * position[t], t),
            ),
        )
    )
    with l:
        point = l.fix()
        l.specialize(dC, point)
        l.specialize(dS, point)
        l.have(
            c[point] * c[point] + s[point] * s[point] == 1,
            by=[sin_sq_add_cos_sq(omega * (point - t0))],
        )
        l.andE(
            l.have(
                And(
                    has_deriv_at(c, -omega * s[point], point),
                    has_deriv_at(s, omega * c[point], point),
                ),
                by=[_basis_derivatives(omega, t0, point)],
            )
        )
        l.auto(by=[_differentiate_particular(omega, c, s, f, C, S, point)])
    l.split()
    l.auto(by=[real.fmul.defn(s, C), real.fmul.defn(c, S)])
    l.auto(by=[real.fmul.defn(c, C), real.fmul.defn(s, S)])
    for _ in range(2):
        point = l.fix()
        l.specialize(equations, point)
        l.auto(by=[])


@Theorem(
    ForAll(
        [omega, t0, t, source],
        omega > 0,
        sine_kernel(omega, t - source)
        == (
            _basis(omega, t0)[1][t] * _basis(omega, t0)[0][source]
            - _basis(omega, t0)[0][t] * _basis(omega, t0)[1][source]
        )
        / omega,
    )
)
def sine_kernel_difference(l):
    """Separate observation time from forcing time in the kernel."""
    omega, t0, point, source = l.fixes()
    l.intro()
    angle, earlier = omega * (point - t0), omega * (source - t0)
    l.have(omega * (point - source) == angle - earlier, by=[])
    l.auto(by=[sin_sub(angle, earlier)])


@Theorem(
    ForAll(
        [omega, t0, f, C, S, t],
        omega > 0,
        t0 <= t,
        real.is_cont(f),
        _normalized_primitives(omega, t0, f, C, S),
        has_darboux_integral(
            kernel_forcing(omega, f, t),
            t0,
            t,
            _rotate_back(omega, *_basis(omega, t0), C, S)[0][t],
        ),
    )
)
def particular_solution_is_convolution(l):
    """Linearity of integration combines the two contributions into one kernel."""
    omega, t0, f, C, S, point = l.fixes()
    _, _, continuous, primitives = l.intros()
    _, _, dC, dS = l.andE(primitives)
    c, s = _basis(omega, t0)
    cos_force, sin_force = _weighted_forcing(omega, t0, f)
    l.specialize(_weighted_forcing_is_continuous, omega, t0, f, continuous)
    for integrand, primitive, derivative in ((cos_force, C, dC), (sin_force, S, dS)):
        l.have(ForAll(t, t0 <= t, t <= point, has_deriv_at(primitive, integrand[t], t)))
        with l:
            u = l.fix()
            l.intros()
            l.specialize(derivative, u)
            l.auto(by=[])
        l.have(
            has_darboux_integral(integrand, t0, point, primitive[point]),
            by=[
                has_darboux_integral_of_primitive(primitive, integrand, t0, point),
            ],
        )

    a, b = (1 / omega) * s[point], (-1 / omega) * c[point]
    summed = linear_combination(a, cos_force, b, sin_force)
    value = a * C[point] + b * S[point]
    integral = l.have(
        has_darboux_integral(summed, t0, point, value),
        by=[
            has_darboux_integral_linear_combination(
                cos_force, sin_force, t0, point, C[point], S[point], a, b
            ),
        ],
    )
    kernel_eq = l.have(kernel_forcing(omega, f, point) == summed)
    with l:
        l.ext()
        u = l.fix()
        l.auto(by=[sine_kernel_difference(omega, t0, point, u)])
    position, _ = _rotate_back(omega, c, s, C, S)
    first = l.specialize(_product_value, s, C, point)
    second = l.specialize(_product_value, c, S, point)
    value_eq = l.have(position[point] == value)
    with l:
        l.beta()
        l.rw(first)
        l.rw(second)
        l.auto(by=[])
    l.specialize(
        has_darboux_integral_congr,
        kernel_forcing(omega, f, point),
        summed,
        t0,
        point,
        position[point],
        value,
        kernel_eq,
        value_eq,
        integral,
    )
    l.assumption()


@Theorem(
    ForAll(
        [a, b, omega, t0, x0, v0, other_x0, other_v0, f, g, x, v, other_x, other_v],
        solves_ivp(x, v, f, omega, t0, x0, v0),
        solves_ivp(other_x, other_v, g, omega, t0, other_x0, other_v0),
        solves_ivp(
            linear_combination(a, x, b, other_x),
            linear_combination(a, v, b, other_v),
            linear_combination(a, f, b, g),
            omega,
            t0,
            a * x0 + b * other_x0,
            a * v0 + b * other_v0,
        ),
    )
)
def superpose_solutions(l):
    """Combine forces, initial data, and trajectories with the same coefficients."""
    a, b, omega, t0, x0, v0, other_x0, other_v0, f, g, x, v, other_x, other_v = (
        l.fixes()
    )
    l.unfold(solves_ivp)
    first, second = l.intros()
    _, _, dx, dv = l.andE(first)
    _, _, other_dx, other_dv = l.andE(second)
    l.split()
    l.auto(by=[])
    l.auto(by=[])
    for curve, other, derivative, other_derivative, value, other_value in (
        (x, other_x, dx, other_dx, v[t], other_v[t]),
        (
            v,
            other_v,
            dv,
            other_dv,
            f[t] - omega * omega * x[t],
            g[t] - omega * omega * other_x[t],
        ),
    ):
        point = l.fix()
        l.specialize(derivative, point)
        l.specialize(other_derivative, point)
        l.auto(
            by=[
                has_deriv_at_linear_combination(
                    a,
                    curve,
                    b,
                    other,
                    point,
                    Lambda(t, value)[point],
                    Lambda(t, other_value)[point],
                )
            ]
        )


@Theorem(
    ForAll(
        [x, v, omega, t0, x0, v0],
        Eq(
            solves_ivp(x, v, _zero_force, omega, t0, x0, v0),
            sho.solves_ivp(x, v, omega, t0, x0, v0),
        ),
    )
)
def zero_forcing_iff(l):
    """A zero force gives the homogeneous IVP."""
    l.fixes()
    l.unfold(solves_ivp, sho.solves_ivp)
    l.auto(by=[])


@Theorem(
    ForAll(
        [omega, t0, x0, v0, f, x, v, other_x, other_v],
        omega > 0,
        solves_ivp(x, v, f, omega, t0, x0, v0),
        solves_ivp(other_x, other_v, f, omega, t0, x0, v0),
        And(x == other_x, v == other_v),
    )
)
def forced_unique(l):
    """The difference of two responses to the same force is unforced."""
    omega, t0, x0, v0, f, x, v, other_x, other_v = l.fixes()
    l.intros()
    dx, dv = (
        linear_combination(_one, x, -_one, other_x),
        linear_combination(_one, v, -_one, other_v),
    )
    l.have(linear_combination(_one, f, -_one, f) == _zero_force)
    with l:
        l.ext()
        l.fix()
        l.auto(by=[])
    l.have(
        sho.solves_ivp(dx, dv, omega, t0, 0, 0),
        by=[
            superpose_solutions(
                _one, -_one, omega, t0, x0, v0, x0, v0, f, f, x, v, other_x, other_v
            ),
            zero_forcing_iff(dx, dv, omega, t0, 0, 0),
        ],
    )
    zero_x, zero_v = sho.oscillator_solution(omega, t0, RealVal(0), RealVal(0))
    l.have(
        sho.solves_ivp(zero_x, zero_v, omega, t0, 0, 0),
        by=[
            sho.sho_explicit_solution(omega, t0, 0, 0),
        ],
    )
    l.have(
        And(dx == zero_x, dv == zero_v),
        by=[sho.sho_unique(omega, t0, 0, 0, dx, dv, zero_x, zero_v)],
    )
    l.split()
    for delta in (dx, dv):
        l.ext()
        point = l.fix()
        l.have(delta[point] == 0, by=[])
        l.auto(by=[])


@Theorem(
    ForAll(
        [omega, t0, x0, v0, f],
        omega > 0,
        real.is_cont(f),
        Exists(
            [x, v],
            solves_ivp(x, v, f, omega, t0, x0, v0),
            ForAll(
                [other_x, other_v],
                solves_ivp(other_x, other_v, f, omega, t0, x0, v0),
                And(other_x == x, other_v == v),
            ),
            ForAll(
                t,
                t0 <= t,
                has_darboux_integral(
                    kernel_forcing(omega, f, t),
                    t0,
                    t,
                    x[t] - sho.oscillator_solution(omega, t0, x0, v0)[0][t],
                ),
            ),
        ),
    )
)
def forced_initial_value_problem(l):
    """Existence, uniqueness, and the sine-kernel formula for continuous forcing."""
    omega, t0, x0, v0, f = l.fixes()
    _, continuous = l.intros()
    (C, S), _ = l.obtain(
        l.specialize(_exists_forcing_primitives, omega, t0, f, continuous)
    )
    xh, vh = sho.oscillator_solution(omega, t0, x0, v0)
    xp, vp = _rotate_back(omega, *_basis(omega, t0), C, S)
    x, v = (
        linear_combination(_one, xh, _one, xp),
        linear_combination(_one, vh, _one, vp),
    )
    l.have(
        solves_ivp(xh, vh, _zero_force, omega, t0, x0, v0),
        by=[
            sho.sho_explicit_solution(omega, t0, x0, v0),
            zero_forcing_iff(xh, vh, omega, t0, x0, v0),
        ],
    )
    l.have(
        solves_ivp(xp, vp, f, omega, t0, 0, 0),
        by=[particular_solution(omega, t0, f, C, S)],
    )
    l.have(linear_combination(_one, _zero_force, _one, f) == f)
    with l:
        l.ext()
        l.fix()
        l.auto(by=[])
    l.have(
        solves_ivp(x, v, f, omega, t0, x0, v0),
        by=[
            superpose_solutions(
                _one, _one, omega, t0, x0, v0, 0, 0, _zero_force, f, xh, vh, xp, vp
            ),
        ],
    )
    l.exists(x, v)
    l.split()
    l.assumption()
    other_x, other_v = l.fixes()
    l.intro()
    l.auto(by=[forced_unique(omega, t0, x0, v0, f, other_x, other_v, x, v)])
    point = l.fix()
    l.intro()
    l.auto(by=[particular_solution_is_convolution(omega, t0, f, C, S, point)])


_unit_force = Lambda(t, RealVal(1))
_rest_position = Lambda(t, 1 - cos(t))
_rest_velocity = Lambda(t, sin(t))


@Theorem(
    ForAll(
        [x, v],
        Eq(
            solves_ivp(x, v, _unit_force, 1, 0, 0, 0),
            And(x == _rest_position, v == _rest_velocity),
        ),
    )
)
def constant_force_from_rest(l):
    """With a unit spring and constant unit force, the mass moves as 1 − cos(t)."""
    x, v = l.fixes()
    l.have(solves_ivp(_rest_position, _rest_velocity, _unit_force, 1, 0, 0, 0))
    with l:
        l.unfold(solves_ivp)
        l.split()
        l.auto(by=[cos_zero])
        l.auto(by=[sin_zero])
        point = l.fix()
        l.auto(
            by=[
                has_deriv_at_const(1, point),
                has_deriv_at_cos(point),
                has_deriv_at_sub(_unit_force, Lambda(t, cos(t)), point, 0, -sin(point)),
            ]
        )
        point = l.fix()
        l.auto(by=[has_deriv_at_sin(point)])
    l.auto(
        by=[
            forced_unique(1, 0, 0, 0, _unit_force, x, v, _rest_position, _rest_velocity)
        ]
    )


if __name__ == "__main__":
    print(forced_initial_value_problem)
    print(constant_force_from_rest)
