"""Solve the simple harmonic oscillator IVP and compare four uniqueness proofs.

Existence uses the sine and cosine solution. Three uniqueness proofs conserve
the energy of the difference, using the mean value theorem, the tagged-integral
FTC, or bisection. The fourth iterates the integral estimate for the difference.

Run with `python -m examples.ode.sho`.
"""

from kdrag import Struct, Theorem, define
from kdrag.contrib.analysis._int_recursion import int_recursion
from kdrag.contrib.analysis.compact import (
    extreme_value_theorem,
    is_compact,
    is_compact_icc,
)
from kdrag.contrib.analysis.cont import cont_on, cont_within_at_of_cont_at
from kdrag.contrib.analysis.deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_comp,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_id,
    has_deriv_at_linear_combination,
    has_deriv_at_scaled_shift,
    has_deriv_at_sq,
    has_deriv_at_sub,
    linear_combination,
    straddle_of_has_deriv_at,
)
from kdrag.contrib.analysis.ftc import (
    abs_increment_le_by_integrating,
    has_integral_sub_of_has_deriv_at,
)
from kdrag.contrib.analysis.integral import (
    has_integral,
    has_integral_unique,
)
from kdrag.contrib.analysis.mvt import constant_by_mvt
from kdrag.contrib.analysis.powerseries import (
    exists_abs_term_lt_of_summable,
    pownat_nonneg,
)
from kdrag.contrib.analysis.series import exists_has_sum_of_geometric_decay
from kdrag.contrib.analysis.taylor import (
    factorial,
    factorial_pos,
    factorial_succ,
    factorial_zero,
    has_deriv_at_taylor_weight,
    taylor_weight,
)
from kdrag.contrib.analysis.trig import (
    cos,
    cos_zero,
    has_deriv_at_cos,
    has_deriv_at_sin,
    sin,
    sin_zero,
)
from kdrag.smt import (
    And,
    Const,
    Consts,
    Exists,
    ForAll,
    If,
    Int,
    Lambda,
    Reals,
    RealVal,
    ToInt,
    ToReal,
)
from kdrag.theories import real
from kdrag.theories.int import induct_nat
from kdrag.theories.real import rset
from kdrag.theories.real import rseq


x, v, other_x, other_v = Consts("x v other_x other_v", real.RFun)
f, g = Consts("f g", real.RFun)
t, t0, x0, v0, omega = Reals("t t0 x0 v0 omega")
a, b, df, dg, lo, hi, margin = Reals("a b df dg lo hi margin")
n = Int("n")

solves_ivp = define(
    "sho.solves_ivp",
    [x, v, omega, t0, x0, v0],
    And(
        x[t0] == x0,
        v[t0] == v0,
        ForAll(t, has_deriv_at(x, v[t], t)),
        ForAll(t, has_deriv_at(v, -omega * omega * x[t], t)),
    ),
)


def oscillator_solution(omega, t0, x0, v0):
    """The position and velocity given by the initial data."""
    cosine = Lambda(t, cos(omega * (t - t0)))
    sine = Lambda(t, sin(omega * (t - t0)))
    return (
        linear_combination(x0, cosine, v0 / omega, sine),
        linear_combination(v0, cosine, -omega * x0, sine),
    )


@Theorem(
    ForAll(
        [omega, t0, x0, v0],
        omega > 0,
        solves_ivp(*oscillator_solution(omega, t0, x0, v0), omega, t0, x0, v0),
    )
)
def sho_explicit_solution(l):
    omega, t0, x0, v0 = l.fixes()
    l.intro()
    position, velocity = oscillator_solution(omega, t0, x0, v0)
    phase = Lambda(t, omega * (t - t0))
    cosine = Lambda(t, cos(phase[t]))
    sine = Lambda(t, sin(phase[t]))
    l.unfold(solves_ivp)
    l.split()
    l.auto(by=[sin_zero, cos_zero])
    l.auto(by=[sin_zero, cos_zero])

    for curve, a, b, rhs in (
        (position, x0, v0 / omega, velocity[t]),
        (velocity, v0, -omega * x0, -omega * omega * position[t]),
    ):
        point = l.fix()
        angle = phase[point]
        l.have(
            has_deriv_at(phase, omega, point),
            by=[has_deriv_at_scaled_shift(omega, t0, point)],
        )
        dcos, dsin = -sin(angle) * omega, cos(angle) * omega
        l.have(
            has_deriv_at(cosine, dcos, point),
            by=[
                has_deriv_at_cos(angle),
                has_deriv_at_comp(phase, Lambda(t, cos(t)), point, omega, -sin(angle)),
            ],
        )
        l.have(
            has_deriv_at(sine, dsin, point),
            by=[
                has_deriv_at_sin(angle),
                has_deriv_at_comp(phase, Lambda(t, sin(t)), point, omega, cos(angle)),
            ],
        )
        l.have(
            has_deriv_at(curve, a * dcos + b * dsin, point),
            by=[has_deriv_at_linear_combination(a, cosine, b, sine, point, dcos, dsin)],
        )
        l.have(a * dcos + b * dsin == Lambda(t, rhs)[point], by=[])
        l.auto()


# Three ways to turn a zero derivative into conservation of energy.
_constant_if_zero_derivative = ForAll(
    [f, lo, hi], ForAll(t, has_deriv_at(f, 0, t)), f[lo] == f[hi]
)


@Theorem(_constant_if_zero_derivative)
def _constant_by_ftc(l):
    f, first, second = l.fixes()
    l.intro()
    zero = Lambda(t, RealVal(0))
    l.cases(first <= second, second < first)
    for left, right in ((first, second), (second, first)):
        # The tagged-integral FTC proves both increments are the integral of zero.
        for primitive in (f, zero):
            l.have(ForAll(t, left <= t, t <= right, has_deriv_at(primitive, 0, t)))
            with l:
                point = l.fix()
                l.intros()
                l.auto(by=[] if primitive is f else [has_deriv_at_const(0, point)])
            l.have(
                has_integral(zero, left, right, primitive[right] - primitive[left]),
                by=[has_integral_sub_of_has_deriv_at(primitive, zero, left, right)],
            )
        l.auto(by=[has_integral_unique(zero, left, right, f[right] - f[left], 0)])


_Bracket = Struct("sho.Bracket", ("left", real.R), ("right", real.R))
bracket = Const("bracket", _Bracket)


def _slope_exceeds(f, lo, hi, margin):
    return f[hi] - f[lo] > margin * (hi - lo)


_mid = (bracket.left + bracket.right) / 2
_bisect = define(
    "sho.bisect",
    [f, margin, bracket],
    If(
        _slope_exceeds(f, bracket.left, _mid, margin),
        _Bracket.mk(bracket.left, _mid),
        _Bracket.mk(_mid, bracket.right),
    ),
)


_next = _bisect(f, margin, bracket)


@Theorem(
    ForAll(
        [f, margin, bracket],
        bracket.left < bracket.right,
        _slope_exceeds(f, bracket.left, bracket.right, margin),
        And(
            bracket.left <= _next.left,
            _next.left < _next.right,
            _next.right <= bracket.right,
            _next.right - _next.left == (bracket.right - bracket.left) / 2,
            _slope_exceeds(f, _next.left, _next.right, margin),
        ),
    )
)
def _bisect_step(l):
    f, margin, bracket = l.fixes()
    l.intros()
    l.auto(by=[_bisect.defn(f, margin, bracket)])


@Theorem(
    ForAll(
        [f, lo, hi, margin],
        lo < hi,
        ForAll(t, has_deriv_at(f, 0, t)),
        margin > 0,
        f[hi] - f[lo] <= margin * (hi - lo),
    )
)
def _bisect_positive_slope(l):
    f, lo, hi, margin = l.fixes()
    _, derivative, positive = l.intros()
    l.contra()
    step = Lambda([n, bracket], _bisect(f, margin, bracket))
    brackets, recurrence = l.obtain(
        l.specialize(int_recursion(_Bracket), step, _Bracket.mk(lo, hi))
    )
    initial, steps = l.andE(recurrence)
    l.specialize(initial, 0)
    left, right = Lambda(n, brackets[n].left), Lambda(n, brackets[n].right)
    i = rset.i
    intervals = Lambda(i, real.icc(left[i], right[i]))
    bounds = l.have(
        ForAll(
            n,
            n >= 0,
            And(
                left[n] < right[n],
                _slope_exceeds(f, left[n], right[n], margin),
                (right[n] - left[n]) * (ToReal(n) + 1) <= hi - lo,
            ),
        )
    )
    with l:
        k = l.fix()
        l.intro()
        l.induct(k, using=induct_nat)
        l.auto()
        j = l.fix()
        l.intros()
        l.specialize(steps, j)
        l.auto(by=[_bisect_step(f, margin, brackets[j])])
        l.assumption()
    nested = l.have(rset.nested(intervals))
    with l:
        l.unfold(rset.nested)
        j = l.fix()
        l.intro()
        l.specialize(steps, j)
        l.specialize(bounds, j)
        l.auto(
            by=[
                _bisect_step(f, margin, brackets[j]),
                rset.icc_subset_icc_iff(left[j + 1], right[j + 1], left[j], right[j]),
            ]
        )
    nonempty = l.have(ForAll(n, n >= 0, left[n] <= right[n]), by=[])
    center, _ = l.obtain(
        l.specialize(rset.nonempty_iinter_icc_of_nested, left, right, nested, nonempty)
    )
    derivative_at_center = l.specialize(derivative, center)
    delta, close = l.obtain(
        l.specialize(
            straddle_of_has_deriv_at,
            f,
            0,
            center,
            margin,
            derivative_at_center,
            positive,
        )
    )
    _, close = l.andE(close)
    index, _ = l.obtain(
        l.have(
            Exists(n, hi - lo < delta * ToReal(n)), by=[real.archimedes(delta, hi - lo)]
        )
    )
    l.have(index >= 0, by=[])
    l.specialize(bounds, index)
    lower, upper = left[index], right[index]
    l.have(
        And(lower <= center, center <= upper),
        by=[real.iinter.defn(intervals), real.icc.defn(lower, upper)],
    )
    l.have(upper - lower < delta, by=[])
    l.specialize(close, lower, upper)
    l.auto(by=[real.abs.defn(f[upper] - f[lower])])


@Theorem(_constant_if_zero_derivative)
def _constant_by_bisection(l):
    f, first, second = l.fixes()
    l.intro()
    l.cases(first == second, first < second, second < first)
    l.auto()
    for lo, hi in ((first, second), (second, first)):
        l.cases(f[lo] == f[hi], f[lo] < f[hi], f[hi] < f[lo])
        l.auto()
        for sign in (1, -1):
            tilted = Lambda(t, sign * f[t])
            margin = (tilted[hi] - tilted[lo]) / (2 * (hi - lo))
            l.have(ForAll(t, has_deriv_at(tilted, 0, t)))
            with l:
                point = l.fix()
                l.auto(by=[has_deriv_at_const_mul(sign, f, point, 0)])
            l.auto(by=[_bisect_positive_slope(tilted, lo, hi, margin)])


def _difference_equations(u, w, omega):
    return And(
        ForAll(t, has_deriv_at(u, omega * w[t], t)),
        ForAll(t, has_deriv_at(w, -omega * u[t], t)),
    )


def _difference(x, v, other_x, other_v, omega):
    return Lambda(t, x[t] - other_x[t]), Lambda(t, (1 / omega) * (v[t] - other_v[t]))


_uniqueness = ForAll(
    [omega, t0, x0, v0, x, v, other_x, other_v],
    omega > 0,
    solves_ivp(x, v, omega, t0, x0, v0),
    solves_ivp(other_x, other_v, omega, t0, x0, v0),
    And(x == other_x, v == other_v),
)


def _start_uniqueness(l):
    omega, t0, x0, v0, x, v, other_x, other_v = l.fixes()
    l.unfold(solves_ivp)
    _, solution, other = l.intros()
    _, _, dx, dv = l.andE(solution)
    _, _, other_dx, other_dv = l.andE(other)

    # Scale the velocity difference so both equations have coefficient omega.
    u, w = _difference(x, v, other_x, other_v, omega)
    l.have(And(u[t0] == 0, w[t0] == 0), by=[])
    l.have(_difference_equations(u, w, omega))
    with l:
        l.split()
        point = l.fix()
        l.specialize(dx, point)
        l.specialize(other_dx, point)
        l.auto(by=[has_deriv_at_sub(x, other_x, point, v[point], other_v[point])])
        point = l.fix()
        l.specialize(dv, point)
        l.specialize(other_dv, point)
        velocity = Lambda(t, v[t] - other_v[t])
        stiffness = omega * omega
        derivative = -stiffness * u[point]
        difference_derivative = l.have(
            has_deriv_at(velocity, derivative, point),
            by=[
                has_deriv_at_sub(
                    v,
                    other_v,
                    point,
                    -stiffness * x[point],
                    -stiffness * other_x[point],
                )
            ],
        )
        l.specialize(
            has_deriv_at_const_mul,
            1 / omega,
            velocity,
            point,
            derivative,
            difference_derivative,
        )
        l.have((1 / omega) * derivative == -omega * u[point], by=[])
        l.auto(by=[])
    return omega, t0, u, w


def _energy(u, w):
    return Lambda(t, u[t] * u[t] + w[t] * w[t])


@Theorem(
    ForAll(
        [f, g, omega],
        _difference_equations(f, g, omega),
        ForAll(t, has_deriv_at(_energy(f, g), 0, t)),
    )
)
def _energy_derivative(l):
    u, w, omega = l.fixes()
    dx, dv = l.andE(l.intro())
    square = Lambda(t, t * t)
    point = l.fix()
    derivatives = []
    for curve, equation, derivative in (
        (u, dx, omega * w[point]),
        (w, dv, -omega * u[point]),
    ):
        l.specialize(equation, point)
        squared = Lambda(t, square[curve[t]])
        d_squared = 2 * curve[point] * derivative
        l.have(
            has_deriv_at(squared, d_squared, point),
            by=[
                has_deriv_at_sq(curve[point]),
                has_deriv_at_comp(curve, square, point, derivative, 2 * curve[point]),
            ],
        )
        derivatives.append((squared, d_squared))
    (u_squared, du_squared), (w_squared, dw_squared) = derivatives
    l.auto(by=[has_deriv_at_add(u_squared, w_squared, point, du_squared, dw_squared)])


_zero_difference = ForAll(
    [f, g, omega, t0, t],
    _difference_equations(f, g, omega),
    f[t0] == 0,
    g[t0] == 0,
    And(f[t] == 0, g[t] == 0),
)


def _zero_from_energy(l, constant):
    u, w, omega, t0, point = l.fixes()
    equations, _, _ = l.intros()
    energy = _energy(u, w)
    derivative = l.specialize(_energy_derivative, u, w, omega, equations)
    # This conserved sum of squares starts at zero.
    l.specialize(constant, energy, t0, point, derivative)
    l.auto(by=[])


@Theorem(_zero_difference)
def _zero_by_mvt(l):
    _zero_from_energy(l, constant_by_mvt)


@Theorem(_zero_difference)
def _zero_by_ftc(l):
    _zero_from_energy(l, _constant_by_ftc)


@Theorem(_zero_difference)
def _zero_by_bisection(l):
    _zero_from_energy(l, _constant_by_bisection)


def _prove_uniqueness(l, zero_difference):
    omega, t0, u, w = _start_uniqueness(l)
    l.split()
    for _ in range(2):
        l.ext()
        point = l.fix()
        l.have(
            And(u[point] == 0, w[point] == 0),
            by=[zero_difference(u, w, omega, t0, point)],
        )
        l.auto(by=[])


@Theorem(_uniqueness)
def sho_unique(l):
    """Conserve the energy of the difference by the mean value theorem."""
    _prove_uniqueness(l, _zero_by_mvt)


@Theorem(_uniqueness)
def sho_unique_by_ftc(l):
    """Conserve the energy of the difference by the tagged-integral FTC."""
    _prove_uniqueness(l, _zero_by_ftc)


@Theorem(_uniqueness)
def sho_unique_by_bisection(l):
    """Conserve the energy of the difference by bisecting a nonzero secant."""
    _prove_uniqueness(l, _zero_by_bisection)


# The factorial estimate for the fourth proof.
bound, rate, z, eps = Reals("bound rate z eps")


def _factorial_term(bound, z, index):
    return bound * taylor_weight(index, z)


@Theorem(
    ForAll(
        [bound, z, eps],
        bound >= 0,
        z >= 0,
        eps > 0,
        Exists(n, n >= 0, _factorial_term(bound, z, n) < eps),
    )
)
def _factorial_bound_gets_small(l):
    bound, z, eps = l.fixes()
    _, _, positive = l.intros()
    terms = Lambda(n, _factorial_term(bound, z, n))
    half = RealVal("1/2")
    start = ToInt(2 * z) + 1
    l.have(ForAll(n, n >= start, real.abs(terms[n + 1]) <= half * real.abs(terms[n])))
    with l:
        k = l.fix()
        l.intro()
        l.have(And(k >= 0, 2 * z <= ToReal(k + 1)), by=[])
        l.have(
            terms[k + 1] * ToReal(k + 1) == z * terms[k],
            by=[
                factorial_succ(k),
                factorial_pos(k),
                real.pownat_succ(z, k),
            ],
        )
        l.have(
            And(terms[k] >= 0, terms[k + 1] >= 0),
            by=[
                factorial_pos(k),
                factorial_pos(k + 1),
                pownat_nonneg(z, k),
                pownat_nonneg(z, k + 1),
            ],
        )
        l.auto(by=[real.abs.defn(terms[k]), real.abs.defn(terms[k + 1])])
    summable = l.have(
        rseq.is_summable(terms),
        by=[
            exists_has_sum_of_geometric_decay(terms, half, start),
            rseq.is_summable.defn(terms),
        ],
    )
    cutoff, close = l.obtain(
        l.specialize(exists_abs_term_lt_of_summable, terms, eps, summable, positive)
    )
    k = If(cutoff < 0, 0, cutoff)
    l.specialize(close, k)
    l.exists(k)
    l.auto(by=[real.abs.defn(terms[k])])


@Theorem(
    ForAll(
        [bound, rate, lo, n, t],
        n >= 0,
        has_deriv_at(
            Lambda(z, _factorial_term(bound, rate * (z - lo), n + 1)),
            rate * _factorial_term(bound, rate * (t - lo), n),
            t,
        ),
    )
)
def _factorial_term_derivative(l):
    bound, rate, start, index, point = l.fixes()
    l.intro()
    time = Lambda(t, rate * (t - start))
    weight = Lambda(t, taylor_weight(index + 1, t))
    composed = Lambda(t, weight[time[t]])
    value = taylor_weight(index, rate * (point - start))
    l.have(
        has_deriv_at(time, rate, point),
        by=[has_deriv_at_scaled_shift(rate, start, point)],
    )
    l.have(
        has_deriv_at(composed, value * rate, point),
        by=[
            has_deriv_at_taylor_weight(index, rate * (point - start)),
            has_deriv_at_comp(time, weight, point, rate, value),
        ],
    )
    l.auto(by=[has_deriv_at_const_mul(bound, composed, point, value * rate)])


@Theorem(
    ForAll(
        [f, g, lo, hi],
        lo <= hi,
        ForAll(t, has_deriv_at(f, g[t], t)),
        Exists(bound, bound >= 0, ForAll(t, lo <= t, t <= hi, real.abs(f[t]) <= bound)),
    )
)
def _bound_on_interval(l):
    f, g, lo, hi = l.fixes()
    _, derivatives = l.intros()
    interval = real.icc(lo, hi)
    l.have(cont_on(f, interval))
    with l:
        l.unfold(cont_on)
        point = l.fix()
        l.intro()
        l.specialize(derivatives, point)
        l.auto(
            by=[
                cont_at_of_has_deriv_at(f, point, g[point]),
                cont_within_at_of_cont_at(f, interval, point),
            ]
        )
    l.have(Exists(t, interval[t]), by=[real.icc.defn(lo, hi)])
    l.have(is_compact(interval), by=[is_compact_icc(lo, hi)])
    extremes = l.have(
        Exists(
            [a, b],
            interval[a],
            interval[b],
            ForAll(t, interval[t], And(f[a] <= f[t], f[t] <= f[b])),
        ),
        by=[extreme_value_theorem(f, interval)],
    )
    (low, high), extremes = l.obtain(extremes)
    _, _, between = l.andE(extremes)
    l.exists(real.abs(f[low]) + real.abs(f[high]))
    l.split()
    l.auto(by=[real.abs_pos(f[low]), real.abs_pos(f[high])])
    point = l.fix()
    l.intros()
    l.specialize(between, point)
    l.auto(
        by=[
            real.icc.defn(lo, hi),
            real.abs.defn(f[low]),
            real.abs.defn(f[high]),
            real.abs.defn(f[point]),
        ]
    )


def _factorial_estimate(f, g, rate, lo, bound, index, point):
    majorant = _factorial_term(bound, real.abs(rate) * (point - lo), index)
    return And(real.abs(f[point]) <= majorant, real.abs(g[point]) <= majorant)


@Theorem(
    ForAll(
        [f, g, rate, lo, hi, bound, n, t],
        n >= 0,
        lo <= t,
        t <= hi,
        _difference_equations(f, g, rate),
        f[lo] == 0,
        g[lo] == 0,
        ForAll(z, lo <= z, z <= hi, _factorial_estimate(f, g, rate, lo, bound, n, z)),
        _factorial_estimate(f, g, rate, lo, bound, n + 1, t),
    )
)
def _integrate_factorial_estimate(l):
    f, g, rate, lo, hi, bound, index, point = l.fixes()
    _, _, _, system, _, _, previous = l.intros()
    df, dg = l.andE(system)
    speed = real.abs(rate)
    majorant = Lambda(t, _factorial_term(bound, speed * (t - lo), index + 1))
    integrand = Lambda(t, speed * _factorial_term(bound, speed * (t - lo), index))
    l.have(majorant[lo] == 0, by=[real.pownat_succ(0, index), factorial_pos(index + 1)])
    l.have(ForAll(t, lo <= t, t <= point, has_deriv_at(majorant, integrand[t], t)))
    with l:
        s = l.fix()
        l.intros()
        l.auto(by=[_factorial_term_derivative(bound, speed, lo, index, s)])
    l.split()
    for curve, factor, other, derivative in ((f, rate, g, df), (g, -rate, f, dg)):
        velocity = Lambda(t, factor * other[t])
        l.have(ForAll(t, lo <= t, t <= point, has_deriv_at(curve, velocity[t], t)))
        with l:
            s = l.fix()
            l.intros()
            l.specialize(derivative, s)
            l.auto(by=[])
        l.have(ForAll(t, lo <= t, t <= point, real.abs(velocity[t]) <= integrand[t]))
        with l:
            s = l.fix()
            l.intros()
            l.specialize(previous, s)
            l.auto(
                by=[
                    real.abs_mul(factor, other[s]),
                    real.abs_neg(rate),
                    real.abs_pos(rate),
                ]
            )
        l.auto(
            by=[
                abs_increment_le_by_integrating(
                    curve, majorant, velocity, integrand, lo, point
                )
            ]
        )


@Theorem(
    ForAll(
        [f, g, rate, lo, hi],
        lo <= hi,
        _difference_equations(f, g, rate),
        f[lo] == 0,
        g[lo] == 0,
        And(f[hi] == 0, g[hi] == 0),
    )
)
def _zero_by_integrating_forward(l):
    f, g, rate, lo, hi = l.fixes()
    ordered, _, _, _ = l.intros()
    speed = real.abs(rate)
    derivative_f, derivative_g = Lambda(t, rate * g[t]), Lambda(t, -rate * f[t])
    df = l.have(ForAll(t, has_deriv_at(f, derivative_f[t], t)), by=[])
    dg = l.have(ForAll(t, has_deriv_at(g, derivative_g[t], t)), by=[])
    bound_f, bounds_f = l.obtain(
        l.specialize(_bound_on_interval, f, derivative_f, lo, hi, ordered, df)
    )
    bound_g, bounds_g = l.obtain(
        l.specialize(_bound_on_interval, g, derivative_g, lo, hi, ordered, dg)
    )
    bound = bound_f + bound_g
    l.have(bound >= 0, by=[])
    time = Lambda(t, speed * (t - lo))

    # Integrate the nth pointwise estimate to obtain the (n+1)st estimate.
    estimates = l.have(
        ForAll(
            n,
            n >= 0,
            ForAll(
                z,
                lo <= z,
                z <= hi,
                _factorial_estimate(f, g, rate, lo, bound, n, z),
            ),
        )
    )
    with l:
        index = l.fix()
        l.intro()
        l.induct(index, using=induct_nat)
        point = l.fix()
        l.intros()
        _, hf = l.andE(bounds_f)
        _, hg = l.andE(bounds_g)
        l.specialize(hf, point)
        l.specialize(hg, point)
        l.auto(by=[real.pownat_zero(speed * (point - lo)), factorial_zero])
        k = l.fix()
        _, previous = l.intros()
        point = l.fix()
        l.intros()
        l.auto(by=[_integrate_factorial_estimate(f, g, rate, lo, hi, bound, k, point)])
        l.assumption()

    l.split()
    for curve in (f, g):
        l.contra()
        l.have(time[hi] >= 0, by=[real.abs_pos(rate)])
        gap = real.abs(curve[hi])
        l.have(gap > 0, by=[real.abs.defn(curve[hi])])
        small, _ = l.obtain(
            l.have(
                Exists(n, n >= 0, _factorial_term(bound, time[hi], n) < gap),
                by=[_factorial_bound_gets_small(bound, time[hi], gap)],
            )
        )
        nonnegative = l.have(small >= 0, by=[])
        at_index = l.specialize(estimates, small, nonnegative, keep=True)
        l.specialize(at_index, hi)
        l.auto()


@Theorem(_zero_difference)
def _zero_by_integral_estimate(l):
    u, w, omega, t0, point = l.fixes()
    equations, u0, w0 = l.intros()
    l.cases(t0 <= point, point < t0)
    ordered = l.have(t0 <= point, by=[])
    l.specialize(
        _zero_by_integrating_forward, u, w, omega, t0, point, ordered, equations, u0, w0
    )
    l.assumption()

    dx, dw = l.andE(equations)
    # Time reversal changes the sign of the rate and reduces past times to the forward case.
    reflected_u, reflected_w = Lambda(t, u[-t]), Lambda(t, w[-t])
    reflected = l.have(_difference_equations(reflected_u, reflected_w, -omega))
    with l:
        l.split()
        for curve, derivative, value in (
            (u, dx, omega * w[-t]),
            (w, dw, -omega * u[-t]),
        ):
            s = l.fix()
            l.specialize(derivative, -s)
            l.have(
                has_deriv_at(Lambda(t, -t), -1, s),
                by=[
                    has_deriv_at_id(s),
                    has_deriv_at_const_mul(-1, Lambda(t, t), s, 1),
                ],
            )
            l.auto(
                by=[has_deriv_at_comp(Lambda(t, -t), curve, s, -1, Lambda(t, value)[s])]
            )
    ordered = l.have(-t0 <= -point, by=[])
    u0 = l.have(reflected_u[-t0] == 0, by=[])
    w0 = l.have(reflected_w[-t0] == 0, by=[])
    l.specialize(
        _zero_by_integrating_forward,
        reflected_u,
        reflected_w,
        -omega,
        -t0,
        -point,
        ordered,
        reflected,
        u0,
        w0,
    )
    l.auto(by=[])


@Theorem(_uniqueness)
def sho_unique_by_integral_estimate(l):
    """Iterate the integral estimate to get factorial decay on any finite interval."""
    _prove_uniqueness(l, _zero_by_integral_estimate)


@Theorem(
    ForAll(
        [omega, t0, x0, v0],
        omega > 0,
        Exists(
            [x, v],
            solves_ivp(x, v, omega, t0, x0, v0),
            ForAll(
                [other_x, other_v],
                solves_ivp(other_x, other_v, omega, t0, x0, v0),
                And(other_x == x, other_v == v),
            ),
        ),
    )
)
def sho_initial_value_problem(l):
    """The harmonic oscillator has a unique global solution for any initial data."""
    omega, t0, x0, v0 = l.fixes()
    l.intro()
    x, v = oscillator_solution(omega, t0, x0, v0)
    l.have(
        solves_ivp(x, v, omega, t0, x0, v0),
        by=[sho_explicit_solution(omega, t0, x0, v0)],
    )
    l.exists(x, v)
    l.split()
    l.assumption()
    other_x, other_v = l.fixes()
    l.intro()
    l.auto(by=[sho_unique(omega, t0, x0, v0, other_x, other_v, x, v)])


if __name__ == "__main__":
    print(sho_initial_value_problem)
    for proof in (
        sho_unique,
        sho_unique_by_ftc,
        sho_unique_by_bisection,
        sho_unique_by_integral_estimate,
    ):
        print(f"Checked {proof.__name__}")
