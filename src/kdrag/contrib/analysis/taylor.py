"""Taylor coefficients and Taylor polynomials for real functions."""

from typing import cast

import kdrag as kd
from kdrag import Theorem, define, define_const, prove
from kdrag.smt import (
    ArrayRef,
    ArraySort,
    Const,
    Consts,
    Exists,
    ForAll,
    IntSort,
    IntVal,
    Ints,
    Lambda,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq
from kdrag.theories.real.cont import (
    has_lim_at_add,
    has_lim_at_mul,
    has_lim_at_of_cont_at,
)

from ._int_recursion import int_recursion
from .cont import cont_on, cont_within_at_of_cont_at, has_lim_at_congr, has_lim_at_const
from .deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_comp,
    has_deriv_at_const,
    has_deriv_at_const_mul,
    has_deriv_at_id,
    has_deriv_at_sub,
    has_deriv_at_unique,
    quot,
)
from .mvt import rolle
from .power_series_derivative import (
    deriv_coefficients,
    has_deriv_at_pownat_succ,
    power_series_iterated_derivatives,
)
from .powerseries import power_series_at, power_series_sum

n, k, j = Ints("n k j")
x, y, c, R, v = Reals("x y c R v")
a = rseq.a
C = Const("C", ArraySort(IntSort(), rseq.RSeq))
D = Const("D", ArraySort(IntSort(), real.RFun))

_factorial_exists = int_recursion(real.R)(Lambda([n, v], ToReal(n + 1) * v), RealVal(1))
(_factorial,), _factorial_choice = kd.kernel.obtain(_factorial_exists.thm)
factorial = cast(ArrayRef, define_const("analysis.factorial", _factorial))
_factorial_facts = kd.kernel.modus(_factorial_choice, _factorial_exists)
_factorial_recurrence = prove(
    ForAll(n, n <= 0, factorial[n] == 1),
    by=[factorial.defn, _factorial_facts],
)
factorial_zero = _factorial_recurrence(IntVal(0))


@Theorem(ForAll(n, n >= 0, factorial[n + 1] == ToReal(n + 1) * factorial[n]))
def factorial_succ(l):
    l.fix()
    l.intro()
    l.auto(by=[factorial.defn, _factorial_facts])


@Theorem(ForAll(n, n >= 0, factorial[n] > 0))
def factorial_pos(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[factorial_zero])
    j = l.fix()
    l.intros()
    l.auto(by=[factorial_succ(j)])


@Theorem(ForAll(n, n > 0, real.pownat(0, n) == 0))
def pownat_zero_base(l):
    n = l.fix()
    l.intro()
    l.auto(by=[real.pownat_succ(0, n - 1)])


@Theorem(
    ForAll([a, n], n >= 0, rseq.cumsum(power_series_at(a, RealVal(0)))[n + 1] == a[0])
)
def _power_series_partial_sum_at_zero(l):
    a, n = l.fixes()
    l.intro()
    terms = power_series_at(a, RealVal(0))
    l.induct(n, using=int_.induct_nat)
    l.auto(
        by=[
            rseq.cumsum.defn(terms),
            rseq.cumsum_succ(terms, 0),
            real.pownat_zero(0),
        ]
    )
    j = l.fix()
    l.intros()
    l.auto(by=[rseq.cumsum_succ(terms, j + 1), pownat_zero_base(j + 1)])


@Theorem(ForAll(a, power_series_sum(a)[0] == a[0]))
def power_series_sum_zero(l):
    a = l.fix()
    sums = rseq.cumsum(power_series_at(a, RealVal(0)))
    l.have(rseq.has_lim(sums, a[0]))
    with l:
        l.unfold(rseq.has_lim)
        l.fix()
        l.intro()
        l.exists(IntVal(0))
        j = l.fix()
        l.intro()
        l.auto(by=[_power_series_partial_sum_at_zero(a, j - 1), real.abs.defn(0)])
    l.have(rseq.is_conv(sums), by=[rseq.is_conv.defn(sums)])
    l.auto(
        by=[
            power_series_sum.defn(a),
            rseq.lim_defn.forall([rseq.A])(sums),
            rseq.lim_unique(sums, rseq.lim(sums), a[0]),
        ]
    )


def derivative_coefficients_recursion(C):
    return ForAll(n, n >= 0, C[n + 1] == deriv_coefficients(C[n]))


@Theorem(
    ForAll(
        [a, C],
        C[0] == a,
        derivative_coefficients_recursion(C),
        ForAll(
            k,
            k >= 0,
            ForAll(n, n >= 0, factorial[n] * C[k][n] == factorial[n + k] * a[n + k]),
        ),
    )
)
def factorial_mul_iterated_coefficients(l):
    a, C = l.fixes()
    _, step = l.intros()
    order = l.fix()
    l.intro()
    l.induct(order, using=int_.induct_nat)
    with l:
        l.fix()
        l.intro()
        l.auto()
    j = l.fix()
    nonnegative, earlier = l.intros()
    index = l.fix()
    l.intro()
    l.specialize(step, j, nonnegative)
    l.specialize(earlier, index + 1)
    l.auto(by=[factorial_succ(index), deriv_coefficients.defn(C[j])])


taylor_coefficients = define(
    "analysis.taylor_coefficients",
    [D, c],
    Lambda(n, D[n][c] / factorial[n]),
)


@Theorem(
    ForAll(
        [a, R],
        ForAll(x, real.abs(x) < R, rseq.is_summable(power_series_at(a, x))),
        Exists(
            D,
            D[0] == power_series_sum(a),
            ForAll([k, x], k >= 0, real.abs(x) < R, has_deriv_at(D[k], D[k + 1][x], x)),
            ForAll(n, n >= 0, a[n] == taylor_coefficients(D, RealVal(0))[n]),
        ),
    )
)
def taylor_formula(l):
    """Abbott 6.6.2. The power-series coefficients are the Taylor coefficients."""
    a, R = l.fixes()
    converges = l.intro()
    C, facts = l.obtain(
        l.specialize(power_series_iterated_derivatives, a, R, converges)
    )
    base, next_coefficients, _, derivatives = l.andE(facts)
    tower = Lambda(k, power_series_sum(C[k]))
    l.exists(tower)
    l.split()
    l.beta()
    l.auto()
    with l:
        j, point = l.fixes()
        l.intros()
        l.specialize(derivatives, j, point)
        l.beta()
        l.auto()
    j = l.fix()
    nonnegative = l.intro()
    # Only the constant term survives evaluation at the center.
    fact = l.specialize(
        factorial_mul_iterated_coefficients, a, C, base, next_coefficients
    )
    at_order = l.specialize(fact, j, nonnegative)
    l.specialize(at_order, 0)
    l.unfold(taylor_coefficients)
    l.beta()
    l.auto(by=[factorial_zero, factorial_pos(j), power_series_sum_zero(C[j])])


f, g = Consts("f g", real.RFun)
p, u, w, z, df, dg = Reals("p u w z df dg")
A = real.A


@Theorem(
    ForAll(
        [u, v, w, z, x, y],
        x != y,
        ((u - v) / (x - y)) * w + v * ((w - z) / (x - y)) == (u * w - v * z) / (x - y),
    )
)
def _quotient_mul_algebra(l):
    l.fixes()
    l.intro()
    l.auto()


@Theorem(
    ForAll(
        [f, g, p, df, dg],
        has_deriv_at(f, df, p),
        has_deriv_at(g, dg, p),
        has_deriv_at(f * g, df * g[p] + f[p] * dg, p),
    )
)
def has_deriv_at_mul(l):
    f, g, p, df, dg = l.fixes()
    l.unfold(has_deriv_at)
    l.intros()
    qf, qg = quot(f, p), quot(g, p)
    const = Lambda(x, f[p])
    left, right = qf * g, const * qg
    total = df * g[p] + f[p] * dg

    l.have(ForAll(x, x != p, (left + right)[x] == quot(f * g, p)[x]))
    with l:
        t = l.fix()
        l.intro()
        l.have(
            (left + right)[t] == qf[t] * g[t] + f[p] * qg[t],
            by=[real.fmul.defn(qf, g), real.fmul.defn(const, qg)],
        )
        l.have(
            quot(f * g, p)[t] == (f[t] * g[t] - f[p] * g[p]) / (t - p),
            by=[real.fmul.defn(f, g)],
        )
        l.auto(by=[_quotient_mul_algebra(f[t], f[p], g[t], g[p], t, p)])

    l.have(has_deriv_at(g, dg, p), by=[has_deriv_at.defn(g, dg, p)])
    l.have(real.cont_at(g, p), by=[cont_at_of_has_deriv_at(g, p, dg)])
    l.have(
        real.has_lim_at(left, p, df * g[p]),
        by=[has_lim_at_of_cont_at(g, p), has_lim_at_mul(qf, g, p, df, g[p])],
    )
    l.have(
        real.has_lim_at(right, p, f[p] * dg),
        by=[has_lim_at_const(f[p], p), has_lim_at_mul(const, qg, p, f[p], dg)],
    )
    l.auto(
        by=[
            has_lim_at_add(left, right, p, df * g[p], f[p] * dg),
            has_lim_at_congr(left + right, quot(f * g, p), p, total),
        ]
    )


taylor_polynomial = define(
    "analysis.taylor_polynomial",
    [D, c, n, x],
    rseq.cumsum(power_series_at(taylor_coefficients(D, c), x - c))[n + 1],
)


def taylor_weight(n, h):
    return real.pownat(h, n) / factorial[n]


@Theorem(ForAll(x, taylor_weight(IntVal(0), x) == 1))
def _taylor_weight_zero(l):
    x = l.fix()
    l.auto(by=[factorial_zero, real.pownat_zero(x)])


@Theorem(
    ForAll(
        [f, g, p, df, dg],
        f == g,
        df == dg,
        has_deriv_at(g, dg, p),
        has_deriv_at(f, df, p),
    )
)
def _has_deriv_at_of_eq(l):
    l.fixes()
    l.intros()
    l.auto()


@Theorem(
    ForAll(
        [x, n],
        n >= 0,
        -(x / factorial[n]) == (1 / factorial[n + 1]) * -(ToReal(n + 1) * x),
    )
)
def _neg_div_factorial_succ(l):
    """Cancel the successor factor independently of derivative hypotheses."""
    x, n = l.fixes()
    l.intro()
    l.auto(by=[factorial_succ(n), factorial_pos(n), factorial_pos(n + 1)])


@Theorem(
    ForAll(
        [x, p, n],
        n >= 0,
        has_deriv_at(
            Lambda(y, taylor_weight(n + 1, x - y)),
            -taylor_weight(n, x - p),
            p,
        ),
    )
)
def _has_deriv_at_taylor_weight(l):
    x, p, n = l.fixes()
    l.intro()
    displacement = Lambda(y, x - y)
    power = Lambda(y, real.pownat(y, n + 1))
    derivative = ToReal(n + 1) * real.pownat(x - p, n)
    scale = 1 / factorial[n + 1]
    l.have(
        has_deriv_at(displacement, -1, p),
        by=[
            has_deriv_at_const(x, p),
            has_deriv_at_id(p),
            has_deriv_at_sub(Lambda(y, x), Lambda(y, y), p, 0, 1),
        ],
    )
    composed = Lambda(y, power[displacement[y]])
    composed_derivative = l.have(
        has_deriv_at(composed, -derivative, p),
        by=[
            has_deriv_at_pownat_succ(n, x - p),
            has_deriv_at_comp(displacement, power, p, -1, derivative),
        ],
    )
    scaled = l.specialize(
        has_deriv_at_const_mul, scale, composed, p, -derivative, composed_derivative
    )
    goal = Lambda(y, taylor_weight(n + 1, x - y))
    scaled_function = scaled.arg(0)
    same_function = l.have(goal == scaled_function)
    with l:
        l.ext()
        l.fix()
        l.auto(by=[factorial_pos(n + 1)])
    value = -taylor_weight(n, x - p)
    same_value = l.have(
        value == scale * -derivative,
        by=[_neg_div_factorial_succ(real.pownat(x - p, n), n)],
    )
    l.specialize(
        _has_deriv_at_of_eq,
        goal,
        scaled_function,
        p,
        value,
        scale * -derivative,
        same_function,
        same_value,
        scaled,
    )
    l.assumption()


@Theorem(ForAll([D, c, x], taylor_polynomial(D, c, 0, x) == D[0][c]))
def taylor_polynomial_zero(l):
    D, c, x = l.fixes()
    coeff = taylor_coefficients(D, c)
    terms = power_series_at(coeff, x - c)
    l.have(rseq.cumsum(terms)[0] == 0, by=[rseq.cumsum.defn(terms)])
    l.have(coeff[0] == D[0][c], by=[taylor_coefficients.defn(D, c), factorial_zero])
    l.unfold(taylor_polynomial)
    l.rw(rseq.cumsum_succ(terms, 0))
    l.beta()
    l.auto(by=[real.pownat_zero(x - c)])


@Theorem(
    ForAll(
        [D, c, n, x],
        n >= 0,
        taylor_polynomial(D, c, n + 1, x)
        == taylor_polynomial(D, c, n, x) + D[n + 1][c] * taylor_weight(n + 1, x - c),
    )
)
def taylor_polynomial_succ(l):
    D, c, n, x = l.fixes()
    l.intro()
    l.unfold(taylor_polynomial)
    l.auto(
        by=[
            rseq.cumsum_succ(power_series_at(taylor_coefficients(D, c), x - c), n + 1),
            taylor_coefficients.defn(D, c),
            factorial_pos(n + 1),
        ]
    )


has_derivatives_through = define(
    "analysis.has_derivatives_through",
    [D, A, n],
    ForAll([k, y], k >= 0, k < n, A[y], has_deriv_at(D[k], D[k + 1][y], y)),
)


@Theorem(
    ForAll(
        [D, A, n, k, p],
        has_derivatives_through(D, A, n),
        k >= 0,
        k < n,
        A[p],
        has_deriv_at(D[k], D[k + 1][p], p),
    )
)
def has_deriv_at_of_has_derivatives_through(l):
    D, A, n, k, p = l.fixes()
    l.unfold(has_derivatives_through)
    derivatives, *_ = l.intros()
    l.specialize(derivatives, k, p)
    l.auto()


@Theorem(
    ForAll(
        [D, A, n],
        has_derivatives_through(D, A, n + 1),
        has_derivatives_through(D, A, n),
    )
)
def _has_derivatives_through_pred(l):
    D, A, n = l.fixes()
    l.unfold(has_derivatives_through)
    derivatives = l.intro()
    k, p = l.fixes()
    l.intros()
    l.specialize(derivatives, k, p)
    l.auto()


def _moving_polynomial(D, n, target):
    return Lambda(y, taylor_polynomial(D, y, n, target))


@Theorem(
    ForAll(
        [D, A, x, p, n],
        n >= 0,
        A[p],
        has_derivatives_through(D, A, n + 1),
        has_deriv_at(
            _moving_polynomial(D, n, x), D[n + 1][p] * taylor_weight(n, x - p), p
        ),
    )
)
def has_deriv_at_moving_taylor_polynomial(l):
    D, A, x, p, n = l.fixes()
    l.intro()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        l.intro()
        l.have(_moving_polynomial(D, IntVal(0), x) == D[0])
        with l:
            l.ext()
            t = l.fix()
            l.auto(by=[taylor_polynomial_zero(D, t, x)])
        l.auto(
            by=[
                _taylor_weight_zero(x - p),
                has_deriv_at_of_has_derivatives_through(D, A, 1, 0, p),
            ]
        )
    with l:
        k = l.fix()
        _, previous, tower = l.intros()
        previous_tower = l.have(
            has_derivatives_through(D, A, k + 1),
            by=[_has_derivatives_through_pred(D, A, k + 1)],
        )
        previous = l.specialize(previous, previous_tower)
        prior = _moving_polynomial(D, k, x)
        coeff = D[k + 1]
        weight = Lambda(y, taylor_weight(k + 1, x - y))
        prior_slope = coeff[p] * taylor_weight(k, x - p)
        goal_slope = D[k + 2][p] * taylor_weight(k + 1, x - p)
        new_slope = goal_slope - prior_slope
        term_derivative = l.have(
            has_deriv_at(coeff * weight, new_slope, p),
            by=[
                has_deriv_at_of_has_derivatives_through(D, A, k + 2, k + 1, p),
                _has_deriv_at_taylor_weight(x, p, k),
                has_deriv_at_mul(
                    coeff, weight, p, D[k + 2][p], -taylor_weight(k, x - p)
                ),
            ],
        )
        # The contribution from the old highest derivative cancels.
        summed = l.specialize(
            has_deriv_at_add(prior, coeff * weight, p, prior_slope, new_slope),
            previous,
            term_derivative,
        )
        sum_function = summed.arg(0)
        successor = l.have(_moving_polynomial(D, k + 1, x) == sum_function)
        with l:
            l.ext()
            t = l.fix()
            l.auto(
                by=[taylor_polynomial_succ(D, t, k, x), real.fmul.defn(coeff, weight)]
            )
        equal_slopes = l.have(
            D[k + 1 + 1][p] * taylor_weight(k + 1, x - p) == prior_slope + new_slope,
            by=[],
        )
        l.specialize(
            _has_deriv_at_of_eq,
            _moving_polynomial(D, k + 1, x),
            sum_function,
            p,
            D[k + 1 + 1][p] * taylor_weight(k + 1, x - p),
            prior_slope + new_slope,
            successor,
            equal_slopes,
            summed,
        )
        l.assumption()


@Theorem(ForAll([D, c, n], n >= 0, taylor_polynomial(D, c, n, c) == D[0][c]))
def taylor_polynomial_at_center(l):
    D, c, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[taylor_polynomial_zero(D, c, c)])
    k = l.fix()
    l.intros()
    l.auto(
        by=[
            taylor_polynomial_succ(D, c, k, c),
            pownat_zero_base(k + 1),
            factorial_pos(k + 1),
        ]
    )


@Theorem(ForAll([x, n], x != 0, n >= 0, taylor_weight(n, x) != 0))
def _taylor_weight_ne_zero(l):
    x, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[_taylor_weight_zero(x)])
    k = l.fix()
    l.intros()
    l.auto(by=[real.pownat_succ(x, k), factorial_pos(k), factorial_pos(k + 1)])


lo, hi = Reals("lo hi")
dfun = Const("dfun", real.RFun)


@Theorem(
    ForAll(
        [f, dfun, lo, hi],
        lo < hi,
        ForAll(y, real.icc(lo, hi)[y], has_deriv_at(f, dfun[y], y)),
        f[lo] == f[hi],
        Exists(y, lo < y, y < hi, dfun[y] == 0),
    )
)
def _rolle_of_closed_interval_derivatives(l):
    f, dfun, lo, hi = l.fixes()
    _, derivative, _ = l.intros()
    interval = real.icc(lo, hi)
    l.have(cont_on(f, interval))
    with l:
        l.unfold(cont_on)
        t = l.fix()
        member = l.intro()
        l.specialize(derivative, t, member)
        l.auto(
            by=[
                cont_at_of_has_deriv_at(f, t, dfun[t]),
                cont_within_at_of_cont_at(f, interval, t),
            ]
        )
    l.have(ForAll(x, lo < x, x < hi, has_deriv_at(f, dfun[x], x)))
    with l:
        t = l.fix()
        l.intros()
        l.specialize(derivative, t)
        l.auto(by=[real.icc.defn(lo, hi)])
    zero = l.have(
        Exists(y, lo < y, y < hi, has_deriv_at(f, 0, y)), by=[rolle(f, dfun, lo, hi)]
    )
    t, _ = l.obtain(zero)
    l.exists(t)
    l.specialize(derivative, t)
    l.auto(by=[real.icc.defn(lo, hi), has_deriv_at_unique(f, t, dfun[t], 0)])


@Theorem(
    ForAll(
        [D, c, x, n],
        n >= 0,
        x != c,
        has_derivatives_through(D, real.icc(real.min(c, x), real.max(c, x)), n + 1),
        Exists(
            y,
            real.min(c, x) < y,
            y < real.max(c, x),
            D[0][x] - taylor_polynomial(D, c, n, x)
            == D[n + 1][y] * taylor_weight(n + 1, x - c),
        ),
    )
)
def lagrange_remainder(l):
    """Abbott 6.6.3. The next derivative at an intermediate point gives the error."""
    D, c, x, n = l.fixes()
    l.intros()
    lo, hi = real.min(c, x), real.max(c, x)
    interval = real.icc(lo, hi)
    error = D[0][x] - taylor_polynomial(D, c, n, x)
    displacement = taylor_weight(n + 1, x - c)
    scale = error / displacement
    moving = _moving_polynomial(D, n, x)
    weight = Lambda(y, taylor_weight(n + 1, x - y))
    correction = Lambda(y, scale * weight[y])
    aux = moving + correction
    daux = Lambda(y, (D[n + 1][y] - scale) * taylor_weight(n, x - y))

    l.have(displacement != 0, by=[_taylor_weight_ne_zero(x - c, n + 1)])
    l.have(
        aux[c] == aux[x],
        by=[
            taylor_polynomial_at_center(D, x, n),
            pownat_zero_base(n + 1),
            factorial_pos(n + 1),
        ],
    )
    l.have(ForAll(y, interval[y], has_deriv_at(aux, daux[y], y)))
    with l:
        t = l.fix()
        l.intro()
        slope = -taylor_weight(n, x - t)
        l.have(
            has_deriv_at(correction, scale * slope, t),
            by=[
                _has_deriv_at_taylor_weight(x, t, n),
                has_deriv_at_const_mul(scale, weight, t, slope),
            ],
        )
        l.have(
            has_deriv_at(moving, D[n + 1][t] * taylor_weight(n, x - t), t),
            by=[has_deriv_at_moving_taylor_polynomial(D, interval, x, t, n)],
        )
        l.auto(
            by=[
                has_deriv_at_add(
                    moving,
                    correction,
                    t,
                    D[n + 1][t] * taylor_weight(n, x - t),
                    scale * slope,
                )
            ]
        )
    zero = l.have(
        Exists(y, lo < y, y < hi, daux[y] == 0),
        by=[
            real.min.defn(c, x),
            real.max.defn(c, x),
            _rolle_of_closed_interval_derivatives(aux, daux, lo, hi),
        ],
    )
    t, _ = l.obtain(zero)
    l.exists(t)
    l.have(x != t, by=[real.min.defn(c, x), real.max.defn(c, x)])
    l.auto(by=[_taylor_weight_ne_zero(x - t, n)])


B = Reals("B")[0]


@Theorem(
    ForAll(
        [D, c, x, n, B],
        n >= 0,
        B >= 0,
        has_derivatives_through(D, real.icc(real.min(c, x), real.max(c, x)), n + 1),
        ForAll(
            y, real.icc(real.min(c, x), real.max(c, x))[y], real.abs(D[n + 1][y]) <= B
        ),
        real.abs(D[0][x] - taylor_polynomial(D, c, n, x))
        <= B * real.abs(taylor_weight(n + 1, x - c)),
    )
)
def abs_taylor_remainder_le(l):
    """Abbott 6.6.8. A bound on the next derivative bounds the error."""
    D, c, x, n, B = l.fixes()
    *_, bounded = l.intros()
    l.cases(x == c, x != c)
    with l.case(x == c):
        l.auto(
            by=[
                taylor_polynomial_at_center(D, c, n),
                real.abs.defn(0),
                real.abs_pos(taylor_weight(n + 1, x - c)),
            ]
        )
    with l.case(x != c):
        witness = l.have(
            Exists(
                y,
                real.min(c, x) < y,
                y < real.max(c, x),
                D[0][x] - taylor_polynomial(D, c, n, x)
                == D[n + 1][y] * taylor_weight(n + 1, x - c),
            ),
            by=[lagrange_remainder(D, c, x, n)],
        )
        p, _ = l.obtain(witness)
        l.specialize(bounded, p)
        l.auto(
            by=[
                real.icc.defn(real.min(c, x), real.max(c, x)),
                real.abs_mul(D[n + 1][p], taylor_weight(n + 1, x - c)),
                real.abs_pos(taylor_weight(n + 1, x - c)),
            ]
        )
