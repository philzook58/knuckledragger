"""Rolle's theorem and the mean value theorems."""

from kdrag import Theorem
from kdrag.smt import And, Consts, Exists, ForAll, Lambda, Reals, RealVal
import kdrag.theories.real as real
from kdrag.theories.real.rset import icc_subset_icc_iff

from .compact import extreme_value_theorem, is_compact, is_compact_icc
from .cont import cont_on, cont_on_mono, cont_within_at_of_cont_at, cont_within_at_sub
from .deriv import (
    cont_at_of_has_deriv_at,
    deriv_eq_zero_of_interior_extremum,
    has_deriv_at,
    has_deriv_at_const_mul,
    has_deriv_at_id,
    has_deriv_at_sub,
    has_deriv_at_sub_linear,
    has_deriv_at_unique,
)

f, df = Consts("f df", real.RFun)
x, lo, hi = Reals("x lo hi")


@Theorem(
    ForAll(
        [f, df, lo, hi],
        lo < hi,
        cont_on(f, real.icc(lo, hi)),
        ForAll(x, lo < x, x < hi, has_deriv_at(f, df[x], x)),
        f[lo] == f[hi],
        Exists(x, lo < x, x < hi, has_deriv_at(f, 0, x)),
    )
)
def rolle(l):
    """Abbott 5.3.1. Equal endpoint values force a zero derivative inside."""
    f, df, lo, hi = l.fixes()
    _, continuity, derivatives, _ = l.intros()
    domain = real.icc(lo, hi)
    compact = l.have(is_compact(domain), by=[is_compact_icc(lo, hi)])
    nonempty = l.have(Exists(x, domain[x]))
    l.exists(lo)
    l.auto(by=[real.icc.defn(lo, hi)])
    (low, high), extrema = l.obtain(
        l.specialize(extreme_value_theorem, f, domain, continuity, compact, nonempty)
    )
    _, _, bounds = l.andE(extrema)
    l.specialize(bounds, lo, keep=True)
    midpoint = (lo + hi) / 2
    l.specialize(bounds, midpoint, keep=True)

    # An extremum that differs from the common endpoint value is interior.
    # When both extrema have that value, the midpoint is also a minimum.
    l.cases(
        f[low] < f[lo],
        f[lo] < f[high],
        And(f[low] == f[lo], f[high] == f[lo]),
    )
    for point, bound in (
        (low, f[low] <= f[x]),
        (high, f[x] <= f[high]),
        (midpoint, f[midpoint] <= f[x]),
    ):
        l.have(And(lo < point, point < hi), by=[real.icc.defn(lo, hi)])
        l.have(ForAll(x, lo < x, x < hi, bound), by=[real.icc.defn(lo, hi)])
        l.specialize(derivatives, point)
        l.exists(point)
        l.auto(by=[deriv_eq_zero_of_interior_extremum(f, df[point], point, lo, hi)])


@Theorem(
    ForAll(
        [f, df, lo, hi],
        lo < hi,
        cont_on(f, real.icc(lo, hi)),
        ForAll(x, lo < x, x < hi, has_deriv_at(f, df[x], x)),
        Exists(x, lo < x, x < hi, has_deriv_at(f, (f[hi] - f[lo]) / (hi - lo), x)),
    )
)
def mean_value_theorem(l):
    """Abbott 5.3.2. Some interior derivative equals the secant slope."""
    f, df, lo, hi = l.fixes()
    ordered, continuous, derivatives = l.intros()
    domain = real.icc(lo, hi)
    slope = (f[hi] - f[lo]) / (hi - lo)
    line = Lambda(x, slope * x)
    g, dg = Lambda(x, f[x] - line[x]), Lambda(x, df[x] - slope)

    # Subtract a line with the secant slope to make the endpoint values equal.
    equal_endpoints = l.have(g[lo] == g[hi])
    l.beta()
    l.auto()
    continuous_g = l.have(cont_on(g, domain))
    l.unfold(cont_on)
    p = l.fix()
    l.intro()
    l.auto(
        by=[
            cont_on.defn(f, domain),
            has_deriv_at_id(p),
            has_deriv_at_const_mul(slope, Lambda(x, x), p, 1),
            cont_at_of_has_deriv_at(line, p, slope),
            cont_within_at_of_cont_at(line, domain, p),
            cont_within_at_sub(f, line, domain, p),
        ]
    )
    shifted = l.have(ForAll(x, lo < x, x < hi, has_deriv_at(g, dg[x], x)))
    p = l.fix()
    l.intros()
    l.specialize(derivatives, p)
    l.auto(by=[has_deriv_at_sub_linear(f, df[p], p, slope)])

    zero = l.specialize(
        rolle, g, dg, lo, hi, ordered, continuous_g, shifted, equal_endpoints
    )
    p, witness = l.obtain(zero)
    left, right, _ = l.andE(witness)
    l.specialize(shifted, p, left, right)
    l.specialize(derivatives, p, left, right)
    l.exists(p)
    l.auto(by=[has_deriv_at_unique(g, p, df[p] - slope, 0)])


p, q, bound = Reals("p q bound")


@Theorem(
    ForAll(
        [f, df, lo, hi, bound, p, q],
        cont_on(f, real.icc(lo, hi)),
        ForAll(x, lo < x, x < hi, has_deriv_at(f, df[x], x)),
        ForAll(x, lo < x, x < hi, real.abs(df[x]) <= bound),
        lo <= p,
        p <= hi,
        lo <= q,
        q <= hi,
        real.abs(f[q] - f[p]) <= bound * real.abs(q - p),
    )
)
def abs_increment_le_of_abs_deriv_le(l):
    """A derivative bound controls increments on the closed interval."""
    f, df, lo, hi, bound, p, q = l.fixes()
    _, derivatives, bounded, *_ = l.intros()
    l.cases(p == q, p < q, q < p)
    l.auto(by=[real.abs.defn(0)])
    for left, right in ((p, q), (q, p)):
        subinterval = real.icc(left, right)
        l.have(
            cont_on(f, subinterval),
            by=[
                icc_subset_icc_iff(left, right, lo, hi),
                cont_on_mono(f, real.icc(lo, hi), subinterval),
            ],
        )
        l.have(ForAll(x, left < x, x < right, has_deriv_at(f, df[x], x)))
        c = l.fix()
        l.intros()
        l.specialize(derivatives, c)
        l.auto()
        slope = (f[right] - f[left]) / (right - left)
        witness = l.have(
            Exists(x, left < x, x < right, has_deriv_at(f, slope, x)),
            by=[mean_value_theorem(f, df, left, right)],
        )
        c, _ = l.obtain(witness)
        l.specialize(derivatives, c)
        l.specialize(bounded, c)
        l.have(real.abs(slope) <= bound, by=[has_deriv_at_unique(f, c, df[c], slope)])
        l.auto(
            by=[
                real.abs_div(f[right] - f[left], right - left),
                real.abs.defn(q - p),
                real.abs.defn(right - left),
                real.abs_neg(f[q] - f[p]),
            ],
        )


g, h = Consts("g h", real.RFun)
t, a = Reals("t a")


@Theorem(ForAll([f, lo, hi], ForAll(t, has_deriv_at(f, 0, t)), f[lo] == f[hi]))
def constant_by_mvt(l):
    """An everywhere-zero derivative makes a function constant."""
    f, first, second = l.fixes()
    derivative = l.intro()
    zero = Lambda(t, RealVal(0))
    l.cases(first == second, first < second, second < first)
    l.auto()
    for lo, hi in ((first, second), (second, first)):
        interval = real.icc(lo, hi)
        l.have(cont_on(f, interval))
        with l:
            l.unfold(cont_on)
            point = l.fix()
            l.intro()
            l.specialize(derivative, point)
            l.auto(
                by=[
                    cont_at_of_has_deriv_at(f, point, 0),
                    cont_within_at_of_cont_at(f, interval, point),
                ]
            )
        l.have(ForAll(x, lo < x, x < hi, has_deriv_at(f, zero[x], x)))
        with l:
            point = l.fix()
            l.intros()
            l.specialize(derivative, point)
            l.auto(by=[])
        l.have(
            ForAll(x, lo < x, x < hi, real.abs(zero[x]) <= 0),
            by=[real.abs.defn(0)],
        )
        l.have(
            real.abs(f[hi] - f[lo]) <= 0,
            by=[abs_increment_le_of_abs_deriv_le(f, zero, lo, hi, 0, lo, hi)],
        )
        l.auto(by=[real.abs.defn(f[hi] - f[lo])])


@Theorem(
    ForAll(
        [f, g, h, a],
        f[a] == g[a],
        ForAll(t, has_deriv_at(f, h[t], t)),
        ForAll(t, has_deriv_at(g, h[t], t)),
        f == g,
    )
)
def equal_of_same_initial_value_and_derivative(l):
    """A derivative and an initial value determine a real function on ℝ."""
    f, g, h, a = l.fixes()
    _, df, dg = l.intros()
    difference = Lambda(t, f[t] - g[t])
    constant = l.have(ForAll(t, has_deriv_at(difference, 0, t)))
    with l:
        point = l.fix()
        l.specialize(df, point)
        l.specialize(dg, point)
        l.auto(by=[has_deriv_at_sub(f, g, point, h[point], h[point])])
    l.ext()
    point = l.fix()
    l.specialize(constant_by_mvt, difference, a, point, constant)
    l.auto(by=[])
