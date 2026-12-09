"""Vanishing real partial derivatives on a region (Bak & Newman Theorem 1.10)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import And, ArraySort, Consts, ForAll, Lambda, Or, RealVal, Reals
from kdrag.contrib.analysis.cont import cont_on, cont_within_at_of_cont_at
from kdrag.contrib.analysis.deriv import cont_at_of_has_deriv_at, has_deriv_at
from kdrag.contrib.analysis.mvt import abs_increment_le_of_abs_deriv_le
from kdrag.contrib.complex.basic import norm_mul_self_eq_norm_sq, norm_sq, sub
from kdrag.contrib.complex.connected import is_connected, is_region
from kdrag.contrib.complex.topology import A, ball, dist, dist_nonneg, is_open, x, y, z
import kdrag.theories.real as real

f = Consts("f", ArraySort(Complex, real.R))[0]
g = Consts("g", real.RFun)[0]
a, b, t, r = Reals("a b t r")


def _horizontal(f, height):
    return Lambda(t, f[Complex.C(t, height)])


def _vertical(f, width):
    return Lambda(t, f[Complex.C(width, t)])


def _between(a, t, b):
    return Or(And(a <= t, t <= b), And(b <= t, t <= a))


has_zero_partials_on = define(
    "CFun.has_zero_partials_on",
    [f, A],
    ForAll(
        x,
        A[x],
        And(
            has_deriv_at(_horizontal(f, x.im), 0, x.re),
            has_deriv_at(_vertical(f, x.re), 0, x.im),
        ),
    ),
)


@Theorem(
    ForAll([g, a, b], ForAll(t, _between(a, t, b), has_deriv_at(g, 0, t)), g[a] == g[b])
)
def _eq_of_zero_deriv_between(l):
    g, a, b = l.fixes()
    derivatives = l.intro()
    l.cases(a <= b)
    for lo, hi in ((a, b), (b, a)):
        with l:
            interval = real.icc(lo, hi)
            l.have(cont_on(g, interval))
            with l:
                l.unfold(cont_on)
                point = l.fix()
                l.intro()
                l.specialize(derivatives, point)
                l.auto(
                    by=[
                        real.icc.defn(lo, hi),
                        cont_at_of_has_deriv_at(g, point, 0),
                        cont_within_at_of_cont_at(g, interval, point),
                    ]
                )
            df = Lambda(t, RealVal(0))
            l.have(ForAll(t, lo < t, t < hi, has_deriv_at(g, df[t], t)))
            with l:
                point = l.fix()
                l.intros()
                l.specialize(derivatives, point)
                l.auto()
            l.auto(
                by=[
                    abs_increment_le_of_abs_deriv_le(g, df, lo, hi, 0, lo, hi),
                    real.abs.defn(g[hi] - g[lo]),
                    real.abs.defn(0),
                ]
            )


_dr, _di, _xr, _xi, _yr, _yi = Reals("_dr _di _xr _xi _yr _yi")
_sq_flip = ForAll(
    [_dr, _di, _xr, _xi, _yr, _yi],
    _dr == _xr - _yr,
    _di == _xi - _yi,
    _dr * _dr + _di * _di == (_yr - _xr) * (_yr - _xr) + (_yi - _xi) * (_yi - _xi),
).by()


@Theorem(
    ForAll(
        [x, y],
        dist(x, y) * dist(x, y)
        == (y.re - x.re) * (y.re - x.re) + (y.im - x.im) * (y.im - x.im),
    )
)
def _dist_mul_self(l):
    x, y = l.fixes()
    d = x - y
    l.have(
        dist(x, y) * dist(x, y) == norm_sq(d),
        by=[dist.defn(x, y), norm_mul_self_eq_norm_sq(d)],
    )
    # Name the coordinates of x - y before squaring them.
    l.have(d.re == x.re - y.re, by=[sub.defn(x, y)])
    l.have(d.im == x.im - y.im, by=[sub.defn(x, y)])
    l.have(norm_sq(d) == d.re * d.re + d.im * d.im, by=[norm_sq.defn(d)])
    l.auto(by=[_sq_flip(d.re, d.im, x.re, x.im, y.re, y.im)])


@Theorem(
    ForAll(
        [x, y, z],
        (z.re - x.re) * (z.re - x.re) + (z.im - x.im) * (z.im - x.im)
        <= (y.re - x.re) * (y.re - x.re) + (y.im - x.im) * (y.im - x.im),
        dist(x, z) <= dist(x, y),
    )
)
def _dist_le_of_sq_coords(l):
    x, y, z = l.fixes()
    comparison = l.intro()
    squares = [
        l.have(_dist_mul_self(x, p).thm, by=[_dist_mul_self(x, p)]) for p in (y, z)
    ]
    l.have(dist(x, z) * dist(x, z) <= dist(x, y) * dist(x, y), by=[])
    for fact in (comparison, *squares):
        l.clear(fact)
    # Nonnegative reals compare like their squares.
    l.auto(by=[dist_nonneg(x, y), dist_nonneg(x, z)])


@Theorem(
    ForAll(
        [f, A, x, y, r],
        has_zero_partials_on(f, A),
        ball(x, r) <= A,
        ball(x, r)[y],
        f[x] == f[y],
    )
)
def eq_of_zero_partials_on_ball(l):
    """Join the points by a horizontal segment and then a vertical segment."""
    f, A, x, y, r = l.fixes()
    l.unfold(has_zero_partials_on)
    partials, _, _ = l.intros()
    for slice_, first, second, point_at in (
        (_horizontal(f, x.im), x.re, y.re, Lambda(t, Complex.C(t, x.im))),
        (_vertical(f, y.re), x.im, y.im, Lambda(t, Complex.C(y.re, t))),
    ):
        l.have(ForAll(t, _between(first, t, second), has_deriv_at(slice_, 0, t)))
        with l:
            s = l.fix()
            l.intro()
            point = point_at[s]
            l.have(
                dist(x, point) <= dist(x, y), by=[_dist_le_of_sq_coords(x, y, point)]
            )
            member = l.have(A[point], by=[ball.defn(x, r)])
            l.specialize(partials, point, member, keep=True)
            l.auto()
        l.have(
            slice_[first] == slice_[second],
            by=[_eq_of_zero_deriv_between(slice_, first, second)],
        )
    l.auto()


@Theorem(
    ForAll(
        [f, A, x, y], is_region(A), has_zero_partials_on(f, A), A[x], A[y], f[x] == f[y]
    )
)
def eq_of_zero_partials_on_region(l):
    """A real-valued function with zero partials is constant on a region."""
    f, A, x, y = l.fixes()
    l.unfold(is_region)
    region, _, _, _ = l.intros()
    opened, connected = l.andE(region)
    l.contra()
    same = Lambda(z, And(A[z], f[z] == f[x]))
    different = Lambda(z, And(A[z], f[z] != f[x]))
    for part in (same, different):
        l.have(is_open(part))
        with l:
            l.unfold(is_open)
            point = l.fix()
            l.intro()
            member = l.have(A[point], by=[])
            l.unfold(is_open, at=opened)
            radius, witness = l.obtain(
                l.specialize(is_open.defn(A).thm.arg(1), point, member)
            )
            l.andE(witness)
            l.exists(radius)
            l.split()
            l.auto()
            l.have(ForAll(z, ball(point, radius)[z], part[z]))
            with l:
                other = l.fix()
                l.intro()
                l.specialize(eq_of_zero_partials_on_ball, f, A, point, other, radius)
                l.auto()
            l.auto()
    l.unfold(is_connected, at=connected)
    l.specialize(is_connected.defn(A).thm.arg(1), same, different)
    l.auto()
