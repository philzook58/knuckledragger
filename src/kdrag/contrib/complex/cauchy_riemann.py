"""Partial derivatives of a complex-differentiable function (Bak & Newman §2.1).

Definition 2.2 takes partial derivatives coordinatewise, so they are real
derivatives from `kdrag.contrib.analysis.deriv` of the real and imaginary
parts along a line. Restricting the complex difference quotient to the line
through z in direction w gives the directional derivative d·w; the
directions 1 and i give the Cauchy–Riemann equations u_x = v_y, u_y = -v_x.
"""

from kdrag import Complex, Theorem
from kdrag.smt import And, Consts, ForAll, Lambda, Reals
import kdrag.theories.real as real
from kdrag.contrib.analysis.cont import has_lim_at_congr
from kdrag.contrib.analysis.deriv import has_deriv_at as real_has_deriv_at
from kdrag.contrib.complex.basic import (
    abs_im_le_norm,
    abs_re_le_norm,
    add,
    mul,
    norm,
    norm_eq_of_mul_self,
    norm_mul,
    norm_sq,
    sub,
)
from kdrag.contrib.complex.cont import f
from kdrag.contrib.complex.deriv import has_deriv_at, has_lim_at, quot
from kdrag.contrib.complex.field import (
    div,
    div_mul_cancel,
    eq_div_of_mul_eq,
    mul_ne_zero,
)
from kdrag.contrib.complex.topology import dist, dist_eq_zero, zero

q = Consts("q", f.sort())[0]
d, p, w, z, D, L = Consts("d p w z D L", Complex)
t, x = Reals("t x")
one, J = Complex.C(1, 0), Complex.C(0, 1)


def line(z: Complex, w: Complex, t):
    """The point z + t w on the line through z in direction w."""
    return z + Complex.C(t, 0) * w


@Theorem(ForAll(t, norm(Complex.C(t, 0)) == real.abs(t)))
def norm_of_real(l):
    t = l.fix()
    l.auto(
        by=[
            norm_eq_of_mul_self(Complex.C(t, 0), real.abs(t)),
            norm_sq.defn(Complex.C(t, 0)),
            real.abs.defn(t),
        ]
    )


@Theorem(ForAll([z, w, t], norm(w) == 1, dist(line(z, w, t), z) == real.abs(t)))
def dist_line(l):
    z, w, t = l.fixes()
    l.intro()
    s = Complex.C(t, 0)
    l.have(line(z, w, t) - z == s * w, by=[add.defn, sub.defn])
    l.auto(by=[dist.defn(line(z, w, t), z), norm_mul(s, w), norm_of_real(t)])


_sub_mul = ForAll(
    [p, L, w],
    And(
        (p * w).re - (L * w).re == ((p - L) * w).re,
        (p * w).im - (L * w).im == ((p - L) * w).im,
    ),
).by(mul.defn, sub.defn)


@Theorem(
    ForAll(
        [q, z, L, w],
        has_lim_at(q, z, L),
        norm(w) == 1,
        And(
            real.has_lim_at(Lambda(t, (q[line(z, w, t)] * w).re), 0, (L * w).re),
            real.has_lim_at(Lambda(t, (q[line(z, w, t)] * w).im), 0, (L * w).im),
        ),
    )
)
def has_lim_at_along_line(l):
    """A complex limit restricts to the real parameter of a unit-speed line."""
    q, z, L, w = l.fixes()
    _, unit = l.intros()
    unfolded = has_lim_at.defn(q, z, L)
    limit = l.have(unfolded.thm.arg(1), by=[unfolded])
    l.split()
    for part, bound in (
        (lambda e: e.re, abs_re_le_norm),
        (lambda e: e.im, abs_im_le_norm),
    ):
        with l:
            l.unfold(real.has_lim_at)
            eps = l.fix()
            l.intro()
            # Match the comparison direction of the complex limit.
            tolerance = l.have(eps > 0, by=[])
            radius, witness = l.obtain(l.specialize(limit, eps, tolerance, keep=True))
            _, close = l.andE(witness)
            l.exists(radius)
            l.split()
            l.auto()
            t = l.fix()
            l.intros()
            # The point on the line is at distance |t| from z, and is not z.
            point = line(z, w, t)
            l.have(dist(point, z) == real.abs(t), by=[dist_line(z, w, t)])
            l.have(point != z, by=[dist_eq_zero(point, z), real.abs.defn(t)])
            l.specialize(close, point)
            # |Re((q - L) w)| <= |q - L| |w| = |q - L|.
            l.auto(
                by=[
                    dist.defn(q[point], L),
                    bound((q[point] - L) * w),
                    norm_mul(q[point] - L, w),
                    _sub_mul(q[point], L, w),
                    real.abs.defn(t),
                ]
            )


@Theorem(
    ForAll(
        [D, t, w],
        t != 0,
        w != zero,
        And(
            ((D / (Complex.C(t, 0) * w)) * w).re == D.re / t,
            ((D / (Complex.C(t, 0) * w)) * w).im == D.im / t,
        ),
    )
)
def _div_line_mul(l):
    """Multiplying the line quotient by w leaves division by the real t."""
    D, t, w = l.fixes()
    l.intros()
    s = Complex.C(t, 0)
    lhs = (D / (s * w)) * w
    l.have(s != zero, by=[])
    l.have(s * w != zero, by=[mul_ne_zero(s, w)])
    l.have(lhs * s == (D / (s * w)) * (s * w), by=[mul.defn])
    l.have(lhs * s == D, by=[div_mul_cancel(D, s * w)])
    l.have(lhs == D / s, by=[eq_div_of_mul_eq(s, lhs, D)])
    l.auto(by=[div.defn(D, s)])


@Theorem(
    ForAll(
        [f, d, z, w],
        has_deriv_at(f, d, z),
        norm(w) == 1,
        And(
            real_has_deriv_at(Lambda(t, f[line(z, w, t)].re), (d * w).re, 0),
            real_has_deriv_at(Lambda(t, f[line(z, w, t)].im), (d * w).im, 0),
        ),
    )
)
def has_deriv_at_along_line(l):
    """Directional derivatives of a complex-differentiable function are d w."""
    f, d, z, w = l.fixes()
    derivative, unit = l.intros()
    l.unfold(has_deriv_at, at=derivative)
    along = has_lim_at_along_line(quot(f, z), z, d, w)
    l.have(w != zero, by=[norm_eq_of_mul_self(zero, 0), norm_sq.defn(zero)])
    l.have(line(z, w, 0) == z, by=[add.defn, mul.defn])
    l.unfold(real_has_deriv_at)
    l.split()
    for part in (lambda e: e.re, lambda e: e.im):
        with l:
            g = Lambda(t, part(f[line(z, w, t)]))
            restricted = Lambda(t, part(quot(f, z)[line(z, w, t)] * w))
            # Away from 0 the real quotient is the restricted complex quotient.
            real_quot = Lambda(x, (g[x] - g[0]) / (x - 0))
            l.have(ForAll(x, x != 0, restricted[x] == real_quot[x]))
            with l:
                s = l.fix()
                l.intro()
                point, increment = line(z, w, s), f[line(z, w, s)] - f[z]
                l.have(point - z == Complex.C(s, 0) * w, by=[add.defn, sub.defn])
                l.auto(by=[_div_line_mul(increment, s, w), sub.defn(f[point], f[z])])
            l.auto(by=[along, has_lim_at_congr(restricted, real_quot, 0, part(d * w))])


@Theorem(
    ForAll(
        [f, d, z],
        has_deriv_at(f, d, z),
        And(
            real_has_deriv_at(Lambda(t, f[z + Complex.C(t, 0)].re), d.re, 0),
            real_has_deriv_at(Lambda(t, f[z + Complex.C(t, 0)].im), d.im, 0),
            real_has_deriv_at(Lambda(t, f[z + Complex.C(0, t)].re), -d.im, 0),
            real_has_deriv_at(Lambda(t, f[z + Complex.C(0, t)].im), d.re, 0),
        ),
    )
)
def cauchy_riemann(l):
    """f_x = d and f_y = i d, so u_x = v_y = Re d and u_y = -v_x = -Im d."""
    f, d, z = l.fixes()
    l.intro()
    # Differentiate along the directions 1 and i.
    for w in (one, J):
        l.have(norm(w) == 1, by=[norm_eq_of_mul_self(w, 1), norm_sq.defn(w)])
        l.have(ForAll(t, line(z, w, t) == z + w * Complex.C(t, 0)), by=[mul.defn])
    l.have(ForAll(t, one * Complex.C(t, 0) == Complex.C(t, 0)), by=[mul.defn])
    l.have(ForAll(t, J * Complex.C(t, 0) == Complex.C(0, t)), by=[mul.defn])
    l.auto(
        by=[
            has_deriv_at_along_line(f, d, z, one),
            has_deriv_at_along_line(f, d, z, J),
            mul.defn(d, one),
            mul.defn(d, J),
        ]
    )
