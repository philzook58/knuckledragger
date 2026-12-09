"""Complex division: cancellation and inverses.

`kdrag.complex_div` divides coordinatewise by |v|². These lemmas clear that
denominator once, so later proofs use `u / v` only through cancellation.
"""

from kdrag import Complex, Theorem, complex_div as div
from kdrag.smt import And, Consts, ForAll, Reals
from kdrag.contrib.complex.basic import (
    sub,
    mul,
    norm_sq,
    norm_sq_mul,
    norm_sq_nonneg,
)
from kdrag.contrib.complex.topology import zero

one = Complex.C(1, 0)
p, q, u, v, w, x, y = Consts("p q u v w x y", Complex)


@Theorem(ForAll(v, v != zero, norm_sq(v) > 0))
def norm_sq_pos(l):
    v = l.fix()
    l.intro()
    l.auto(by=[norm_sq.defn(v), norm_sq_nonneg(v)])


# Cancellation on coordinates, stated with the denominator already cleared.
# With the quotients inside, the same identity had a heavy seed-dependent
# tail (median 0.04s, up to 0.5s and occasional timeouts); cleared, it is
# about 1ms on every seed.
ur, ui, vr, vi, a, b, p1, p2 = Reals("ur ui vr vi a b p1 p2")
_size = vr**2 + vi**2
# p1, p2 stand for the coordinates of the product u v, so that instances
# match the cleared quotient syntactically.
_mul_div_coords = ForAll(
    [ur, ui, vr, vi, a, b, p1, p2],
    _size != 0,
    p1 == ur * vr - ui * vi,
    p2 == ur * vi + ui * vr,
    a * _size == p1 * vr + p2 * vi,
    b * _size == p2 * vr - p1 * vi,
    And(a == ur, b == ui),
).by()
_div_mul_coords = ForAll(
    [ur, ui, vr, vi, a, b],
    _size != 0,
    a * _size == ur * vr + ui * vi,
    b * _size == ui * vr - ur * vi,
    And(a * vr - b * vi == ur, a * vi + b * vr == ui),
).by()


_clear = ForAll([ur, vr, a], vr != 0, a == ur / vr, a * vr == ur).by()


@Theorem(ForAll(v, v != zero, v.re**2 + v.im**2 != 0))
def _size_ne_zero(l):
    v = l.fix()
    l.intro()
    l.auto(by=[norm_sq_pos(v), norm_sq.defn(v)])


@Theorem(
    ForAll(
        [u, v],
        v != zero,
        And(
            (u / v).re * (v.re**2 + v.im**2) == u.re * v.re + u.im * v.im,
            (u / v).im * (v.re**2 + v.im**2) == u.im * v.re - u.re * v.im,
        ),
    )
)
def _div_coords_mul(l):
    """Clear the denominator of each coordinate of a quotient."""
    u, v = l.fixes()
    l.intro()
    size = v.re**2 + v.im**2
    l.have(size != 0, by=[_size_ne_zero(v)])
    l.auto(
        by=[
            div.defn(u, v),
            _clear(u.re * v.re + u.im * v.im, size, (u / v).re),
            _clear(u.im * v.re - u.re * v.im, size, (u / v).im),
        ]
    )


@Theorem(ForAll([x, y], y != zero, (x * y) / y == x))
def mul_div_cancel(l):
    """Cancel a nonzero factor in the complex quotient."""
    x, y = l.fixes()
    l.intro()
    q, xy = (x * y) / y, x * y
    facts = [
        _size_ne_zero(y),
        _div_coords_mul(xy, y),
        mul.defn(x, y),
        _mul_div_coords(x.re, x.im, y.re, y.im, q.re, q.im, xy.re, xy.im),
    ]
    l.have(q.re == x.re, by=facts)
    l.have(q.im == x.im, by=facts)
    # A record is determined by its fields.
    l.auto()


@Theorem(ForAll([u, v], v != zero, (u / v) * v == u))
def div_mul_cancel(l):
    u, v = l.fixes()
    l.intro()
    q = u / v
    facts = [
        _size_ne_zero(v),
        _div_coords_mul(u, v),
        mul.defn(q, v),
        _div_mul_coords(u.re, u.im, v.re, v.im, q.re, q.im),
    ]
    l.have((q * v).re == u.re, by=facts)
    l.have((q * v).im == u.im, by=facts)
    l.auto()


@Theorem(ForAll([u, v], u != zero, v != zero, u * v != zero))
def mul_ne_zero(l):
    u, v = l.fixes()
    l.intros()
    # |uv|² = |u|² |v|² > 0.
    l.have(norm_sq(u) * norm_sq(v) > 0, by=[norm_sq_pos(u), norm_sq_pos(v)])
    l.auto(by=[norm_sq_mul(u, v), norm_sq.defn(zero)])


@Theorem(ForAll([v, p, q], v != zero, p * v == q * v, p == q))
def mul_right_cancel(l):
    v, p, q = l.fixes()
    l.intros()
    l.auto(by=[mul_div_cancel(p, v), mul_div_cancel(q, v)])


# Ring identities, proved on coordinates.
_mul_one = ForAll(u, u * one == u).by(mul.defn)
_assoc = ForAll([u, v, w], (u * v) * w == u * (v * w)).by(mul.defn)


@Theorem(ForAll([u, v], v != zero, u / v == u * (one / v)))
def div_eq_mul_inv(l):
    u, v = l.fixes()
    l.intro()
    # Both sides times v give u.
    l.have((one / v) * v == one, by=[div_mul_cancel(one, v)])
    l.have((u * (one / v)) * v == u, by=[_assoc(u, one / v, v), _mul_one(u)])
    l.auto(by=[div_mul_cancel(u, v), mul_right_cancel(v, u / v, u * (one / v))])


@Theorem(ForAll([v, p, u], v != zero, p * v == u, p == u / v))
def eq_div_of_mul_eq(l):
    v, p, u = l.fixes()
    l.intros()
    l.auto(by=[div_mul_cancel(u, v), mul_right_cancel(v, p, u / v)])


_inv_sub_inv_ring = ForAll(
    [p, q, u, v], p * (q * (v - u)) == p * (q * v) - q * (p * u)
).by(mul.defn, sub.defn)


@Theorem(
    ForAll(
        [u, v],
        u != zero,
        v != zero,
        one / u - one / v == (one / u) * ((one / v) * (v - u)),
    )
)
def inv_sub_inv(l):
    """1/u - 1/v = (1/u)(1/v)(v - u)."""
    u, v = l.fixes()
    l.intros()
    iu, iv = one / u, one / v
    l.have(iu * u == one, by=[div_mul_cancel(one, u)])
    l.have(iv * v == one, by=[div_mul_cancel(one, v)])
    l.auto(by=[_inv_sub_inv_ring(iu, iv, u, v), _mul_one(iu), _mul_one(iv)])
