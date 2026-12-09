"""Complex differentiation by the punctured difference-quotient limit."""

from kdrag import ComplexP as plane, Theorem, complex_div, define
from kdrag.smt import Exists, ForAll, Lambda
from kdrag.contrib.complex.basic import mul, norm_sq, norm_sq_nonneg, sub
from kdrag.contrib.complex.cont import (
    cont_on,
    cont_within_at,
    exists_continuity_radius,
    f,
    g,
)
from kdrag.contrib.complex.topology import dist, eps, r, x, y, z, zero

div = complex_div

has_lim_at = define(
    "CFun.has_lim_at",
    [f, x, z],
    ForAll(
        eps,
        eps > 0,
        Exists(r, r > 0, ForAll(y, y != x, dist(y, x) < r, dist(f[y], z) < eps)),
    ),
)


def quot(f, x):
    return Lambda(y, (f[y] - f[x]) / (y - x))


# Match the real analysis interface: derivative value first, then the base point.
has_deriv_at = define("CFun.has_deriv_at", [f, z, x], has_lim_at(quot(f, x), x, z))


@Theorem(ForAll([x, y], y != zero, (x * y) / y == x))
def mul_div_cancel(l):
    """Cancel a nonzero factor in the complex quotient."""
    x, y = l.fixes()
    l.intro()
    product = x * y
    size = norm_sq(y)
    l.have(size > 0, by=[norm_sq.defn(y), norm_sq_nonneg(y)])
    l.have(
        product.re * y.re + product.im * y.im == x.re * size,
        by=[mul.defn(x, y), norm_sq.defn(y)],
    )
    l.have(
        product.im * y.re - product.re * y.im == x.im * size,
        by=[mul.defn(x, y), norm_sq.defn(y)],
    )
    l.auto(by=[div.defn(product, y), norm_sq.defn(y)])


@Theorem(
    ForAll(
        [f, g, x, z],
        has_lim_at(g, x, z),
        ForAll(y, y != x, f[y] == g[y]),
        has_lim_at(f, x, z),
    )
)
def has_lim_at_congr(l):
    f, g, x, z = l.fixes()
    l.unfold(has_lim_at)
    limit, agreement = l.intros()
    eps = l.fix()
    positive = l.intro()
    radius, witness = l.obtain(l.specialize(limit, eps, positive))
    _, close = l.andE(witness)
    l.exists(radius)
    l.split()
    l.auto()
    y = l.fix()
    off_base, _ = l.intros()
    l.specialize(agreement, y, off_base)
    l.specialize(close, y, off_base)
    l.auto()


@Theorem(ForAll([f, x], cont_within_at(f, plane, x), has_lim_at(f, x, f[x])))
def has_lim_at_of_cont(l):
    f, x = l.fixes()
    continuous = l.intro()
    l.unfold(has_lim_at)
    eps = l.fix()
    positive = l.intro()
    radius, witness = l.obtain(
        l.specialize(exists_continuity_radius, f, plane, x, eps, continuous, positive)
    )
    _, close = l.andE(witness)
    l.exists(radius)
    l.split()
    l.auto()
    y = l.fix()
    l.intros()
    l.specialize(close, y)
    l.auto()


@Theorem(
    ForAll(
        [f, g, x],
        cont_on(g, plane),
        ForAll(y, f[y] - f[x] == g[y] * (y - x)),
        has_deriv_at(f, g[x], x),
    )
)
def has_deriv_at_of_factorization(l):
    """An exact continuous factor of the increment gives the derivative."""
    f, g, x = l.fixes()
    _, factorization = l.intros()
    l.have(
        has_lim_at(g, x, g[x]), by=[cont_on.defn(g, plane), has_lim_at_of_cont(g, x)]
    )
    quotient = quot(f, x)
    l.have(ForAll(y, y != x, quotient[y] == g[y]))
    with l:
        point = l.fix()
        l.intro()
        l.specialize(factorization, point)
        l.have(point - x != zero, by=[sub.defn(point, x)])
        l.auto(by=[mul_div_cancel(g[point], point - x)])
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_congr(quotient, g, x, g[x])])
