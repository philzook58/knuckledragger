"""Complex differentiation by the punctured difference-quotient limit."""

from kdrag import Complex, ComplexP as plane, Theorem, define
from kdrag.smt import Consts, Exists, ForAll, If, Lambda, Store
from kdrag.contrib.complex.basic import add, mul, neg, sub
from kdrag.contrib.complex.cont import (
    cont_on,
    cont_on_const,
    cont_within_at,
    cont_within_at_add,
    cont_within_at_inv,
    cont_within_at_mul,
    exists_continuity_radius,
    exists_ne_zero_radius,
    f,
    g,
)
from kdrag.contrib.complex.field import (
    div_eq_mul_inv,
    div_mul_cancel,
    eq_div_of_mul_eq,
    inv_sub_inv,
    mul_div_cancel,
    mul_ne_zero,
)
from kdrag.contrib.complex.topology import dist, dist_eq_zero, eps, r, x, y, z, zero

c, d, e, p, q, s, t, u, v = Consts("c d e p q s t u v", Complex)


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
        cont_within_at(g, plane, x),
        ForAll(y, f[y] - f[x] == g[y] * (y - x)),
        has_deriv_at(f, g[x], x),
    )
)
def has_deriv_at_of_factorization(l):
    """An exact continuous factor of the increment gives the derivative."""
    f, g, x = l.fixes()
    _, factorization = l.intros()
    l.have(has_lim_at(g, x, g[x]), by=[has_lim_at_of_cont(g, x)])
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


# Carathéodory: f has derivative d at x iff f(y) - f(x) = s(y) (y - x) for a
# slope s continuous at x with s(x) = d. Bak & Newman's Proposition 2.5 rules
# then reduce to continuity of sums and products of slopes.


def slope(f, x, d):
    """The difference quotient of f at x, patched to d at x."""
    return Store(quot(f, x), x, d)


@Theorem(ForAll([f, x, d, y], f[y] - f[x] == slope(f, x, d)[y] * (y - x)))
def sub_eq_slope_mul(l):
    f, x, d, y = l.fixes()
    l.cases(y == x)
    with l:
        # Both sides vanish at the base point.
        l.auto(by=[sub.defn(f[x], f[x]), sub.defn(x, x), mul.defn(d, x - x)])
    with l:
        l.have(y - x != zero, by=[sub.defn(y, x)])
        l.auto(by=[div_mul_cancel(f[y] - f[x], y - x)])


@Theorem(
    ForAll([g, x, z], has_lim_at(g, x, z), cont_within_at(Store(g, x, z), plane, x))
)
def cont_within_at_update_of_has_lim_at(l):
    g, x, z = l.fixes()
    l.unfold(has_lim_at)
    limit = l.intro()
    l.unfold(cont_within_at)
    eps = l.fix()
    positive = l.intro()
    radius, witness = l.obtain(l.specialize(limit, eps, positive))
    _, close = l.andE(witness)
    l.exists(radius)
    l.split()
    l.auto()
    y = l.fix()
    l.intros()
    # The patched value at x is the limit itself.
    l.cases(y == x)
    with l:
        l.auto(by=[dist_eq_zero(z, z)])
    with l:
        l.specialize(close, y)
        l.auto()


@Theorem(
    ForAll([f, d, x], has_deriv_at(f, d, x), cont_within_at(slope(f, x, d), plane, x))
)
def cont_within_at_slope_of_has_deriv_at(l):
    f, d, x = l.fixes()
    l.intro()
    l.auto(
        by=[
            has_deriv_at.defn(f, d, x),
            cont_within_at_update_of_has_lim_at(quot(f, x), x, d),
        ]
    )


@Theorem(ForAll(x, cont_on(Lambda(y, y - x), plane)))
def cont_on_sub_const(l):
    x = l.fix()
    l.unfold(cont_on).unfold(cont_within_at)
    point = l.fix()
    l.intro()
    eps = l.fix()
    l.intro()
    l.exists(eps)
    l.split()
    l.auto()
    y = l.fix()
    l.intros()
    # Translation does not change distances.
    l.have((y - x) - (point - x) == y - point, by=[sub.defn])
    l.auto(by=[dist.defn(y - x, point - x), dist.defn(y, point)])


@Theorem(ForAll([f, d, x], has_deriv_at(f, d, x), cont_within_at(f, plane, x)))
def cont_within_at_of_has_deriv_at(l):
    """A complex-differentiable function is continuous."""
    f, d, x = l.fixes()
    l.intro()
    sf = slope(f, x, d)
    constant, linear = Lambda(y, f[x]), Lambda(y, y - x)
    product = Lambda(y, sf[y] * linear[y])
    # f(y) = f(x) + s(y) (y - x), a sum of continuous functions.
    l.have(
        cont_within_at(sf, plane, x), by=[cont_within_at_slope_of_has_deriv_at(f, d, x)]
    )
    l.have(
        cont_within_at(linear, plane, x),
        by=[cont_on_sub_const(x), cont_on.defn(linear, plane)],
    )
    l.have(
        cont_within_at(constant, plane, x),
        by=[cont_on_const(plane, f[x]), cont_on.defn(constant, plane)],
    )
    l.have(
        cont_within_at(product, plane, x),
        by=[cont_within_at_mul(sf, linear, plane, x)],
    )
    total = Lambda(y, constant[y] + product[y])
    l.have(
        cont_within_at(total, plane, x),
        by=[cont_within_at_add(constant, product, plane, x)],
    )
    l.have(ForAll(y, total[y] == f[y]))
    with l:
        point = l.fix()
        l.have(
            f[point] - f[x] == sf[point] * (point - x),
            by=[sub_eq_slope_mul(f, x, d, point)],
        )
        l.auto(by=[add.defn, sub.defn])
    l.have(total == f, by=[])
    l.auto()


@Theorem(
    ForAll(
        [f, g, d, e, x],
        has_deriv_at(f, d, x),
        has_deriv_at(g, e, x),
        has_deriv_at(Lambda(y, f[y] + g[y]), d + e, x),
    )
)
def has_deriv_at_add(l):
    """Bak & Newman Proposition 2.5, sums."""
    f, g, d, e, x = l.fixes()
    l.intros()
    sf, sg = slope(f, x, d), slope(g, x, e)
    total = Lambda(y, sf[y] + sg[y])
    l.have(
        cont_within_at(total, plane, x),
        by=[
            cont_within_at_slope_of_has_deriv_at(f, d, x),
            cont_within_at_slope_of_has_deriv_at(g, e, x),
            cont_within_at_add(sf, sg, plane, x),
        ],
    )
    # The increment of f + g factors through the sum of the slopes.
    l.have(ForAll(y, (f[y] + g[y]) - (f[x] + g[x]) == total[y] * (y - x)))
    with l:
        point = l.fix()
        l.have(
            f[point] - f[x] == sf[point] * (point - x),
            by=[sub_eq_slope_mul(f, x, d, point)],
        )
        l.have(
            g[point] - g[x] == sg[point] * (point - x),
            by=[sub_eq_slope_mul(g, x, e, point)],
        )
        l.auto(by=[add.defn, sub.defn, mul.defn])
    l.have(total[x] == d + e, by=[])
    l.auto(by=[has_deriv_at_of_factorization(Lambda(y, f[y] + g[y]), total, x)])


# Ring identities for the product rule, proved on coordinates without the
# increment hypotheses in context.
_regroup = ForAll([s, t, c, v, p], (s * v + p * t) * c == (s * c) * v + p * (t * c)).by(
    add.defn, mul.defn
)
_expand = ForAll([u, p, v, q], (u - p) * v + p * (v - q) == u * v - p * q).by(
    add.defn, sub.defn, mul.defn
)


@Theorem(
    ForAll(
        [s, t, c, u, v, p, q],
        u - p == s * c,
        v - q == t * c,
        u * v - p * q == (s * v + p * t) * c,
    )
)
def _sub_mul_sub(l):
    s, t, c, u, v, p, q = l.fixes()
    l.intros()
    # (s v + p t) c = (s c) v + p (t c) = (u - p) v + p (v - q) = u v - p q.
    l.auto(by=[_regroup(s, t, c, v, p), _expand(u, p, v, q)])


@Theorem(
    ForAll(
        [f, g, d, e, x],
        has_deriv_at(f, d, x),
        has_deriv_at(g, e, x),
        has_deriv_at(Lambda(y, f[y] * g[y]), d * g[x] + f[x] * e, x),
    )
)
def has_deriv_at_mul(l):
    """Bak & Newman Proposition 2.5, products."""
    f, g, d, e, x = l.fixes()
    l.intros()
    sf, sg = slope(f, x, d), slope(g, x, e)
    left, right = Lambda(y, sf[y] * g[y]), Lambda(y, f[x] * sg[y])
    total = Lambda(y, left[y] + right[y])
    # The slope s_f(y) g(y) + f(x) s_g(y) is continuous at x.
    l.have(
        cont_within_at(sf, plane, x), by=[cont_within_at_slope_of_has_deriv_at(f, d, x)]
    )
    l.have(
        cont_within_at(sg, plane, x), by=[cont_within_at_slope_of_has_deriv_at(g, e, x)]
    )
    l.have(cont_within_at(g, plane, x), by=[cont_within_at_of_has_deriv_at(g, e, x)])
    constant = Lambda(y, f[x])
    l.have(
        cont_within_at(constant, plane, x),
        by=[cont_on_const(plane, f[x]), cont_on.defn(constant, plane)],
    )
    l.have(cont_within_at(left, plane, x), by=[cont_within_at_mul(sf, g, plane, x)])
    l.have(
        cont_within_at(right, plane, x), by=[cont_within_at_mul(constant, sg, plane, x)]
    )
    l.have(
        cont_within_at(total, plane, x), by=[cont_within_at_add(left, right, plane, x)]
    )
    # The increment of f g factors through that slope.
    l.have(ForAll(y, f[y] * g[y] - f[x] * g[x] == total[y] * (y - x)))
    with l:
        point = l.fix()
        l.auto(
            by=[
                sub_eq_slope_mul(f, x, d, point),
                sub_eq_slope_mul(g, x, e, point),
                _sub_mul_sub(
                    sf[point], sg[point], point - x, f[point], g[point], f[x], g[x]
                ),
            ]
        )
    l.have(total[x] == d * g[x] + f[x] * e, by=[])
    l.auto(by=[has_deriv_at_of_factorization(Lambda(y, f[y] * g[y]), total, x)])


# Reciprocals and quotients are only well behaved near a point where the
# denominator is nonzero, so these rules use local versions of congruence and
# factorization.


@Theorem(
    ForAll(
        [f, g, x, z, r],
        has_lim_at(g, x, z),
        r > 0,
        ForAll(y, y != x, dist(y, x) < r, f[y] == g[y]),
        has_lim_at(f, x, z),
    )
)
def has_lim_at_congr_near(l):
    f, g, x, z, r = l.fixes()
    l.unfold(has_lim_at)
    limit, positive, agreement = l.intros()
    eps = l.fix()
    tolerance = l.intro()
    radius, witness = l.obtain(l.specialize(limit, eps, tolerance))
    _, close = l.andE(witness)
    # Stay inside both the limit radius and the agreement radius.
    l.exists(If(radius <= r, radius, r))
    l.split()
    l.auto()
    y = l.fix()
    l.intros()
    l.specialize(agreement, y)
    l.specialize(close, y)
    l.auto()


@Theorem(
    ForAll(
        [f, g, d, x, r],
        has_deriv_at(g, d, x),
        r > 0,
        ForAll(y, dist(y, x) < r, f[y] == g[y]),
        has_deriv_at(f, d, x),
    )
)
def has_deriv_at_congr_near(l):
    """Derivatives only depend on values near the point."""
    f, g, d, x, r = l.fixes()
    derivative, positive, agreement = l.intros()
    l.have(f[x] == g[x], by=[dist_eq_zero(x, x)])
    l.have(ForAll(y, y != x, dist(y, x) < r, quot(f, x)[y] == quot(g, x)[y]))
    with l:
        point = l.fix()
        l.intros()
        l.specialize(agreement, point)
        l.auto()
    l.unfold(has_deriv_at, at=derivative)
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_congr_near(quot(f, x), quot(g, x), x, d, r)])


@Theorem(
    ForAll(
        [f, g, x, r],
        cont_within_at(g, plane, x),
        r > 0,
        ForAll(y, dist(y, x) < r, f[y] - f[x] == g[y] * (y - x)),
        has_deriv_at(f, g[x], x),
    )
)
def has_deriv_at_of_factorization_near(l):
    """A continuous factor of the increment near x gives the derivative."""
    f, g, x, r = l.fixes()
    continuous, positive, factorization = l.intros()
    l.have(has_lim_at(g, x, g[x]), by=[has_lim_at_of_cont(g, x)])
    quotient = quot(f, x)
    l.have(ForAll(y, y != x, dist(y, x) < r, quotient[y] == g[y]))
    with l:
        point = l.fix()
        l.intros()
        l.specialize(factorization, point)
        l.have(point - x != zero, by=[sub.defn(point, x)])
        l.auto(by=[mul_div_cancel(g[point], point - x)])
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_congr_near(quotient, g, x, g[x], r)])


one = Complex.C(1, 0)
minus_one = Complex.C(-1, 0)

# More coordinate ring identities, stated without hypotheses.
_neg_one_mul = ForAll(u, minus_one * u == -u).by(mul.defn, neg.defn)
_neg_sub = ForAll([u, v], v - u == minus_one * (u - v)).by(mul.defn, sub.defn)
_reassoc = ForAll(
    [p, q, s, c], p * (q * (minus_one * (s * c))) == (p * (q * (minus_one * s))) * c
).by(mul.defn)
_square_reassoc = ForAll(
    [p, u, v], (p * (p * v)) * (u * u) == (p * u) * ((p * u) * v)
).by(mul.defn)
_one_one = ForAll(v, one * (one * v) == v).by(mul.defn)


@Theorem(
    ForAll(
        [p, s, u, v, c],
        u != zero,
        v != zero,
        u - v == s * c,
        p == one / u,
        p - one / v == (p * ((one / v) * (minus_one * s))) * c,
    )
)
def _inv_increment(l):
    """1/g(y) - 1/g(x) factors through -s_g(y) / (g(y) g(x))."""
    p, s, u, v, c = l.fixes()
    l.intros()
    l.have(
        one / u - one / v == (one / u) * ((one / v) * (v - u)), by=[inv_sub_inv(u, v)]
    )
    l.have(v - u == minus_one * (s * c), by=[_neg_sub(u, v)])
    l.auto(by=[_reassoc(one / u, one / v, s, c)])


@Theorem(
    ForAll([v, e], v != zero, (one / v) * ((one / v) * (minus_one * e)) == -e / (v * v))
)
def _inv_deriv_value(l):
    v, e = l.fixes()
    l.intro()
    w = minus_one * e
    # Multiply through by v², which is nonzero.
    l.have(v * v != zero, by=[mul_ne_zero(v, v)])
    l.have((one / v) * v == one, by=[div_mul_cancel(one, v)])
    l.have(
        ((one / v) * ((one / v) * w)) * (v * v) == w,
        by=[_square_reassoc(one / v, v, w), _one_one(w)],
    )
    l.have(w == -e, by=[_neg_one_mul(e)])
    l.auto(by=[eq_div_of_mul_eq(v * v, (one / v) * ((one / v) * w), -e)])


@Theorem(
    ForAll(
        [g, e, x],
        has_deriv_at(g, e, x),
        g[x] != zero,
        has_deriv_at(Lambda(y, one / g[y]), -e / (g[x] * g[x]), x),
    )
)
def has_deriv_at_inv(l):
    """Bak & Newman Proposition 2.5, reciprocals."""
    g, e, x = l.fixes()
    derivative, nonzero = l.intros()
    sg = slope(g, x, e)
    reciprocal, c = Lambda(y, one / g[y]), one / g[x]
    scaled = Lambda(y, c * (minus_one * sg[y]))
    total = Lambda(y, reciprocal[y] * scaled[y])
    # The slope (1/g(y)) (1/g(x)) (-s_g(y)) is continuous at x ...
    continuous = l.have(
        cont_within_at(g, plane, x), by=[cont_within_at_of_has_deriv_at(g, e, x)]
    )
    l.have(cont_within_at(reciprocal, plane, x), by=[cont_within_at_inv(g, plane, x)])
    l.have(
        cont_within_at(sg, plane, x), by=[cont_within_at_slope_of_has_deriv_at(g, e, x)]
    )
    for k in (minus_one, c):
        l.have(
            cont_within_at(Lambda(y, k), plane, x),
            by=[cont_on_const(plane, k), cont_on.defn(Lambda(y, k), plane)],
        )
    negated = Lambda(y, minus_one * sg[y])
    l.have(
        cont_within_at(negated, plane, x),
        by=[cont_within_at_mul(Lambda(y, minus_one), sg, plane, x)],
    )
    l.have(
        cont_within_at(scaled, plane, x),
        by=[cont_within_at_mul(Lambda(y, c), negated, plane, x)],
    )
    l.have(
        cont_within_at(total, plane, x),
        by=[cont_within_at_mul(reciprocal, scaled, plane, x)],
    )
    # ... and factors the increment wherever g stays nonzero.
    radius, witness = l.obtain(
        l.specialize(exists_ne_zero_radius, g, plane, x, continuous, nonzero)
    )
    positive, near = l.andE(witness)
    l.have(
        ForAll(
            y, dist(y, x) < radius, reciprocal[y] - reciprocal[x] == total[y] * (y - x)
        )
    )
    with l:
        point = l.fix()
        l.intro()
        l.specialize(near, point)
        l.auto(
            by=[
                sub_eq_slope_mul(g, x, e, point),
                _inv_increment(one / g[point], sg[point], g[point], g[x], point - x),
            ]
        )
    l.have(total[x] == -e / (g[x] * g[x]), by=[_inv_deriv_value(g[x], e)])
    l.auto(by=[has_deriv_at_of_factorization_near(reciprocal, total, x, radius)])


_div_value_ring = ForAll(
    [d, p, q, u, v], (d * p + q * u) * (v * v) == (d * (p * v)) * v + q * (u * (v * v))
).by(add.defn, mul.defn)
_div_value_finish = ForAll([d, q, e, v], (d * one) * v + q * -e == d * v - q * e).by(
    add.defn, sub.defn, mul.defn, neg.defn
)


@Theorem(
    ForAll(
        [d, e, q, v],
        v != zero,
        d * (one / v) + q * (-e / (v * v)) == (d * v - q * e) / (v * v),
    )
)
def _div_deriv_value(l):
    d, e, q, v = l.fixes()
    l.intro()
    iv, w = one / v, -e / (v * v)
    # Multiply through by v², which is nonzero.
    l.have(v * v != zero, by=[mul_ne_zero(v, v)])
    l.have(iv * v == one, by=[div_mul_cancel(one, v)])
    l.have(w * (v * v) == -e, by=[div_mul_cancel(-e, v * v)])
    l.have(
        (d * iv + q * w) * (v * v) == d * v - q * e,
        by=[_div_value_ring(d, iv, q, w, v), _div_value_finish(d, q, e, v)],
    )
    l.auto(by=[eq_div_of_mul_eq(v * v, d * iv + q * w, d * v - q * e)])


@Theorem(
    ForAll(
        [f, g, d, e, x],
        has_deriv_at(f, d, x),
        has_deriv_at(g, e, x),
        g[x] != zero,
        has_deriv_at(Lambda(y, f[y] / g[y]), (d * g[x] - f[x] * e) / (g[x] * g[x]), x),
    )
)
def has_deriv_at_div(l):
    """Bak & Newman Proposition 2.5, quotients."""
    f, g, d, e, x = l.fixes()
    _, derivative, nonzero = l.intros()
    reciprocal = Lambda(y, one / g[y])
    product = Lambda(y, f[y] * reciprocal[y])
    # f / g is f times 1/g, differentiated by the product rule ...
    l.have(
        has_deriv_at(reciprocal, -e / (g[x] * g[x]), x), by=[has_deriv_at_inv(g, e, x)]
    )
    l.have(
        has_deriv_at(product, d * reciprocal[x] + f[x] * (-e / (g[x] * g[x])), x),
        by=[has_deriv_at_mul(f, reciprocal, d, -e / (g[x] * g[x]), x)],
    )
    l.have(
        d * reciprocal[x] + f[x] * (-e / (g[x] * g[x]))
        == (d * g[x] - f[x] * e) / (g[x] * g[x]),
        by=[_div_deriv_value(d, e, f[x], g[x])],
    )
    # ... and the two agree wherever g stays nonzero.
    continuous = l.have(
        cont_within_at(g, plane, x), by=[cont_within_at_of_has_deriv_at(g, e, x)]
    )
    radius, witness = l.obtain(
        l.specialize(exists_ne_zero_radius, g, plane, x, continuous, nonzero)
    )
    positive, near = l.andE(witness)
    quotient = Lambda(y, f[y] / g[y])
    l.have(ForAll(y, dist(y, x) < radius, quotient[y] == product[y]))
    with l:
        point = l.fix()
        l.intro()
        l.specialize(near, point)
        l.auto(by=[div_eq_mul_inv(f[point], g[point])])
    value = (d * g[x] - f[x] * e) / (g[x] * g[x])
    l.auto(by=[has_deriv_at_congr_near(quotient, product, value, x, radius)])
