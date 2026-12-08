"""Pointwise differentiation defined by the difference-quotient limit.

Linearity follows from the limit rules in `cont`, using that a limit at p ignores
the value at p (the quotient is 0/0 there). The chain rule goes through
Carathéodory's characterisation, which avoids dividing by f(x) - f(p).
"""

from kdrag import Proof, Theorem, define, prove
import kdrag.smt as smt
from kdrag.smt import (
    And,
    Const,
    Consts,
    Eq,
    Exists,
    ExprRef,
    ForAll,
    If,
    Implies,
    Lambda,
    Or,
    Reals,
    RealVal,
    Store,
)

from kdrag.theories.real import (
    RFun,
    abs,
    abs_mul,
    abs_neg,
    abs_triangle,
    cont_at,
    fmul,
    has_lim_at,
    min,
)
from kdrag.contrib.analysis._lift import lift_lemma
from kdrag.contrib.analysis.cont import (
    cont_at_comp,
    exists_ne_zero_near,
    has_lim_at_congr,
    has_lim_at_congr_near,
    has_lim_at_const,
    has_lim_at_div,
    has_lim_at_id,
    has_lim_at_unique,
)
from kdrag.theories.real.cont import (
    cont_at_update_of_has_lim_at,
    has_lim_at_of_cont_at,
    has_lim_at_add,
    has_lim_at_mul,
)

f, g = Consts("f g", RFun)
x, p, L, a, b, c = Reals("x p L a b c")
F = Const("F", RFun)
k, t, u, v, y, eps, delta = Reals("k t u v y eps delta")
lo, hi, d, q = Reals("lo hi d q")


# The single derivative predicate: derivative value first, then the base point.
has_deriv_at = define(
    "has_deriv_at",
    [f, a, p],
    has_lim_at(Lambda(x, (f[x] - f[p]) / (x - p)), p, a),
)


def quot(f, p):
    """The difference quotient of f at p."""
    return Lambda(x, (f[x] - f[p]) / (x - p))


@Theorem(ForAll([f, p, a, b], has_deriv_at(f, a, p), has_deriv_at(f, b, p), a == b))
def has_deriv_at_unique(l):
    """A function has at most one derivative value at a point."""
    f, p, a, b = l.fixes()
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_unique(quot(f, p), p, a, b)])


@Theorem(
    ForAll(
        [f, a, p],
        Eq(
            has_deriv_at(f, a, p),
            ForAll(
                eps,
                eps > 0,
                Exists(
                    delta,
                    delta > 0,
                    ForAll(
                        y,
                        abs(y - p) < delta,
                        abs(f[y] - f[p] - a * (y - p)) <= eps * abs(y - p),
                    ),
                ),
            ),
        ),
    )
)
def has_deriv_at_iff_remainder(l):
    """The linear-remainder estimate follows from, and characterizes, the limit."""
    f, a, p = l.fixes()
    l.unfold(has_deriv_at)
    l.split()
    # A strict quotient bound gives the non-strict remainder bound off p.
    h = l.intro()
    l.unfold(has_lim_at, at=h)
    h = l.top_goal().ctx[-1]
    e = l.fix()
    l.intro()
    positive = l.have(RealVal(0) < e, by=[])
    d, _ = l.obtain(l.specialize(h, e, positive))
    l.split(at=0)
    near = l.top_goal().ctx[1]
    l.exists(d)
    l.split()
    l.auto()
    z = l.fix()
    l.intro()
    l.cases(z == p)
    l.auto(by=[abs.defn(0)])
    l.have(abs(quot(f, p)[z] - a) < e, by=[abs.defn(z - p)])
    l.clear(near)
    l.have((quot(f, p)[z] - a) * (z - p) == f[z] - f[p] - a * (z - p), by=[])
    l.auto(by=[abs_mul(quot(f, p)[z] - a, z - p), abs.defn(z - p)])
    # Conversely, use half epsilon to turn <= into < after division.
    h = l.intro()
    l.unfold(has_lim_at)
    e = l.fix()
    l.intro()
    positive = l.have(e / 2 > 0, by=[])
    d, _ = l.obtain(l.specialize(h, e / 2, positive))
    l.split(at=0)
    near = l.top_goal().ctx[1]
    l.exists(d)
    l.split()
    l.auto()
    z = l.fix()
    l.intros()
    l.have(abs(f[z] - f[p] - a * (z - p)) <= e / 2 * abs(z - p), by=[])
    l.clear(near)
    l.have(
        (quot(f, p)[z] - a) * (z - p) == f[z] - f[p] - a * (z - p), by=[abs.defn(z - p)]
    )
    l.have(
        abs(quot(f, p)[z] - a) * abs(z - p) == abs(f[z] - f[p] - a * (z - p)),
        by=[abs_mul(quot(f, p)[z] - a, z - p)],
    )
    l.auto(by=[abs.defn(z - p)])


@Theorem(
    ForAll(
        [f, a, p, c],
        has_deriv_at(f, a, p),
        has_deriv_at(Lambda(x, f[x] - c * x), a - c, p),
    )
)
def has_deriv_at_sub_linear(l):
    """Subtracting x ↦ c*x subtracts c from the derivative."""
    f, a, p, c = l.fixes()
    l.rw(has_deriv_at_iff_remainder(f, a, p))
    l.rw(has_deriv_at_iff_remainder(Lambda(x, f[x] - c * x), a - c, p))
    differentiable = l.intro()
    eps = l.fix()
    positive = l.intro()
    radius, witness = l.obtain(l.specialize(differentiable, eps, positive))
    _, estimate = l.andE(witness)
    # Subtracting a line leaves the linear remainder unchanged.
    l.exists(radius)
    l.split()
    l.auto()
    point = l.fix()
    l.intro()
    l.specialize(estimate, point)
    l.auto()


@Theorem(ForAll([c, p], has_deriv_at(Lambda(x, c), 0, p)))
def has_deriv_at_const(l):
    c, p = l.fixes()
    l.unfold(has_deriv_at)
    # The quotient (c - c) / (x - p) is 0 away from p.
    zero = Lambda(x, RealVal(0))
    l.auto(
        by=[has_lim_at_congr(zero, quot(Lambda(x, c), p), p, 0), has_lim_at_const(0, p)]
    )


@Theorem(ForAll([p], has_deriv_at(Lambda(x, x), 1, p)))
def has_deriv_at_id(l):
    p = l.fix()
    l.unfold(has_deriv_at)
    # The quotient (x - p) / (x - p) is 1 away from p.
    one = Lambda(x, RealVal(1))
    l.auto(
        by=[has_lim_at_congr(one, quot(Lambda(x, x), p), p, 1), has_lim_at_const(1, p)]
    )


@Theorem(
    ForAll(
        [f, g, p, a, b],
        has_deriv_at(f, a, p),
        has_deriv_at(g, b, p),
        has_deriv_at(f + g, a + b, p),
    )
)
def has_deriv_at_add(l):
    f, g, p, a, b = l.fixes()
    l.intros()
    l.unfold(has_deriv_at)
    qf, qg = quot(f, p), quot(g, p)
    l.have(has_lim_at(qf, p, a), by=[has_deriv_at.defn(f, a, p)])
    l.have(has_lim_at(qg, p, b), by=[has_deriv_at.defn(g, b, p)])
    l.have(has_lim_at(qf + qg, p, a + b), by=[has_lim_at_add(qf, qg, p, a, b)])
    # The quotient of f + g is the sum of the quotients away from p.
    l.auto(by=[has_lim_at_congr(qf + qg, quot(f + g, p), p, a + b)])


@Theorem(
    ForAll(
        [f, g, p, a, b],
        has_deriv_at(f, a, p),
        has_deriv_at(g, b, p),
        has_deriv_at(Lambda(x, f[x] - g[x]), a - b, p),
    )
)
def has_deriv_at_sub(l):
    """Subtract the two linear approximations and bound their remainders."""
    f, g, p, a, b = l.fixes()
    l.rw(has_deriv_at_iff_remainder(f, a, p))
    l.rw(has_deriv_at_iff_remainder(g, b, p))
    l.rw(has_deriv_at_iff_remainder(Lambda(x, f[x] - g[x]), a - b, p))
    hf, hg = l.intros()
    error = l.fix()
    l.intro()
    positive = l.have(error / 2 > 0, by=[])
    rf, wf = l.obtain(l.specialize(hf, error / 2, positive))
    rg, wg = l.obtain(l.specialize(hg, error / 2, positive))
    _, near_f = l.andE(wf)
    _, near_g = l.andE(wg)
    radius = min(rf, rg)
    l.exists(radius)
    l.split()
    l.auto(by=[min.defn(rf, rg)])
    point = l.fix()
    l.intro()
    l.specialize(near_f, point)
    l.specialize(near_g, point)
    ef = f[point] - f[p] - a * (point - p)
    eg = g[point] - g[p] - b * (point - p)
    l.auto(by=[min.defn(rf, rg), abs_triangle(ef, eg, 0), abs_neg(0 - eg)])


@Theorem(
    ForAll(
        [c, f, p, a],
        has_deriv_at(f, a, p),
        has_deriv_at(Lambda(x, c * f[x]), c * a, p),
    )
)
def has_deriv_at_const_mul(l):
    c, f, p, a = l.fixes()
    l.intro()
    l.unfold(has_deriv_at)
    qf, cf = quot(f, p), Lambda(x, c)
    l.have(has_lim_at(qf, p, a), by=[has_deriv_at.defn(f, a, p)])
    l.have(
        has_lim_at(cf * qf, p, c * a),
        by=[has_lim_at_mul(cf, qf, p, c, a), has_lim_at_const(c, p)],
    )
    # c times the quotient of f is the quotient of c * f away from p.
    target = quot(Lambda(x, c * f[x]), p)
    congr = ForAll(x, x != p, (cf * qf)[x] == target[x])
    # Isolate the rational identity from the quantified limit hypotheses.
    l.have(congr, by=[prove(congr, by=[fmul.defn])])
    l.auto(by=[has_lim_at_congr(cf * qf, target, p, c * a)])


# Carathéodory: f is differentiable at p with derivative a iff
# f(x) - f(p) = slope(x) * (x - p) for a slope continuous at p with slope(p) = a.


def slope(f, p, a):
    """The difference quotient of f at p, patched to a at p."""
    return Store(quot(f, p), p, a)


@Theorem(ForAll([f, p, a, x], f[x] - f[p] == slope(f, p, a)[x] * (x - p)))
def sub_eq_slope_mul(l):
    l.fixes()
    l.auto()


@Theorem(ForAll([f, p, a], has_deriv_at(f, a, p), cont_at(slope(f, p, a), p)))
def cont_at_slope_of_has_deriv_at(l):
    f, p, a = l.fixes()
    l.intro()
    l.auto(
        by=[has_deriv_at.defn(f, a, p), cont_at_update_of_has_lim_at(quot(f, p), p, a)]
    )


@Theorem(ForAll([f, p, a], has_deriv_at(f, a, p), cont_at(f, p)))
def cont_at_of_has_deriv_at(l):
    """A differentiable function is continuous."""
    f, p, a = l.fixes()
    l.intro()
    s, lin, fp = slope(f, p, a), Lambda(x, x - p), Lambda(x, f[p])
    # The slope tends to a and x - p tends to 0 ...
    l.have(
        has_lim_at(s, p, a),
        by=[has_lim_at_of_cont_at(s, p), cont_at_slope_of_has_deriv_at(f, p, a)],
    )
    l.have(
        has_lim_at(lin, p, 0),
        by=[
            has_lim_at_add(Lambda(x, x), Lambda(x, -p), p, p, -p),
            has_lim_at_id(p),
            has_lim_at_const(-p, p),
            has_lim_at_congr(Lambda(x, x + -p), lin, p, 0),
        ],
    )
    # ... so f = f(p) + slope * (x - p) tends to f(p).
    l.have(has_lim_at(s * lin, p, 0), by=[has_lim_at_mul(s, lin, p, a, 0)])
    l.have(
        has_lim_at(fp + s * lin, p, f[p]),
        by=[has_lim_at_add(fp, s * lin, p, f[p], 0), has_lim_at_const(f[p], p)],
    )
    # Check the extensional identity without the quantified limit hypotheses.
    identity = prove(fp + s * lin == f, by=[fmul.defn])
    l.have(fp + s * lin == f, by=[identity])
    l.have(has_lim_at(f, p, f[p]), by=[])
    l.have(Store(f, p, f[p]) == f, by=[])
    l.auto(by=[cont_at_update_of_has_lim_at(f, p, f[p])])


df, dg, w, z = Reals("df dg w z")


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
    """The product rule for real functions."""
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
            by=[fmul.defn(qf, g), fmul.defn(const, qg)],
        )
        l.have(
            quot(f * g, p)[t] == (f[t] * g[t] - f[p] * g[p]) / (t - p),
            by=[fmul.defn(f, g)],
        )
        l.auto(by=[_quotient_mul_algebra(f[t], f[p], g[t], g[p], t, p)])

    l.have(has_deriv_at(g, dg, p), by=[has_deriv_at.defn(g, dg, p)])
    l.have(cont_at(g, p), by=[cont_at_of_has_deriv_at(g, p, dg)])
    l.have(
        has_lim_at(left, p, df * g[p]),
        by=[has_lim_at_of_cont_at(g, p), has_lim_at_mul(qf, g, p, df, g[p])],
    )
    l.have(
        has_lim_at(right, p, f[p] * dg),
        by=[has_lim_at_const(f[p], p), has_lim_at_mul(const, qg, p, f[p], dg)],
    )
    l.auto(
        by=[
            has_lim_at_add(left, right, p, df * g[p], f[p] * dg),
            has_lim_at_congr(left + right, quot(f * g, p), p, total),
        ]
    )


@Theorem(
    ForAll(
        [f, g, p, a, b, x],
        x != p,
        quot(Lambda(x, g[f[x]]), p)[x] == slope(g, f[p], b)[f[x]] * slope(f, p, a)[x],
    )
)
def quot_comp_eq(l):
    """Away from p, the quotient of g ∘ f factors through the two slopes."""
    f, g, p, a, b, x = l.fixes()
    l.intro()
    l.auto(by=[sub_eq_slope_mul(f, p, a, x), sub_eq_slope_mul(g, f[p], b, f[x])])


@Theorem(
    ForAll(
        [f, g, p, a, b],
        has_deriv_at(f, a, p),
        has_deriv_at(g, b, f[p]),
        has_deriv_at(Lambda(x, g[f[x]]), b * a, p),
    )
)
def has_deriv_at_comp(l):
    """The chain rule."""
    f, g, p, a, b = l.fixes()
    l.intros()
    sf, sg = slope(f, p, a), slope(g, f[p], b)
    sgf = Lambda(x, sg[f[x]])
    # sg(f x) tends to sg(f p) = b, since f is continuous and sg continuous at f(p).
    l.have(cont_at(f, p), by=[cont_at_of_has_deriv_at(f, p, a)])
    l.have(cont_at(sg, f[p]), by=[cont_at_slope_of_has_deriv_at(g, f[p], b)])
    l.have(cont_at(sgf, p), by=[cont_at_comp(f, sg, p)])
    l.have(has_lim_at(sgf, p, b), by=[has_lim_at_of_cont_at(sgf, p)])
    # sf tends to a.
    l.have(
        has_lim_at(sf, p, a),
        by=[has_lim_at_of_cont_at(sf, p), cont_at_slope_of_has_deriv_at(f, p, a)],
    )
    l.have(has_lim_at(sgf * sf, p, b * a), by=[has_lim_at_mul(sgf, sf, p, b, a)])
    # Prove the pointwise identity before transporting the product limit.
    target = quot(Lambda(x, g[f[x]]), p)
    l.have(ForAll(x, x != p, (sgf * sf)[x] == target[x]))
    z = l.fix()
    l.intro()
    l.auto(by=[fmul.defn(sgf, sf), quot_comp_eq(f, g, p, a, b, z)])
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_congr(sgf * sf, target, p, b * a)])


def straddles(F, k, t, delta, eps) -> smt.BoolRef:
    """Every interval around `t` inside the `delta` ball is within `eps` of slope `k`."""
    return ForAll(
        [u, v],
        t - delta < u,
        u <= t,
        t <= v,
        v < t + delta,
        abs(F[v] - F[u] - k * (v - u)) <= eps * (v - u),
    )


@Theorem(
    ForAll(
        [F, k, t, eps],
        has_deriv_at(F, k, t),
        eps > 0,
        Exists(delta, delta > 0, straddles(F, k, t, delta, eps)),
    )
)
def straddle_of_has_deriv_at(l):
    F, k, t, eps = l.fixes()
    l.rw(has_deriv_at_iff_remainder)
    h = l.intro()
    l.intro()
    positive = l.have(eps / 2 > 0, by=[])
    r, witness = l.obtain(l.specialize(h, eps / 2, positive))
    _, near = l.andE(witness)
    l.exists(r)
    l.split()
    l.assumption()
    u, v = l.fixes()
    l.intros()
    # Split [u, v] at t and compare each half with the tangent line at t.
    l.have(abs(F[u] - F[t] - k * (u - t)) <= eps / 2 * abs(u - t), by=[abs.defn(u - t)])
    l.have(abs(F[v] - F[t] - k * (v - t)) <= eps / 2 * abs(v - t), by=[abs.defn(v - t)])
    l.clear(near)
    l.auto(
        by=[
            abs.defn(u - t),
            abs.defn(v - t),
            abs.defn(F[v] - F[u] - k * (v - u)),
            abs.defn(F[u] - F[t] - k * (u - t)),
            abs.defn(F[v] - F[t] - k * (v - t)),
        ]
    )


def _between(p, x, q):
    return Or(And(p < x, x < q), And(q < x, x < p))


def _nearby_value(f, d, p, q, x):
    return And(
        _between(p, x, q),
        Implies(d * (q - p) < 0, f[x] < f[p]),
        Implies(d * (q - p) > 0, f[p] < f[x]),
    )


@Theorem(
    ForAll(
        [f, d, p, q],
        has_deriv_at(f, d, p),
        d != 0,
        p != q,
        Exists(x, _nearby_value(f, d, p, q, x)),
    )
)
def exists_nearby_value_in_derivative_direction(l):
    """A short step toward q changes the value in the direction of d * (q - p)."""
    f, d, p, q = l.fixes()
    l.rw(has_deriv_at_iff_remainder(f, d, p))
    differentiable, _, _ = l.intros()
    error = abs(d) / 2
    positive = l.have(error > 0, by=[abs.defn(d)])
    radius, witness = l.obtain(l.specialize(differentiable, error, positive))
    _, estimate = l.andE(witness)

    # Move a short distance toward q, staying strictly between p and q.
    extent = abs(q - p)
    step = min(radius, extent) / 2
    nearby = l.have(Exists(x, _between(p, x, q), abs(x - p) < radius))
    point = p + If(p < q, step, -step)
    l.exists(point)
    l.auto(
        by=[
            abs.defn(q - p),
            min.defn(radius, extent),
            abs.defn(point - p),
        ]
    )
    point, _ = l.obtain(nearby)
    l.specialize(estimate, point)
    l.exists(point)
    l.auto(
        by=[
            abs.defn(d),
            abs.defn(point - p),
            abs.defn(f[point] - f[p] - d * (point - p)),
        ]
    )


@Theorem(
    ForAll(
        [f, a, p, lo, hi],
        lo < p,
        p < hi,
        has_deriv_at(f, a, p),
        Or(
            ForAll(x, lo < x, x < hi, f[x] <= f[p]),
            ForAll(x, lo < x, x < hi, f[p] <= f[x]),
        ),
        a == 0,
    )
)
def deriv_eq_zero_of_interior_extremum(l):
    """Abbott 5.2.6, the interior extremum theorem."""
    f, a, p, lo, hi = l.fixes()
    _, _, _, extremum = l.intros()
    l.contra()

    # A nonzero derivative gives a higher value on one side and a lower value on the other.
    left, _ = l.obtain(
        l.have(
            Exists(x, _nearby_value(f, a, p, lo, x)),
            by=[exists_nearby_value_in_derivative_direction(f, a, p, lo)],
        )
    )
    right, _ = l.obtain(
        l.have(
            Exists(x, _nearby_value(f, a, p, hi, x)),
            by=[exists_nearby_value_in_derivative_direction(f, a, p, hi)],
        )
    )
    maximum, minimum = extremum.children()
    l.cases(maximum, minimum)
    for bound in (maximum, minimum):
        with l.case(bound):
            l.specialize(bound, left, keep=True)
            l.specialize(bound, right)
            l.auto()


@Theorem(ForAll(x, has_deriv_at(Lambda(t, t * t), 2 * x, x)))
def has_deriv_at_sq(l):
    x = l.fix()
    l.rw(has_deriv_at_iff_remainder)
    eps = l.fix()
    l.intro()
    # The error is (y - x)^2, so delta = eps works.
    l.exists(eps)
    l.split()
    l.auto()
    y = l.fix()
    l.intro()
    l.have(y * y - x * x - 2 * x * (y - x) == (y - x) * (y - x), by=[])
    l.auto(by=[abs.defn(y - x), abs.defn((y - x) * (y - x)), abs_mul(y - x, y - x)])


_inv_quot_eq = prove(
    ForAll(
        [u, v, t],
        u != 0,
        v != 0,
        t != 0,
        (1 / u - 1 / v) / t == ((-1 * u - -1 * v) / t) / (u * v),
    )
)


@Theorem(
    ForAll(
        [g, b, p],
        has_deriv_at(g, b, p),
        g[p] != 0,
        has_deriv_at(Lambda(x, 1 / g[x]), -b / (g[p] * g[p]), p),
    )
)
def has_deriv_at_inv(l):
    """Reciprocal rule: (1/g)' = -g'/g^2 where g is nonzero."""
    g, b, p = l.fixes()
    hg, nonzero = l.intros()
    # g stays nonzero on an interval around p.
    l.have(cont_at(g, p), by=[cont_at_of_has_deriv_at(g, p, b)])
    r, near = l.obtain(
        Exists(d, d > 0, ForAll(x, abs(x - p) < d, g[x] != 0)),
        by=[exists_ne_zero_near(g, p)],
    )
    l.split(at=near)
    _, near = near.children()
    # The difference quotient of 1/g is N/M off p, with N -> -b and M -> g(p)^2.
    neg = Lambda(x, -1 * g[x])
    N = quot(neg, p)
    l.have(
        has_lim_at(N, p, -1 * b),
        by=[has_deriv_at_const_mul(-1, g, p, b), has_deriv_at.defn(neg, -1 * b, p)],
    )
    K = Lambda(x, g[p])
    M = fmul(g, K)
    l.have(
        has_lim_at(M, p, g[p] * g[p]),
        by=[
            has_lim_at_mul(g, K, p, g[p], g[p]),
            has_lim_at_of_cont_at(g, p),
            has_lim_at_const(g[p], p),
        ],
    )
    l.have(g[p] * g[p] != 0, by=[])
    ratio = Lambda(x, N[x] / M[x])
    limit = -1 * b / (g[p] * g[p])
    l.have(
        has_lim_at(ratio, p, limit), by=[has_lim_at_div(N, M, p, -1 * b, g[p] * g[p])]
    )
    inv = Lambda(x, 1 / g[x])
    l.have(
        ForAll(x, RealVal(0) < abs(x - p), abs(x - p) < r, ratio[x] == quot(inv, p)[x])
    )
    with l:
        z = l.fix()
        l.intros()
        l.specialize(near, z)
        l.auto(by=[_inv_quot_eq(g[z], g[p], z - p), fmul.defn(g, K), abs.defn(z - p)])
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_congr_near(ratio, quot(inv, p), p, limit, r)])


@Theorem(
    ForAll(
        [f, g, a, p, d],
        d > 0,
        ForAll(x, abs(x - p) < d, f[x] == g[x]),
        has_deriv_at(f, a, p),
        has_deriv_at(g, a, p),
    )
)
def has_deriv_at_congr_near(l):
    """A derivative at p only depends on values near p."""
    f, g, a, p, d = l.fixes()
    l.intros()
    l.have(
        ForAll(
            x, RealVal(0) < abs(x - p), abs(x - p) < d, quot(f, p)[x] == quot(g, p)[x]
        )
    )
    with l:
        l.fix()
        l.intros()
        l.auto(by=[abs.defn(0)])
    l.unfold(has_deriv_at)
    l.auto(
        by=[
            has_deriv_at.defn(f, a, p),
            has_lim_at_congr_near(quot(f, p), quot(g, p), p, a, d),
        ]
    )


@Theorem(
    ForAll(
        [f, g, p, a, b],
        has_deriv_at(f, a, p),
        has_deriv_at(g, b, p),
        g[p] != 0,
        has_deriv_at(Lambda(x, f[x] / g[x]), (a * g[p] - f[p] * b) / (g[p] * g[p]), p),
    )
)
def has_deriv_at_div(l):
    """Quotient rule, from the product rule for f * (1/g) near p."""
    f, g, p, a, b = l.fixes()
    l.intros()
    inv = Lambda(x, 1 / g[x])
    dinv = -b / (g[p] * g[p])
    l.have(has_deriv_at(inv, dinv, p), by=[has_deriv_at_inv(g, b, p)])
    prod = fmul(f, inv)
    dprod = a * inv[p] + f[p] * dinv
    l.have(has_deriv_at(prod, dprod, p), by=[has_deriv_at_mul(f, inv, p, a, dinv)])
    # f * (1/g) agrees with f / g wherever g is nonzero, which holds near p.
    l.have(cont_at(g, p), by=[cont_at_of_has_deriv_at(g, p, b)])
    r, near = l.obtain(
        Exists(d, d > 0, ForAll(x, abs(x - p) < d, g[x] != 0)),
        by=[exists_ne_zero_near(g, p)],
    )
    l.split(at=near)
    quotient = Lambda(x, f[x] / g[x])
    l.have(ForAll(x, abs(x - p) < r, prod[x] == quotient[x]), by=[fmul.defn(f, inv)])
    l.have(dprod == (a * g[p] - f[p] * b) / (g[p] * g[p]), by=[])
    l.auto(by=[has_deriv_at_congr_near(prod, quotient, dprod, p, r)])


def deriv_lemma(e: ExprRef, x: ExprRef, by: list[Proof] = []) -> Proof:
    """
    Prove `has_deriv_at(Lambda(x, e), d, p)` at every point `p`, computing `d`.

    Recurse through sums, differences, constant multiples, products,
    quotients (with the side condition that the denominator is nonzero at
    `p`), numeral powers and compositions. Facts in `by` such as
    `ForAll(q, has_deriv_at(Lambda(s, h(s)), d(q), q))` handle applications
    `h(u)`; their premises become side conditions. Every other atom and every
    function variable gets a premise with a fresh derivative.

    >>> x = smt.Real("x")
    >>> deriv_lemma(3 * x**2 + 5 * x - 7, x)
    |= ForAll(p!..., has_deriv_at(Lambda(x, 3*x**2 + 5*x - 7), 5 + 6*p!..., p!...))
    >>> deriv_lemma(1 / x, x)
    |= ForAll(p!...,
           Implies(p!... != 0,
                   has_deriv_at(Lambda(x, 1/x), -1/(p!...*p!...), p!...)))
    >>> deriv_lemma(g[x * x], x)
    |= ForAll([p!..., D!...],
           Implies(has_deriv_at(g, D!..., p!...*p!...),
                   has_deriv_at(Lambda(x, g[x*x]), 2*D!...*p!..., p!...)))
    """
    rules = {
        "const": has_deriv_at_const,
        "id": has_deriv_at_id,
        "add": has_deriv_at_add,
        "sub": has_deriv_at_sub,
        "smul": has_deriv_at_const_mul,
        "mul": has_deriv_at_mul,
        "comp": has_deriv_at_comp,
        "div": has_deriv_at_div,
    }
    return lift_lemma(has_deriv_at, rules, e, x, by=by, defns=[fmul.defn])
