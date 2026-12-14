"""Explicit continuity witnesses and Bridger-style lower slope bounds."""

from kdrag import Theorem, define
from kdrag.smt import And, Const, ForAll, Lambda, Reals
import kdrag.real as R
from kdrag.contrib.analysis.cont import (
    uniform_cont_on,
    f,
    A,
    _has_uniform_radius,
    lipschitz_on,
)

mu = Const("mu", R.RFun)
x, y, k, e, b = Reals("x y k e b")
has_lipschitz_on = define(
    "canalysis.has_lipschitz_on",
    [f, A, k],
    And(k > 0, ForAll([x, y], A[x], A[y], R.abs(f[x] - f[y]) <= k * R.abs(x - y))),
)
has_modulus_on = define(
    "canalysis.has_modulus_on",
    [f, A, mu],
    ForAll(
        e,
        e > 0,
        And(
            mu[e] > 0,
            ForAll([x, y], A[x], A[y], R.abs(x - y) < mu[e], R.abs(f[x] - f[y]) < e),
        ),
    ),
)
lower_slope_on = define(
    "canalysis.lower_slope_on",
    [f, A, k],
    And(k > 0, ForAll([x, y], A[x], A[y], x <= y, k * (y - x) <= f[y] - f[x])),
)


@Theorem(ForAll([f, A, k], has_lipschitz_on(f, A, k), lipschitz_on(f, A)))
def forget_lipschitz(l):
    _, _, K = l.fixes()
    l.unfold(has_lipschitz_on, lipschitz_on)
    l.intro()
    l.exists(K)
    l.auto()


@Theorem(
    ForAll([f, A, k], has_lipschitz_on(f, A, k), has_modulus_on(f, A, Lambda(e, e / k)))
)
def lipschitz_modulus(l):
    _, _, K = l.fixes()
    l.unfold(has_lipschitz_on, has_modulus_on)
    _, bound = l.andE(l.intro())
    l.fix()
    l.intro()
    l.split()
    l.auto()
    u, v = l.fixes()
    l.intros()
    l.specialize(bound, u, v)
    l.auto()


@Theorem(ForAll([f, A, mu], has_modulus_on(f, A, mu), uniform_cont_on(f, A)))
def forget_modulus(l):
    _, _, m = l.fixes()
    l.unfold(has_modulus_on, uniform_cont_on)
    h = l.intro()
    eps = l.fix()
    l.intro()
    l.unfold(_has_uniform_radius)
    l.exists(m[eps])
    l.specialize(h, eps)
    l.auto()


@Theorem(
    ForAll(
        [f, A, k, x, y, b, e],
        lower_slope_on(f, A, k),
        A[x],
        A[y],
        f[y] == b,
        R.abs(f[x] - b) <= e,
        R.icc(x - e / k, x + e / k)[y],
    )
)
def inverse_residual(l):
    """Enclose any solution y using a trial point x and a residual bound."""
    F, _, K, u, v, B, E = l.fixes()
    l.unfold(lower_slope_on)
    _, slope = l.andE(l.intro())
    l.intros()
    l.auto(by=[R.icc.defn(u - E / K, u + E / K), R.abs.defn(F[u] - B)])


@Theorem(has_modulus_on(Lambda(x, R.sqrt(x)), Lambda(x, x >= 0), Lambda(e, e * e)))
def sqrt_modulus(l):
    l.unfold(has_modulus_on)
    l.fix()
    l.intro()
    l.split()
    l.auto()
    u, v = l.fixes()
    l.intros()
    a, b = R.sqrt(u), R.sqrt(v)
    d = a - b
    l.have(
        d * d <= R.abs(u - v),
        by=[
            R.sqrt_pos(u),
            R.sqrt_pos(v),
            R.sqr_sqrt(u),
            R.sqr_sqrt(v),
            R.sqr.defn(a),
            R.sqr.defn(b),
            R.abs.defn(u - v),
        ],
    )
    l.auto(by=[R.abs.defn(d)])


g = Const("g", R.RFun)
nu = Const("nu", R.RFun)
B = Const("B", A.sort())


@Theorem(
    ForAll(
        [f, g, A, B, mu, nu],
        has_modulus_on(f, A, mu),
        has_modulus_on(g, B, nu),
        ForAll(x, A[x], B[f[x]]),
        has_modulus_on(Lambda(x, g[f[x]]), A, Lambda(e, mu[nu[e]])),
    )
)
def modulus_comp(l):
    F, G, D, C, M, N = l.fixes()
    l.unfold(has_modulus_on)
    hf, hg, _ = l.intros()
    eps = l.fix()
    l.intro()
    l.specialize(hg, eps)
    l.specialize(hf, N[eps])
    l.split()
    l.auto()
    l.fixes()
    l.intros()
    l.auto()


@Theorem(
    ForAll(
        [f, A, k, x, y],
        lower_slope_on(f, A, k),
        A[x],
        A[y],
        R.abs(x - y) <= R.abs(f[x] - f[y]) / k,
    )
)
def inverse_lipschitz(l):
    """The inverse on the image has Lipschitz bound 1/k."""
    F, _, K, u, v = l.fixes()
    l.unfold(lower_slope_on)
    _, slope = l.andE(l.intro())
    l.intros()
    l.auto(by=[R.abs.defn(u - v), R.abs.defn(F[u] - F[v])])
