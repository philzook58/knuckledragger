"""
The derivative (Goldblatt §8.1).

`contrib.analysis.deriv.has_deriv_at(f, a, p)` is the limit of the difference
quotient, so its nonstandard form is §7.3 applied to that quotient.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem
from kdrag.smt import (
    And,
    Const,
    ForAll,
    If,
    Implies,
    Int,
    Lambda,
    Not,
    Or,
    Real,
    RealVal,
    ToInt,
    ToReal,
)
from kdrag.theories.real import RFun, cont_at, fmul
from kdrag.contrib.analysis.deriv import has_deriv_at, quot

from .hyperreal import X, epsilon, heq, hle, star_of, starfun
from .hlim import cont_at_iff_approx, has_lim_at_iff_approx
from .nsa import (
    _ring,
    approx,
    infinitesimal,
    infinitesimal_epsilon,
    infinitesimal_neg,
    le_st_of_hle,
    st_le_of_hle,
    is_st,
    is_st_add,
    is_st_mul,
    is_st_of_heq,
    is_st_star_of,
    is_st_unique,
)
from .transfer import almost_all, by_transfer, transfer, transfer_from

f = Const("f", RFun)
a, p, x = Real("a"), Real("p"), Real("x")


@Theorem(
    ForAll(
        [f, a, p],
        smt.Eq(
            has_deriv_at(f, a, p),
            ForAll(
                X,
                Implies(
                    And(approx(X, star_of(p)), Not(heq(X, star_of(p)))),
                    approx(starfun(quot(f, p), X), star_of(a)),
                ),
            ),
        ),
    )
)
def has_deriv_at_iff_approx(l):
    """Theorem 8.1.1 (Isabelle `NSDERIV_DERIV_iff`): a is the derivative iff
    every difference quotient at a point infinitely close to p is ≈ a."""
    f, a, p = l.fixes()
    l.unfold(has_deriv_at)
    l.auto(by=[has_lim_at_iff_approx(quot(f, p), p, a)])


# Comparisons with contrib.analysis.deriv (`_ns`): same statements, proofs by
# shadows. Each algebraic identity holds pointwise off p, so it transfers to
# an heq that holds almost everywhere.
g = Const("g", RFun)
df, dg, b = Real("df"), Real("dg"), Real("b")


def _off_p(p, stmt):
    """`stmt(X)` for every X not equal to p, as a star sentence."""
    return ForAll(X, Implies(Not(heq(X, star_of(p))), stmt(X)))


def _quot_at(f, p, X):
    return starfun(quot(f, p), X)


@Theorem(ForAll([f, p, a], has_deriv_at(f, a, p), cont_at(f, p)))
def cont_at_of_has_deriv_at_ns(l):
    """Theorem 8.2.1: f(X) = f(p) + X·q(X) - p·q(X), and q(X) ≈ a."""
    f, p, a = l.fixes()
    l.intro()
    l.rw(cont_at_iff_approx(f, p))
    X = l.fix()
    l.intro()
    fX, fp, qX = starfun(f, X), star_of(f[p]), _quot_at(f, p, X)
    l.have(is_st(X, p), by=[is_st.defn(X, p)])
    l.cases(heq(X, star_of(p)))
    # At p (almost everywhere), f(X) = f(p).
    at_p = ForAll(X, Implies(heq(X, star_of(p)), heq(starfun(f, X), fp)))
    l.auto(
        by=[
            by_transfer(at_p),
            is_st_star_of(f[p]),
            is_st_of_heq(fX, fp, f[p]),
            is_st.defn(fX, f[p]),
        ]
    )
    # Off p, expand with the difference quotient.
    expand = _off_p(
        p,
        lambda X: heq(
            starfun(f, X),
            fp + X * _quot_at(f, p, X) + star_of(-p) * _quot_at(f, p, X),
        ),
    )
    l.have(is_st(qX, a), by=[has_deriv_at_iff_approx(f, a, p), is_st.defn(qX, a)])
    l.auto(
        by=[
            by_transfer(expand),
            is_st_star_of(f[p]),
            is_st_star_of(-p),
            is_st_mul(X, qX, p, a),
            is_st_mul(star_of(-p), qX, -p, a),
            is_st_add(fp, X * qX, f[p], p * a),
            is_st_add(fp + X * qX, star_of(-p) * qX, f[p] + p * a, -p * a),
            is_st_of_heq(fX, fp + X * qX + star_of(-p) * qX, f[p]),
            is_st.defn(fX, f[p]),
        ]
    )


u, v, w, z = Real("u"), Real("v"), Real("w"), Real("z")


@Theorem(
    ForAll(
        [u, v, w, z, x, p],
        x != p,
        (u * v - w * z) / (x - p) == ((u - w) / (x - p)) * v + w * ((v - z) / (x - p)),
    )
)
def _quot_mul_algebra(l):
    """The product quotient splits, with the denominator kept away from 0."""
    u, v, w, z, x, p = l.fixes()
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
def has_deriv_at_mul_ns(l):
    """§8.3, the product rule: off p the quotient of fg is q_f·g + f(p)·q_g;
    take shadows."""
    f, g, p, df, dg = l.fixes()
    l.intros()
    l.rw(has_deriv_at_iff_approx(f * g, df * g[p] + f[p] * dg, p))
    X = l.fix()
    l.intro()
    qf, qg, gX, fp = _quot_at(f, p, X), _quot_at(g, p, X), starfun(g, X), star_of(f[p])
    split = _off_p(
        p,
        lambda X: heq(
            _quot_at(f * g, p, X),
            _quot_at(f, p, X) * starfun(g, X) + fp * _quot_at(g, p, X),
        ),
    )
    l.have(is_st(qf, df), by=[has_deriv_at_iff_approx(f, df, p), is_st.defn(qf, df)])
    l.have(is_st(qg, dg), by=[has_deriv_at_iff_approx(g, dg, p), is_st.defn(qg, dg)])
    l.have(
        is_st(gX, g[p]),
        by=[
            cont_at_of_has_deriv_at_ns(g, p, dg),
            cont_at_iff_approx(g, p),
            is_st.defn(gX, g[p]),
        ],
    )
    target = df * g[p] + f[p] * dg
    # The standard side of the split, pointwise.
    ls = kd.Lemma(transfer(split).thm.arg(1))
    x0 = ls.fix()
    ls.intro()
    ls.unfold(fmul)
    ls.auto(by=[_quot_mul_algebra(f[x0], g[x0], f[p], g[p], x0, p)])
    l.auto(
        by=[
            transfer_from(split, ls.qed()),
            is_st_star_of(f[p]),
            is_st_mul(qf, gX, df, g[p]),
            is_st_mul(fp, qg, f[p], dg),
            is_st_add(qf * gX, fp * qg, df * g[p], f[p] * dg),
            is_st_of_heq(_quot_at(f * g, p, X), qf * gX + fp * qg, target),
            is_st.defn(_quot_at(f * g, p, X), target),
        ]
    )


@Theorem(
    ForAll(
        [f, g, p, a, b],
        has_deriv_at(f, a, p),
        has_deriv_at(g, b, f[p]),
        has_deriv_at(Lambda(x, g[f[x]]), b * a, p),
    )
)
def has_deriv_at_comp_ns(l):
    """§8.4, the chain rule. The ultrafilter decides whether f(X) = f(p).
    If so, both quotients vanish and a = 0. If not, the quotient of g∘f is
    q_g(f(X))·q_f(X), and f(X) ≈ f(p) since f is continuous."""
    f, g, p, a, b = l.fixes()
    l.intros()
    gf = Lambda(x, g[f[x]])
    l.rw(has_deriv_at_iff_approx(gf, b * a, p))
    X = l.fix()
    l.intro()
    Y, fp = starfun(f, X), star_of(f[p])
    qf, qgf, qgY = _quot_at(f, p, X), _quot_at(gf, p, X), _quot_at(g, f[p], Y)
    zero = star_of(RealVal(0))
    l.have(is_st(qf, a), by=[has_deriv_at_iff_approx(f, a, p), is_st.defn(qf, a)])
    l.have(
        approx(Y, fp),
        by=[cont_at_of_has_deriv_at_ns(f, p, a), cont_at_iff_approx(f, p)],
    )
    l.cases(heq(Y, fp))
    # f(X) = f(p): both quotients are 0, so a = 0 = b·a.
    flat = _off_p(
        p,
        lambda X: Implies(
            heq(starfun(f, X), fp),
            And(heq(_quot_at(gf, p, X), zero), heq(_quot_at(f, p, X), zero)),
        ),
    )
    l.have(And(heq(qgf, zero), heq(qf, zero)), by=[by_transfer(flat)])
    l.have(
        is_st(qf, RealVal(0)),
        by=[is_st_star_of(RealVal(0)), is_st_of_heq(qf, zero, RealVal(0))],
    )
    l.have(a == 0, by=[is_st_unique(qf, a, RealVal(0))])
    l.auto(
        by=[
            is_st_star_of(RealVal(0)),
            is_st_of_heq(qgf, zero, RealVal(0)),
            is_st.defn(qgf, b * a),
            is_st.defn(qgf, RealVal(0)),
        ]
    )
    # f(X) ≠ f(p): the quotient factors.
    factor = _off_p(
        p,
        lambda X: Implies(
            Not(heq(starfun(f, X), fp)),
            heq(
                _quot_at(gf, p, X), _quot_at(g, f[p], starfun(f, X)) * _quot_at(f, p, X)
            ),
        ),
    )
    l.have(
        is_st(qgY, b),
        by=[has_deriv_at_iff_approx(g, b, f[p]), is_st.defn(qgY, b)],
    )
    l.auto(
        by=[
            by_transfer(factor),
            is_st_mul(qgY, qf, b, a),
            is_st_of_heq(qgf, qgY * qf, b * a),
            is_st.defn(qgf, b * a),
        ]
    )


# §8.5, the critical point theorem. Binder names as in contrib.analysis.deriv.
lo, hi, t = Real("lo"), Real("hi"), Real("t")
m = Int("m")


@Theorem(ForAll([t, m], t > 0, m > ToInt(1 / t), And(m >= 1, 1 / ToReal(m) < t)))
def _step_below(l):
    """Past ⌊1/t⌋, the step 1/m is below t."""
    t, m = l.fixes()
    l.intros()
    l.have(ToReal(m) > 1 / t, by=[])
    l.auto()


def _sides(upper, f, p, qr, ql):
    """At a max (min), the right quotient is ≤ 0 (≥ 0) and the left one ≥ 0 (≤ 0)."""
    zero = star_of(RealVal(0))
    if upper:
        return And(hle(qr, zero), hle(zero, ql))
    return And(hle(zero, qr), hle(ql, zero))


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
def deriv_eq_zero_of_interior_extremum_ns(l):
    """Goldblatt §8.5: at an interior max the quotient is ≤ 0 at p + ε and
    ≥ 0 at p - ε, and both are ≈ f'(p); a min flips the signs.
    Standard: `contrib.analysis.deriv.deriv_eq_zero_of_interior_extremum`."""
    f, a, p, lo, hi = l.fixes()
    hlo, hhi, _, ext = l.intros()
    P = star_of(p)
    Xr, Xl = P + epsilon, P - epsilon
    qr, ql = _quot_at(f, p, Xr), _quot_at(f, p, Xl)
    d = If(hi - p <= p - lo, hi - p, p - lo)
    # p ± ε are infinitely close to p ...
    l.have(And(Xr - P == epsilon, Xl - P == -epsilon), by=_ring)
    l.have(
        And(approx(Xr, P), approx(Xl, P)),
        by=[
            approx.defn(Xr, P),
            approx.defn(Xl, P),
            infinitesimal_epsilon,
            infinitesimal_neg(epsilon),
        ],
    )
    for upper in (True, False):
        side = ext.arg(0) if upper else ext.arg(1)
        facts = And(Not(heq(Xr, P)), Not(heq(Xl, P)), _sides(upper, f, p, qr, ql))

        def at(lp, m0, side=side):
            lp.have(And(m0 >= 1, 1 / ToReal(m0) < d), by=[_step_below(d, m0)])
            # Both p ± 1/m are inside (lo, hi), where the extremum holds.
            lp.have(side, by=[])
            lp.auto()

        l.have(Implies(side, facts))
        with l:
            l.intro()
            almost_all(l, facts, [hlo, hhi, side], at, cutoff=ToInt(1 / d))
            l.auto()
    # ... and differ from it, so both quotients have shadow a.
    zero = RealVal(0)
    l.auto(
        by=[
            has_deriv_at_iff_approx(f, a, p),
            is_st.defn(qr, a),
            is_st.defn(ql, a),
            st_le_of_hle(qr, zero, a),
            le_st_of_hle(qr, zero, a),
            st_le_of_hle(ql, zero, a),
            le_st_of_hle(ql, zero, a),
        ]
    )


# §8.2, Theorem 8.2.2: the incremental equation (Isabelle `increment_thm`).
E = Const("E", X.sort())


@Theorem(
    ForAll(
        [f, a, p, X],
        has_deriv_at(f, a, p),
        approx(X, star_of(p)),
        Not(heq(X, star_of(p))),
        smt.Exists(
            E,
            And(
                infinitesimal(E),
                heq(
                    starfun(f, X) - star_of(f[p]),
                    star_of(a) * (X - star_of(p)) + E * (X - star_of(p)),
                ),
            ),
        ),
    )
)
def increment(l):
    """Δf = f'(p)·Δx + E·Δx with E infinitesimal: E = q(X) - f'(p)."""
    f, a, p, X = l.fixes()
    l.intros()
    qX = _quot_at(f, p, X)
    l.exists(qX - star_of(a))
    # Off p (almost everywhere), f(x) - f(p) = q(x)·(x - p).
    expand = _off_p(
        p,
        lambda X: heq(
            starfun(f, X) - star_of(f[p]),
            star_of(a) * (X - star_of(p))
            + (_quot_at(f, p, X) - star_of(a)) * (X - star_of(p)),
        ),
    )
    l.auto(
        by=[
            by_transfer(expand),
            has_deriv_at_iff_approx(f, a, p),
            approx.defn(qX, star_of(a)),
        ]
    )
