"""
Limits of functions and continuity (Goldblatt §7.1, §7.3).

The nonstandard forms are theorems about the existing `has_lim_at` and
`cont_at` of `kdrag.theories.real`. Each ⇐ direction uses the positive
infinitesimal ε as a hyperreal δ and transfers "some δ works" back to ℝ,
as Goldblatt's proofs do.
"""

import kdrag.smt as smt
from kdrag import Theorem
from kdrag.smt import And, Const, Exists, ForAll, Implies, Not, Real, RealVal
import kdrag.theories.real as real
from kdrag.theories.real import RFun, cont_at, has_lim_at
from kdrag.contrib.analysis.cont import _has_uniform_radius as has_uniform_radius
from kdrag.contrib.analysis.cont import cont_within_at, uniform_cont_on

from .hyperreal import X, Y, epsilon, heq, hlt, star_of, starfun, starset
from .nsa import (
    approx,
    epsilon_pos,
    infinitesimal,
    infinitesimal_epsilon,
    infinitesimal_of_within_star,
    within,
    within_of_infinitesimal,
    within_star,
)
from .transfer import by_transfer, transfer

g = Const("g", RFun)
# Binder names and comparison directions match has_lim_at and cont_at, so the
# restated bodies are syntactically those of the definitions.
p, L, x, y, e = Real("p"), Real("L"), Real("x"), Real("y"), Real("e")
dl = Real("delta")
D = Const("D", X.sort())


def _punctured(g, p, L, e, dl):
    """Within dl of p but not at p, g is within e of L."""
    return ForAll(
        x, RealVal(0) < real.abs(x - p), real.abs(x - p) < dl, real.abs(g[x] - L) < e
    )


def _star_punctured(g, p, L, e, near):
    """Near p but not at p, *g is within e of L. `near(Z)` bounds Z = X - p."""
    return ForAll(
        X,
        Implies(
            And(Not(heq(X, star_of(p))), near(X - star_of(p))),
            within(starfun(g, X) - star_of(L), e),
        ),
    )


def _real_delta(l, star_delta):
    """Transfer "some hyperreal δ works" to a real δ and close the ε–δ goal."""
    std = transfer(star_delta)
    l.have(std.thm.arg(1), by=[std])
    d0, _ = l.obtain(std.thm.arg(1))
    l.exists(d0)
    l.split()
    l.auto()
    l.fix()
    l.intros()
    l.auto(by=[real.abs.defn])


@Theorem(
    ForAll(
        [g, p, L, e],
        has_lim_at(g, p, L),
        e > 0,
        Exists(dl, And(dl > 0, _punctured(g, p, L, e, dl))),
    )
)
def _has_lim_at_delta(l):
    """The δ of `has_lim_at` for a given e."""
    _, _, _, e = l.fixes()
    l.intros()
    l.unfold(has_lim_at, at=0)
    l.specialize(0, e)
    l.auto()


def _ns_lim(g, p, L):
    return ForAll(
        X,
        Implies(
            And(approx(X, star_of(p)), Not(heq(X, star_of(p)))),
            approx(starfun(g, X), star_of(L)),
        ),
    )


@Theorem(ForAll([g, p, L], has_lim_at(g, p, L), _ns_lim(g, p, L)))
def ns_lim_of_has_lim_at(l):
    """§7.3, ⇒: X ≈ p, X ≠ p gives *g(X) ≈ L."""
    g, p, L = l.fixes()
    l.intro()
    X = l.fix()
    l.intro()
    l.unfold(approx)
    l.unfold(infinitesimal)
    e = l.fix()
    l.intro()
    dl0, _ = l.obtain(
        Exists(dl, And(dl > 0, _punctured(g, p, L, e, dl))),
        by=[_has_lim_at_delta(g, p, L, e)],
    )
    # Transfer the standard δ to hyperreals; X is within dl0 of p.
    step = Implies(
        _punctured(g, p, L, e, dl0),
        _star_punctured(g, p, L, e, lambda Z: within(Z, dl0)),
    )
    l.auto(
        by=[
            approx.defn(X, star_of(p)),
            within_of_infinitesimal(X - star_of(p), dl0),
            by_transfer(step, by=[real.abs.defn]),
        ]
    )


@Theorem(ForAll([g, p, L], _ns_lim(g, p, L), has_lim_at(g, p, L)))
def has_lim_at_of_ns_lim(l):
    """§7.3, ⇐: δ = ε works for hyperreals, so some real δ works."""
    g, p, L = l.fixes()
    h = l.intro()
    l.unfold(has_lim_at)
    e = l.fix()
    l.intro()
    star_delta = Exists(
        D,
        And(
            hlt(star_of(RealVal(0)), D),
            _star_punctured(g, p, L, e, lambda Z: within_star(Z, D)),
        ),
    )
    l.have(star_delta)
    with l:
        l.exists(epsilon)
        l.split()
        l.auto(by=[epsilon_pos])
        X = l.fix()
        l.intro()
        l.specialize(h, X)
        l.auto(
            by=[
                epsilon_pos,
                infinitesimal_epsilon,
                infinitesimal_of_within_star(X - star_of(p), epsilon),
                approx.defn(X, star_of(p)),
                approx.defn(starfun(g, X), star_of(L)),
                within_of_infinitesimal(starfun(g, X) - star_of(L), e),
            ]
        )
    _real_delta(l, star_delta)


@Theorem(ForAll([g, p, L], smt.Eq(has_lim_at(g, p, L), _ns_lim(g, p, L))))
def has_lim_at_iff_approx(l):
    """§7.3 (Isabelle `LIM_NSLIM_iff`)."""
    g, p, L = l.fixes()
    l.auto(by=[ns_lim_of_has_lim_at(g, p, L), has_lim_at_of_ns_lim(g, p, L)])


def _near(g, c, e, near):
    """Near c, *g is within e of g(c)."""
    return ForAll(
        X, Implies(near(X - star_of(c)), within(starfun(g, X) - star_of(g[c]), e))
    )


def _ns_cont(g, c):
    return ForAll(
        X, Implies(approx(X, star_of(c)), approx(starfun(g, X), star_of(g[c])))
    )


def _cont_delta(g, c, e, dl):
    return ForAll(y, real.abs(c - y) < dl, real.abs(g[c] - g[y]) < e)


@Theorem(
    ForAll(
        [g, p, e],
        cont_at(g, p),
        e > 0,
        Exists(dl, And(dl > 0, _cont_delta(g, p, e, dl))),
    )
)
def _cont_at_delta(l):
    """The δ of `cont_at` for a given e."""
    _, _, e = l.fixes()
    l.intros()
    l.unfold(cont_at, at=0)
    l.specialize(0, e)
    l.auto()


@Theorem(ForAll([g, p], cont_at(g, p), _ns_cont(g, p)))
def ns_cont_of_cont_at(l):
    """Theorem 7.1.1, ⇒: transfer the real δ for each e."""
    g, p = l.fixes()
    l.intro()
    X = l.fix()
    l.intro()
    l.unfold(approx)
    l.unfold(infinitesimal)
    e = l.fix()
    l.intro()
    dl0, _ = l.obtain(
        Exists(dl, And(dl > 0, _cont_delta(g, p, e, dl))), by=[_cont_at_delta(g, p, e)]
    )
    step = Implies(_cont_delta(g, p, e, dl0), _near(g, p, e, lambda Z: within(Z, dl0)))
    l.auto(
        by=[
            approx.defn(X, star_of(p)),
            within_of_infinitesimal(X - star_of(p), dl0),
            by_transfer(step, by=[real.abs.defn]),
        ]
    )


@Theorem(ForAll([g, p], _ns_cont(g, p), cont_at(g, p)))
def cont_at_of_ns_cont(l):
    """Theorem 7.1.1, ⇐: δ = ε works for hyperreals, so some real δ works."""
    g, p = l.fixes()
    h = l.intro()
    l.unfold(cont_at)
    e = l.fix()
    l.intro()
    star_delta = Exists(
        D, And(hlt(star_of(RealVal(0)), D), _near(g, p, e, lambda Z: within_star(Z, D)))
    )
    l.have(star_delta)
    with l:
        l.exists(epsilon)
        l.split()
        l.auto(by=[epsilon_pos])
        X = l.fix()
        l.intro()
        l.specialize(h, X)
        l.auto(
            by=[
                infinitesimal_epsilon,
                infinitesimal_of_within_star(X - star_of(p), epsilon),
                approx.defn(X, star_of(p)),
                approx.defn(starfun(g, X), star_of(g[p])),
                within_of_infinitesimal(starfun(g, X) - star_of(g[p]), e),
            ]
        )
    _real_delta(l, star_delta)


@Theorem(ForAll([g, p], smt.Eq(cont_at(g, p), _ns_cont(g, p))))
def cont_at_iff_approx(l):
    """Theorem 7.1.1 (Isabelle `isNSCont_isCont_iff`): g is continuous at p
    iff it maps the halo of p into the halo of g(p)."""
    g, p = l.fixes()
    l.auto(by=[ns_cont_of_cont_at(g, p), cont_at_of_ns_cont(g, p)])


# §7.7: uniform continuity, for `contrib.analysis.cont.uniform_cont_on`.
A = smt.Array("A", smt.RealSort(), smt.BoolSort())


def _unif_delta(g, A, e, dl):
    """On A, points within dl have values within e (binders as in cont.py)."""
    return ForAll([x, y], A[x], A[y], real.abs(x - y) < dl, real.abs(g[x] - g[y]) < e)


def _ns_unif(g, A):
    return ForAll(
        [X, Y],
        Implies(
            And(starset(A, X), starset(A, Y), approx(X, Y)),
            approx(starfun(g, X), starfun(g, Y)),
        ),
    )


def _star_unif(g, A, e, near):
    return ForAll(
        [X, Y],
        Implies(
            And(starset(A, X), starset(A, Y), near(X - Y)),
            within(starfun(g, X) - starfun(g, Y), e),
        ),
    )


@Theorem(
    ForAll(
        [g, A, e],
        uniform_cont_on(g, A),
        e > 0,
        Exists(dl, And(dl > 0, _unif_delta(g, A, e, dl))),
    )
)
def _uniform_cont_on_delta(l):
    """The δ of `uniform_cont_on` for a given e."""
    g, A, e = l.fixes()
    l.intros()
    l.unfold(uniform_cont_on, at=0)
    l.specialize(0, e)
    l.auto(by=[has_uniform_radius.defn(g, A, e)])


@Theorem(ForAll([g, A], uniform_cont_on(g, A), _ns_unif(g, A)))
def ns_unif_of_uniform_cont_on(l):
    """Theorem 7.7.1, ⇒: transfer the real δ for each e."""
    g, A = l.fixes()
    l.intro()
    X, Y = l.fixes()
    l.intro()
    l.unfold(approx)
    l.unfold(infinitesimal)
    e = l.fix()
    l.intro()
    dl0, _ = l.obtain(
        Exists(dl, And(dl > 0, _unif_delta(g, A, e, dl))),
        by=[_uniform_cont_on_delta(g, A, e)],
    )
    step = Implies(
        _unif_delta(g, A, e, dl0), _star_unif(g, A, e, lambda Z: within(Z, dl0))
    )
    l.auto(
        by=[
            approx.defn(X, Y),
            within_of_infinitesimal(X - Y, dl0),
            by_transfer(step, by=[real.abs.defn]),
        ]
    )


@Theorem(ForAll([g, A], _ns_unif(g, A), uniform_cont_on(g, A)))
def uniform_cont_on_of_ns_unif(l):
    """Theorem 7.7.1, ⇐: δ = ε works for hyperreals, so some real δ works."""
    g, A = l.fixes()
    h = l.intro()
    l.unfold(uniform_cont_on)
    e = l.fix()
    l.intro()
    l.unfold(has_uniform_radius)
    star_delta = Exists(
        D,
        And(
            hlt(star_of(RealVal(0)), D),
            _star_unif(g, A, e, lambda Z: within_star(Z, D)),
        ),
    )
    l.have(star_delta)
    with l:
        l.exists(epsilon)
        l.split()
        l.auto(by=[epsilon_pos])
        X, Y = l.fixes()
        l.intro()
        l.specialize(h, X, Y)
        l.auto(
            by=[
                infinitesimal_epsilon,
                infinitesimal_of_within_star(X - Y, epsilon),
                approx.defn(X, Y),
                approx.defn(starfun(g, X), starfun(g, Y)),
                within_of_infinitesimal(starfun(g, X) - starfun(g, Y), e),
            ]
        )
    std = transfer(star_delta)
    l.have(std.thm.arg(1), by=[std])
    d0, _ = l.obtain(std.thm.arg(1))
    l.exists(d0)
    l.split()
    l.auto()
    l.fixes()
    l.intros()
    l.auto(by=[real.abs.defn])


@Theorem(ForAll([g, A], smt.Eq(uniform_cont_on(g, A), _ns_unif(g, A))))
def uniform_cont_on_iff_approx(l):
    """Theorem 7.7.1 (Isabelle `isNSUCont_isUCont`): uniformly continuous on A
    iff *g preserves ≈ on all of *A, not just near standard points."""
    g, A = l.fixes()
    l.auto(by=[ns_unif_of_uniform_cont_on(g, A), uniform_cont_on_of_ns_unif(g, A)])


# §7.1, Theorem 7.1.3: continuity within a set A, for
# `contrib.analysis.cont.cont_within_at`. Binder names match its definition.
def _within_delta(g, A, p, e, dl):
    return ForAll(x, A[x], real.abs(p - x) < dl, real.abs(g[p] - g[x]) < e)


def _ns_cont_within(g, A, p):
    return ForAll(
        X,
        Implies(
            And(starset(A, X), approx(X, star_of(p))),
            approx(starfun(g, X), star_of(g[p])),
        ),
    )


@Theorem(
    ForAll(
        [g, A, p, e],
        cont_within_at(g, A, p),
        e > 0,
        Exists(dl, And(dl > 0, _within_delta(g, A, p, e, dl))),
    )
)
def _cont_within_at_delta(l):
    """The δ of `cont_within_at` for a given e."""
    _, _, _, e = l.fixes()
    l.intros()
    l.unfold(cont_within_at, at=0)
    l.specialize(0, e)
    l.auto()


@Theorem(ForAll([g, A, p], cont_within_at(g, A, p), _ns_cont_within(g, A, p)))
def ns_cont_within_of_cont_within_at(l):
    """Theorem 7.1.3, (1) ⇒ (2): points of *A near p map near g(p)."""
    g, A, p = l.fixes()
    l.intro()
    X = l.fix()
    l.intro()
    l.unfold(approx)
    l.unfold(infinitesimal)
    e = l.fix()
    l.intro()
    dl0, _ = l.obtain(
        Exists(dl, And(dl > 0, _within_delta(g, A, p, e, dl))),
        by=[_cont_within_at_delta(g, A, p, e)],
    )
    step = Implies(
        _within_delta(g, A, p, e, dl0),
        ForAll(
            X,
            Implies(
                And(starset(A, X), within(X - star_of(p), dl0)),
                within(starfun(g, X) - star_of(g[p]), e),
            ),
        ),
    )
    l.auto(
        by=[
            approx.defn(X, star_of(p)),
            within_of_infinitesimal(X - star_of(p), dl0),
            by_transfer(step, by=[real.abs.defn]),
        ]
    )
