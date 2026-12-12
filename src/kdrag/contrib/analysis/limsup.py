"""Limit superior of a real sequence, valued in the extended reals.

`has_limsup(a, L)` is a relation rather than a function. For finite L it
states Bak & Newman's properties of the lim sup (§2.2): every ε eventually
bounds the terms above by L + ε, and the terms exceed L - ε infinitely
often. L = ∞ means the terms are unbounded above, and L = -∞ means they
tend to -∞. `has_limsup_unique` shows the relation is functional.
"""

import kdrag as kd
from kdrag import Theorem, cond, define
from kdrag.smt import (
    And,
    BoolVal,
    Consts,
    Datatype,
    Exists,
    ForAll,
    If,
    Ints,
    Lambda,
    Or,
    RealSort,
    Reals,
)
from kdrag.real.rseq import P, Q, RSeq, eventually, eventually_mono

# The extended reals: a real value, +inf or -inf.
EReal = Datatype("analysis.EReal")
EReal.declare("Real", ("val", RealSort()))
EReal.declare("Inf")
EReal.declare("NegInf")
EReal = EReal.create()

a = Consts("a", RSeq)[0]
L, K = Consts("L K", EReal)

le = kd.notation.le.define(
    [L, K],
    cond(
        (L == K, BoolVal(True)),
        (L.is_NegInf, BoolVal(True)),
        (K.is_Inf, BoolVal(True)),
        (K.is_NegInf, BoolVal(False)),
        (L.is_Inf, BoolVal(False)),
        (And(L.is_Real, K.is_Real), L.val <= K.val),
    ),
)
le_total = ForAll([L, K], Or(L <= K, K <= L)).by(le.defn)
n, N = Ints("n N")
eps, M, c = Reals("eps M c")

frequently = define("frequently", [P], ForAll(N, Exists(n, And(n > N, P[n]))))


def _finite(a, L):
    """Properties (i) and (ii) of the lim sup for a finite value."""
    return ForAll(
        eps,
        eps > 0,
        And(
            eventually(Lambda(n, a[n] < L.val + eps)),
            frequently(Lambda(n, a[n] > L.val - eps)),
        ),
    )


has_limsup = define(
    "has_limsup",
    [a, L],
    If(
        L.is_Real,
        _finite(a, L),
        If(
            L.is_Inf,
            ForAll(M, frequently(Lambda(n, a[n] > M))),
            ForAll(M, eventually(Lambda(n, a[n] < M))),
        ),
    ),
)


@Theorem(ForAll([P, Q], eventually(P), frequently(Q), Exists(n, And(P[n], Q[n]))))
def exists_of_eventually_of_frequently(l):
    """Something eventually true and something infinitely often true meet."""
    P, Q = l.fixes()
    l.unfold(eventually, frequently)
    always, often = l.intros()
    cutoff, past = l.obtain(always)
    index, witness = l.obtain(l.specialize(often, cutoff))
    l.exists(index)
    l.specialize(past, index)
    l.auto()


@Theorem(ForAll([P, Q], frequently(P), ForAll(n, P[n], Q[n]), frequently(Q)))
def frequently_mono(l):
    P, Q = l.fixes()
    l.unfold(frequently)
    often, implies = l.intros()
    cutoff = l.fix()
    index, witness = l.obtain(l.specialize(often, cutoff))
    l.exists(index)
    l.specialize(implies, index)
    l.auto()


def below(L, c):
    """L < c in the extended reals, for a real c."""
    return Or(And(L.is_Real, L.val < c), L.is_NegInf)


def above(L, c):
    """c < L in the extended reals, for a real c."""
    return Or(And(L.is_Real, c < L.val), L.is_Inf)


@Theorem(
    ForAll([a, L, c], has_limsup(a, L), below(L, c), eventually(Lambda(n, a[n] < c)))
)
def eventually_lt_of_has_limsup(l):
    """Above the lim sup, the terms eventually stay below."""
    a, L, c = l.fixes()
    limsup, bound = l.intros()
    target = Lambda(n, a[n] < c)
    l.cases(L.is_Real)
    with l:
        # Use the tolerance c - L.
        tolerance = c - L.val
        finite = l.have(_finite(a, L), by=[has_limsup.defn(a, L)])
        positive = l.have(tolerance > 0, by=[])
        l.specialize(finite, tolerance, positive)
        l.auto(by=[eventually_mono(Lambda(n, a[n] < L.val + tolerance), target)])
    with l:
        # L = -∞: the terms eventually drop below every bound.
        l.have(L.is_NegInf, by=[])
        tends = l.have(
            ForAll(M, eventually(Lambda(n, a[n] < M))), by=[has_limsup.defn(a, L)]
        )
        l.specialize(tends, c)
        l.auto()


@Theorem(
    ForAll([a, L, c], has_limsup(a, L), above(L, c), frequently(Lambda(n, a[n] > c)))
)
def frequently_gt_of_has_limsup(l):
    """Below the lim sup, the terms exceed the bound infinitely often."""
    a, L, c = l.fixes()
    limsup, bound = l.intros()
    l.cases(L.is_Real)
    with l:
        # Use the tolerance L - c; the two index predicates agree.
        tolerance = L.val - c
        finite = l.have(_finite(a, L), by=[has_limsup.defn(a, L)])
        positive = l.have(tolerance > 0, by=[])
        l.specialize(finite, tolerance, positive)
        l.have(Lambda(n, a[n] > L.val - tolerance) == Lambda(n, a[n] > c), by=[])
        l.auto()
    with l:
        # L = ∞: the terms exceed every bound infinitely often.
        l.have(L.is_Inf, by=[])
        unbounded = l.have(
            ForAll(M, frequently(Lambda(n, a[n] > M))), by=[has_limsup.defn(a, L)]
        )
        l.specialize(unbounded, c)
        l.auto()


@Theorem(
    ForAll(
        [a, L, K],
        has_limsup(a, L),
        has_limsup(a, K),
        L <= K,
        L != K,
        False,
    )
)
def _not_lt_of_has_limsup(l):
    a, L, K = l.fixes()
    l.intros()
    # Separate L < K by a real c: eventually a_n < c, yet a_n > c infinitely often.
    c = If(
        And(L.is_Real, K.is_Real),
        (L.val + K.val) / 2,
        If(L.is_Real, L.val + 1, If(K.is_Real, K.val - 1, 0)),
    )
    l.have(below(L, c), by=[le.defn(L, K)])
    l.have(above(K, c), by=[le.defn(L, K)])
    lower, upper = Lambda(n, a[n] < c), Lambda(n, a[n] > c)
    l.have(eventually(lower), by=[eventually_lt_of_has_limsup(a, L, c)])
    l.have(frequently(upper), by=[frequently_gt_of_has_limsup(a, K, c)])
    l.auto(by=[exists_of_eventually_of_frequently(lower, upper)])


@Theorem(ForAll([a, L, K], has_limsup(a, L), has_limsup(a, K), L == K))
def has_limsup_unique(l):
    a, L, K = l.fixes()
    l.intros()
    l.auto(
        by=[
            le_total(L, K),
            _not_lt_of_has_limsup(a, L, K),
            _not_lt_of_has_limsup(a, K, L),
        ]
    )
