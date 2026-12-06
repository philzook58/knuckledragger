"""
Theorems about continuous functions (Goldblatt ch. 7), as `_ns` comparisons
with `contrib.analysis`.

The intermediate value theorem follows Goldblatt §7.5. At index n, cut
[lo, hi] into n steps and take a grid point s_n where `f < level` changes
value. The sequence of those points is a hyperreal P whose shadow c is the
crossing: the next grid point Q is infinitely close to P, and continuity
within [lo, hi] puts f(c) on both sides of the level.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem, define
from kdrag.smt import (
    And,
    BoolSort,
    Const,
    Exists,
    ForAll,
    If,
    Implies,
    IntSort,
    Ints,
    IntVal,
    Lambda,
    Or,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import RFun
from kdrag.theories.real.rseq import eventually
from kdrag.contrib.analysis.cont import cont_on

from .hlim import ns_cont_within_of_cont_within_at
from .hyperreal import X, epsilon, heq, hle, hlt, star_of, starfun, starset
from .nsa import (
    hle_of_hlt,
    is_st,
    is_st_add,
    is_st_epsilon,
    is_st_mul,
    is_st_of_heq,
    is_st_st,
    is_st_star_of,
    le_st_of_hle,
    limited,
    st,
    st_le_of_hle,
    within,
)
from .star import U_of_eventually, n
from .transfer import _choice, by_transfer, transfer

f = Const("f", RFun)
lo, hi, level, x = Reals("lo hi level x")
v = smt.Array("v", IntSort(), BoolSort())
M, k, s, m = Ints("M k s m")


@Theorem(
    ForAll(
        [v, M], M >= 0, v[0] != v[M + 1], Exists(k, 0 <= k, k <= M, v[k] != v[k + 1])
    )
)
def exists_flip(l):
    """A Bool sequence that differs at 0 and M + 1 changes value in between."""
    v, M = l.fixes()
    l.intro()
    l.induct(M, using=int_.induct_nat)
    # M = 0: the change is at 0.
    l.intro()
    l.exists(IntVal(0))
    l.auto()
    # M + 1: the change is at M + 1, or before it by induction.
    m = l.fix()
    l.intros()
    l.cases(v[m + 1] == v[m + 2])
    l.auto()
    l.exists(m + 1)
    l.auto()
    l.auto()


def _pt(lo, hi, m, k):
    """Grid point k of m steps across [lo, hi]."""
    return lo + ToReal(k) * (hi - lo) / ToReal(m)


@Theorem(
    ForAll(
        [lo, hi, s, m],
        lo < hi,
        0 <= s,
        s <= m,
        m >= 1,
        And(lo <= _pt(lo, hi, m, s), _pt(lo, hi, m, s) <= hi),
    )
)
def _grid_in_icc(l):
    """Grid points stay in [lo, hi]: the point is lo + t·(hi - lo), t = s/m."""
    lo, hi, s, m = l.fixes()
    l.intros()
    t = ToReal(s) / ToReal(m)
    l.have(_pt(lo, hi, m, s) == lo + t * (hi - lo), by=[])
    l.have(And(0 <= t, t <= 1), by=[])
    l.auto()


@Theorem(
    ForAll(
        [lo, hi, s, m],
        m >= 1,
        _pt(lo, hi, m, s + 1) == _pt(lo, hi, m, s) + (1 / ToReal(m)) * (hi - lo),
    )
)
def _grid_step(l):
    """Consecutive grid points are (hi - lo)/m apart."""
    l.fixes()
    l.intro()
    l.auto()


@Theorem(ForAll([lo, hi, m], m >= 1, _pt(lo, hi, m, m) == hi))
def _grid_last(l):
    l.fixes()
    l.intro()
    l.auto()


# Grid points with the index n as the number of steps.
S = smt.Array("S", IntSort(), IntSort())
grid = define("grid", [lo, hi, S], Lambda(n, _pt(lo, hi, n, S[n])))


def _abs(t):
    return If(t >= 0, t, -t)


def _flip(f, lo, hi, level, m, k):
    """`f < level` changes value between grid points k and k + 1 of m."""
    return (f[_pt(lo, hi, m, k)] < level) != (f[_pt(lo, hi, m, k + 1)] < level)


# Binder names as in `contrib.analysis.connected.intermediate_value`.
a, b, u = Reals("a b u")


@Theorem(
    ForAll(
        [f, a, b, u],
        a < b,
        cont_on(f, real.icc(a, b)),
        Or(And(f[a] < u, u < f[b]), And(f[b] < u, u < f[a])),
        Exists(x, a < x, x < b, f[x] == u),
    )
)
def intermediate_value_ns(l):
    """Goldblatt §7.5. Standard: `contrib.analysis.connected.intermediate_value`."""
    f, lo, hi, level = l.fixes()
    _, _, sides = l.intros()
    I = real.icc(lo, hi)  # noqa: E741
    # At each index n ≥ 1 choose a grid point S[n] where f crosses the level.
    crossing = And(0 <= k, k < n, _flip(f, lo, hi, level, n, k))
    S, spec, pick_at = _choice(k, crossing)
    P = grid(lo, hi, S)
    Q = grid(lo, hi, Lambda(n, S[n] + 1))
    fP, fQ, lv, K = starfun(f, P), starfun(f, Q), star_of(level), star_of(hi - lo)
    facts = And(
        starset(I, P),
        starset(I, Q),
        heq(Q, P + epsilon * K),
        Or(And(hlt(fP, lv), hle(lv, fQ)), And(hle(lv, fP), hlt(fQ, lv))),
    )
    # Łoś turns the facts into a statement at each index n: prove it for n ≥ 1.
    los = transfer(facts)
    big = los.thm.arg(1).arg(1)
    lp = kd.Lemma(Implies(And(lo < hi, sides), ForAll(n, n > 0, smt.Select(big, n))))
    lp.intro()
    m0 = lp.fix()
    lp.intro()
    v0 = Lambda(k, f[_pt(lo, hi, m0, k)] < level)
    lp.have(
        smt.substitute(Exists(k, crossing), (n, m0)),
        by=[exists_flip(v0, m0 - 1), _grid_last(lo, hi, m0)],
    )
    s0 = S[m0]
    lp.have(
        smt.substitute(crossing, (n, m0), (k, s0)),
        by=[kd.kernel.instan([m0], spec), kd.kernel.instan([m0], pick_at)],
    )
    lp.auto(
        by=[
            kd.kernel.instan([m0], pick_at),
            real.icc.defn(lo, hi),
            _grid_in_icc(lo, hi, s0, m0),
            _grid_in_icc(lo, hi, s0 + 1, m0),
            _grid_step(lo, hi, s0, m0),
        ]
    )
    lp = lp.qed()
    # So the index set of the facts is eventually everything, hence large.
    l.have(ForAll(n, n > 0, smt.Select(big, n)), by=[lp])
    l.have(eventually(big))
    with l:
        l.unfold(eventually)
        l.exists(IntVal(0))
        l.auto()
    l.have(facts, by=[los, U_of_eventually(big)])
    # Shadows: c = st(P) lies in [lo, hi], and Q ≈ c too.
    in_icc = ForAll(
        X,
        Implies(
            starset(I, X),
            And(
                hle(star_of(lo), X),
                hle(X, star_of(hi)),
                within(X, _abs(lo) + _abs(hi) + 1),
            ),
        ),
    )
    l.have(
        limited(P),
        by=[by_transfer(in_icc, by=[real.icc.defn(lo, hi)]), limited.defn(P)],
    )
    c = st(P)
    l.have(is_st(P, c), by=[is_st_st(P)])
    l.have(
        And(lo <= c, c <= hi),
        by=[
            by_transfer(in_icc, by=[real.icc.defn(lo, hi)]),
            le_st_of_hle(P, lo, c),
            st_le_of_hle(P, hi, c),
        ],
    )
    zero = RealVal(0)
    l.have(
        is_st(Q, c),
        by=[
            is_st_epsilon,
            is_st_star_of(hi - lo),
            is_st_mul(epsilon, K, zero, hi - lo),
            is_st_add(P, epsilon * K, c, zero * (hi - lo)),
            is_st_of_heq(Q, P + epsilon * K, c + zero * (hi - lo)),
        ],
    )
    # Continuity within [lo, hi] at c: f(P) ≈ f(c) and f(Q) ≈ f(c).
    l.have(
        And(is_st(fP, f[c]), is_st(fQ, f[c])),
        by=[
            real.icc.defn(lo, hi),
            cont_on.defn(f, I),
            ns_cont_within_of_cont_within_at(f, I, c),
            is_st.defn(P, c),
            is_st.defn(Q, c),
            is_st.defn(fP, f[c]),
            is_st.defn(fQ, f[c]),
        ],
    )
    # One of f(P), f(Q) is below the level and the other is not, so f(c) = level.
    l.have(
        f[c] == level,
        by=[
            hle_of_hlt(fP, lv),
            hle_of_hlt(fQ, lv),
            st_le_of_hle(fP, level, f[c]),
            st_le_of_hle(fQ, level, f[c]),
            le_st_of_hle(fP, level, f[c]),
            le_st_of_hle(fQ, level, f[c]),
        ],
    )
    l.exists(c)
    l.auto()
