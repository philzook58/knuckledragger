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
    approx,
    hle_of_hlt,
    infinitesimal_epsilon,
    infinitesimal_mul_limited,
    infinitesimal_of_within_star,
    limited_star_of,
    st_le_st_of_hle,
    within_star,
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


# §7.6: the extreme value theorem on [a, b], by a grid argmax.
w = smt.Array("w", IntSort(), smt.RealSort())
j = smt.Int("j")


@Theorem(
    ForAll(
        [w, M],
        M >= 0,
        Exists(k, 0 <= k, k <= M, ForAll(j, 0 <= j, j <= M, w[j] <= w[k])),
    )
)
def exists_argmax(l):
    """Among w[0], …, w[M] some value is largest."""
    w, M = l.fixes()
    l.intro()
    l.induct(M, using=int_.induct_nat)
    # M = 0: only w[0].
    l.exists(IntVal(0))
    l.auto()
    # M + 1: keep the old argmax, or take M + 1 if it is larger.
    m = l.fix()
    _, ih = l.intros()
    k0, _ = l.obtain(ih)
    l.cases(w[m + 1] <= w[k0])
    l.exists(k0)
    l.auto()
    l.exists(m + 1)
    l.auto()
    l.auto()


@Theorem(
    ForAll(
        [a, b, x, m],
        a < b,
        a <= x,
        x <= b,
        m >= 1,
        And(
            0 <= smt.ToInt(ToReal(m) * (x - a) / (b - a)),
            smt.ToInt(ToReal(m) * (x - a) / (b - a)) <= m,
            _pt(a, b, m, smt.ToInt(ToReal(m) * (x - a) / (b - a))) <= x,
            x
            < _pt(a, b, m, smt.ToInt(ToReal(m) * (x - a) / (b - a)))
            + (1 / ToReal(m)) * (b - a),
        ),
    )
)
def _grid_below(l):
    """The grid point just below x is within one step of it."""
    a, b, x, m = l.fixes()
    l.intros()
    t = (x - a) / (b - a)
    jx = smt.ToInt(ToReal(m) * t)
    # With t in [0, 1], jx = ⌊m t⌋ is in [0, m], and jx ≤ m t < jx + 1.
    l.have(ToReal(m) * (x - a) / (b - a) == ToReal(m) * t, by=[])
    l.have(And(0 <= t, t <= 1, x == a + t * (b - a)), by=[])
    l.have(And(ToReal(jx) <= ToReal(m) * t, ToReal(m) * t < ToReal(jx) + 1), by=[])
    l.have(_pt(a, b, m, jx) == a + (ToReal(jx) / ToReal(m)) * (b - a), by=[])
    l.have(ToReal(jx) / ToReal(m) <= t, by=[])
    l.have(t < ToReal(jx) / ToReal(m) + 1 / ToReal(m), by=[])
    l.auto()


def _almost_all(l, facts, hyps, prove_at):
    """Prove star `facts` in `l` from a pointwise proof at each index n ≥ 1.
    Łoś reduces them to `U[λn. B(n)]`; `prove_at(lp, m)` proves B(m) in a
    lemma with `hyps` in context, and every tail is large."""
    los = transfer(facts)
    big = los.thm.arg(1).arg(1)
    lp = kd.Lemma(Implies(And(*hyps), ForAll(n, n > 0, smt.Select(big, n))))
    lp.intro()
    m0 = lp.fix()
    lp.intro()
    prove_at(lp, m0)
    l.have(ForAll(n, n > 0, smt.Select(big, n)), by=[lp.qed()])
    l.have(eventually(big))
    with l:
        l.unfold(eventually)
        l.exists(IntVal(0))
        l.auto()
    l.have(facts, by=[los, U_of_eventually(big)])


def _in_icc(a, b):
    """Points of *[a, b] lie between a and b, and are limited."""
    stmt = ForAll(
        X,
        Implies(
            starset(real.icc(a, b), X),
            And(
                hle(star_of(a), X),
                hle(X, star_of(b)),
                within(X, _abs(a) + _abs(b) + 1),
            ),
        ),
    )
    return by_transfer(stmt, by=[real.icc.defn(a, b)])


y, z = Reals("y z")


def _extremum(upper: bool):
    """`f` attains its max (or min) on [a, b], Goldblatt §7.6: the shadow of
    the grid argmax beats every point, since each point is the shadow of
    grid points below it."""
    le = (lambda p, q: p <= q) if upper else (lambda p, q: q <= p)  # noqa: E731
    sg = 1 if upper else -1
    stmt = ForAll(
        [f, a, b],
        a < b,
        cont_on(f, real.icc(a, b)),
        Exists(y, real.icc(a, b)[y], ForAll(z, real.icc(a, b)[z], le(f[z], f[y]))),
    )

    def proof(l):
        f, a, b = l.fixes()
        ab, _ = l.intros()
        I = real.icc(a, b)  # noqa: E741
        K = star_of(b - a)

        def val(m, k):
            return sg * f[_pt(a, b, m, k)]

        # At each index n choose the grid point with the best value.
        best = And(0 <= k, k <= n, ForAll(j, 0 <= j, j <= n, val(n, j) <= val(n, k)))
        S, spec, pick_at = _choice(k, best)
        P = grid(a, b, S)
        fP = starfun(f, P)

        def best_at(lp, m0):
            lp.have(
                smt.substitute(Exists(k, best), (n, m0)),
                by=[exists_argmax(Lambda(j, val(m0, j)), m0)],
            )
            lp.have(
                smt.substitute(best, (n, m0), (k, S[m0])),
                by=[kd.kernel.instan([m0], spec), kd.kernel.instan([m0], pick_at)],
            )

        def at_P(lp, m0):
            best_at(lp, m0)
            lp.auto(
                by=[
                    kd.kernel.instan([m0], pick_at),
                    real.icc.defn(a, b),
                    _grid_in_icc(a, b, S[m0], m0),
                ]
            )

        _almost_all(l, starset(I, P), [ab], at_P)
        c = st(P)
        l.have(limited(P), by=[_in_icc(a, b), limited.defn(P)])
        l.have(is_st(P, c), by=[is_st_st(P)])
        l.have(
            I[c],
            by=[
                real.icc.defn(a, b),
                _in_icc(a, b),
                le_st_of_hle(P, a, c),
                st_le_of_hle(P, b, c),
            ],
        )
        l.have(
            is_st(fP, f[c]),
            by=[
                cont_on.defn(f, I),
                ns_cont_within_of_cont_within_at(f, I, c),
                is_st.defn(P, c),
                is_st.defn(fP, f[c]),
            ],
        )
        # Every z in [a, b] is the shadow of the grid points just below it.
        l.have(ForAll(z, I[z], le(f[z], f[c])))
        with l:
            z0 = l.fix()
            l.intro()

            def jz(m):
                return smt.ToInt(ToReal(m) * (z0 - a) / (b - a))

            G = grid(a, b, Lambda(n, jz(n)))
            fG = starfun(f, G)
            order = hle(fG, fP) if upper else hle(fP, fG)
            facts = And(starset(I, G), order, within_star(G - star_of(z0), epsilon * K))

            def at_G(lp, m0):
                best_at(lp, m0)
                lp.auto(
                    by=[
                        kd.kernel.instan([m0], pick_at),
                        real.icc.defn(a, b),
                        _grid_below(a, b, z0, m0),
                        _grid_in_icc(a, b, jz(m0), m0),
                    ]
                )

            _almost_all(l, facts, [ab, I[z0]], at_G)
            l.have(
                is_st(G, z0),
                by=[
                    infinitesimal_epsilon,
                    limited_star_of(b - a),
                    infinitesimal_mul_limited(epsilon, K),
                    infinitesimal_of_within_star(G - star_of(z0), epsilon * K),
                    is_st.defn(G, z0),
                    approx.defn(G, star_of(z0)),
                ],
            )
            l.have(
                is_st(fG, f[z0]),
                by=[
                    cont_on.defn(f, I),
                    ns_cont_within_of_cont_within_at(f, I, z0),
                    is_st.defn(G, z0),
                    is_st.defn(fG, f[z0]),
                ],
            )
            if upper:
                l.auto(by=[st_le_st_of_hle(fG, fP, f[z0], f[c])])
            else:
                l.auto(by=[st_le_st_of_hle(fP, fG, f[c], f[z0])])
        l.exists(c)
        l.auto()

    return Theorem(stmt)(proof)


exists_max_on_icc_ns = _extremum(upper=True)
exists_min_on_icc_ns = _extremum(upper=False)


@Theorem(
    ForAll(
        [f, a, b],
        a < b,
        cont_on(f, real.icc(a, b)),
        Exists(
            [x, y],
            real.icc(a, b)[x],
            real.icc(a, b)[y],
            ForAll(z, real.icc(a, b)[z], And(f[x] <= f[z], f[z] <= f[y])),
        ),
    )
)
def extreme_value_icc_ns(l):
    """Goldblatt §7.6 on [a, b]. Standard, for any compact set:
    `contrib.analysis.compact.extreme_value_theorem`."""
    f, a, b = l.fixes()
    l.intros()
    I = real.icc(a, b)  # noqa: E741
    lo_pt, _ = l.obtain(
        Exists(y, I[y], ForAll(z, I[z], f[y] <= f[z])),
        by=[exists_min_on_icc_ns(f, a, b)],
    )
    hi_pt, _ = l.obtain(
        Exists(y, I[y], ForAll(z, I[z], f[z] <= f[y])),
        by=[exists_max_on_icc_ns(f, a, b)],
    )
    l.exists(lo_pt, hi_pt)
    l.auto()
