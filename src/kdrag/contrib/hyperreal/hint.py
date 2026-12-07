"""
The Riemann integral (Goldblatt ch. 9), against `contrib.analysis`'s Darboux
integral.

A continuous f on [a, b] is integrable because its Darboux gap on the
uniform n-step grid is infinitesimal at unlimited n (Goldblatt Theorem
9.1.1): on the worst cell the min and max points are infinitely close, so
continuity makes their values infinitely close. A large set of indices is
nonempty, so some standard grid has gap below any real ε.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem, define
from kdrag.smt import And, Exists, ForAll, Implies, Int, Lambda, Real, RealVal, ToReal
import kdrag.theories.real as real
from kdrag.theories.real import rseq
from kdrag.theories.real.rseq import eventually
from kdrag.contrib.analysis.darboux_integral import (
    _partition_gap,
    exists_darboux_integral_of_small_partition_gaps,
    has_darboux_integral,
)
from kdrag.contrib.analysis import finsum as fs
from kdrag.contrib.analysis.cont import cont_on, cont_on_mono
from kdrag.contrib.analysis._darboux_partition import (
    is_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_zero,
)

from .hlim import ns_cont_within_of_cont_within_at
from .hyperreal import X, epsilon, hle, hlt, star_of, starfun, starset
from .nsa import (
    _ring,
    approx,
    infinitesimal,
    infinitesimal_epsilon,
    infinitesimal_mul_limited,
    infinitesimal_of_within_star,
    is_st,
    is_st_add,
    is_st_mul,
    is_st_st,
    is_st_star_of,
    is_st_sub,
    le_st_of_hle,
    limited,
    limited_star_of,
    st,
    st_le_of_hle,
    within,
    within_of_infinitesimal,
    within_star,
)
from .star import U, U_and, U_of_eventually, exists_of_U, n
from .transfer import almost_all, by_transfer
from .hcont import (
    _in_icc,
    exists_argmax,
    _grid_in_icc,
    _grid_last,
    _grid_step,
    _pt,
    extreme_value_icc_ns,
    f,
    x,
    y,
    z,
)

a, b, Mb = Real("a"), Real("b"), Real("M")
m, i = Int("m"), Int("i")
xs = smt.Array("xs", smt.IntSort(), smt.RealSort())
low = smt.Array("low", smt.IntSort(), smt.RealSort())
high = smt.Array("high", smt.IntSort(), smt.RealSort())


def _cell(a, b, m, i):
    """Cell i of the m-step grid on [a, b]."""
    return real.icc(_pt(a, b, m, i), _pt(a, b, m, i + 1))


def _ext_body(f, A, x, y):
    """x and y are points of A where f is least and greatest."""
    return And(A[x], A[y], ForAll(z, A[z], And(f[x] <= f[z], f[z] <= f[y])))


def _extremes(f, A):
    """f has a least and a greatest value on A, in the EVT's form."""
    return Exists([x, y], _ext_body(f, A, x, y))


@Theorem(
    ForAll(
        [f, a, b, m, i],
        a < b,
        cont_on(f, real.icc(a, b)),
        m >= 1,
        0 <= i,
        i < m,
        _extremes(f, _cell(a, b, m, i)),
    )
)
def _cell_extremes(l):
    """Each grid cell lies in [a, b], so f has extremes on it (§7.6)."""
    f, a, b, m, i = l.fixes()
    l.intros()
    lo_i, hi_i = _pt(a, b, m, i), _pt(a, b, m, i + 1)
    l.have(lo_i < hi_i, by=[_grid_step(a, b, i, m)])
    l.have(
        _cell(a, b, m, i) <= real.icc(a, b),
        by=[
            real.icc.defn(a, b),
            real.icc.defn(lo_i, hi_i),
            _grid_in_icc(a, b, i, m),
            _grid_in_icc(a, b, i + 1, m),
        ],
    )
    l.auto(
        by=[
            cont_on_mono(f, real.icc(a, b), _cell(a, b, m, i)),
            extreme_value_icc_ns(f, lo_i, hi_i),
        ]
    )


def _grid(a, b, m):
    return Lambda(i, _pt(a, b, m, i))


@Theorem(ForAll([a, b, m], a < b, m >= 1, is_partition(_grid(a, b, m), m, a, b)))
def _uniform_partition(l):
    """The m-step grid is a partition of [a, b]."""
    a, b, m = l.fixes()
    l.intros()
    l.unfold(is_partition)
    l.have(ForAll(i, i >= 0, i < m, _pt(a, b, m, i) <= _pt(a, b, m, i + 1)))
    with l:
        i0 = l.fix()
        l.intros()
        l.auto(by=[_grid_step(a, b, i0, m)])
    l.auto(by=[_grid_last(a, b, m)])


u, v, w = Real("u"), Real("v"), Real("w")
k = Int("k")


def _cell_terms(xs, low, high):
    """The weighted cells high[i]·(xs[i+1] - xs[i]) and low[i]·(xs[i+1] - xs[i])."""
    return (
        Lambda(i, high[i] * (xs[i + 1] - xs[i])),
        Lambda(i, low[i] * (xs[i + 1] - xs[i])),
    )


@Theorem(
    ForAll(
        [xs, low, high, Mb, u, k],
        And(low[k] <= high[k], high[k] - low[k] <= Mb),
        xs[k + 1] - xs[k] == u,
        u > 0,
        And(
            rseq.const(RealVal(0))[k]
            <= (_cell_terms(xs, low, high)[0] - _cell_terms(xs, low, high)[1])[k],
            (_cell_terms(xs, low, high)[0] - _cell_terms(xs, low, high)[1])[k]
            <= rseq.const(Mb * u)[k],
        ),
    )
)
def _cell_bound(l):
    """A cell of width u with gap ≤ M contributes between 0 and M·u."""
    xs, low, high, Mb, u, k = l.fixes()
    l.intros()
    hd, ld = _cell_terms(xs, low, high)
    l.have((hd - ld)[k] == (high[k] - low[k]) * u, by=[rseq.sub.defn(hd, ld)])
    l.have(
        And(rseq.const(RealVal(0))[k] == 0, rseq.const(Mb * u)[k] == Mb * u),
        by=[rseq.const.defn(RealVal(0)), rseq.const.defn(Mb * u)],
    )
    l.auto()


@Theorem(ForAll([u, v, w], u > 0, u * (v * ((1 / u) * w)) == v * w))
def _cancel(l):
    """u·(v·(w/u)) = v·w for u > 0."""
    l.fixes()
    l.intros()
    l.auto()


@Theorem(
    ForAll(
        [a, b, m, low, high, Mb],
        a < b,
        m >= 1,
        ForAll(i, 0 <= i, i < m, And(low[i] <= high[i], high[i] - low[i] <= Mb)),
        And(
            0
            <= weighted_sum(_grid(a, b, m), high, m)
            - weighted_sum(_grid(a, b, m), low, m),
            weighted_sum(_grid(a, b, m), high, m) - weighted_sum(_grid(a, b, m), low, m)
            <= Mb * (b - a),
        ),
    )
)
def _gap_bound(l):
    """On the uniform grid the gap is at most M·(b - a) when each cell's is ≤ M."""
    a, b, m, low, high, Mb = l.fixes()
    l.intros()
    d = (1 / ToReal(m)) * (b - a)
    xs_ = _grid(a, b, m)
    l.unfold(weighted_sum)
    hd, ld = _cell_terms(xs_, low, high)
    # Each width is d > 0, so the cell gaps are between 0 and M·d.
    l.have(d > 0, by=[])
    l.have(
        rseq.finsum(hd, m) - rseq.finsum(ld, m) == rseq.finsum(hd - ld, m),
        by=[fs.finsum_sub(hd, ld, m)],
    )
    zero_seq, top = rseq.const(smt.RealVal(0)), rseq.const(Mb * d)
    l.have(
        ForAll(
            i, i >= 0, i < m, And(zero_seq[i] <= (hd - ld)[i], (hd - ld)[i] <= top[i])
        )
    )
    with l:
        i0 = l.fix()
        l.intros()
        l.auto(by=[_cell_bound(xs_, low, high, Mb, d, i0), _grid_step(a, b, i0, m)])
    # Sum the cell bounds: 0 ≤ gap ≤ m·M·d = M·(b - a).
    diff = rseq.finsum(hd - ld, m)
    l.have(
        rseq.finsum(zero_seq, m) <= diff, by=[fs.finsum_le_finsum(zero_seq, hd - ld, m)]
    )
    l.have(diff <= rseq.finsum(top, m), by=[fs.finsum_le_finsum(hd - ld, top, m)])
    l.have(
        rseq.finsum(zero_seq, m) == 0,
        by=[rseq.finsum.defn(zero_seq, m), rseq.cumsum_const(smt.RealVal(0), m)],
    )
    l.have(
        rseq.finsum(top, m) == ToReal(m) * (Mb * d),
        by=[rseq.finsum.defn(top, m), rseq.cumsum_const(Mb * d, m)],
    )
    l.have(ToReal(m) * (Mb * d) == Mb * (b - a), by=[_cancel(ToReal(m), Mb, b - a)])
    l.auto()


e = Real("e")
j = Int("j")
Y2 = smt.Const("Y2", X.sort())


def _setting(f, a, b, m):
    return And(a < b, cont_on(f, real.icc(a, b)), m >= 1)


# Choose a min point and a max point of every cell, once and for all.
@Theorem(
    ForAll(
        [f, a, b, m, i],
        Exists(
            [x, y],
            Implies(
                And(_setting(f, a, b, m), 0 <= i, i < m),
                _ext_body(f, _cell(a, b, m, i), x, y),
            ),
        ),
    )
)
def _exists_cell_extremes(l):
    f, a, b, m, i = l.fixes()
    cond = And(_setting(f, a, b, m), 0 <= i, i < m)
    l.cases(cond)
    pts, _ = l.obtain(
        _extremes(f, _cell(a, b, m, i)), by=[_cell_extremes(f, a, b, m, i)]
    )
    l.exists(*pts)
    l.auto()
    l.exists(RealVal(0), RealVal(0))
    l.auto()


(_cmin, _cmax), _cell_spec = kd.kernel.choose(_exists_cell_extremes)
cell_argmin = define("cell_argmin", [f, a, b, m, i], _cmin(f, a, b, m, i))
cell_argmax = define("cell_argmax", [f, a, b, m, i], _cmax(f, a, b, m, i))
cell_extremes = kd.prove(
    ForAll(
        [f, a, b, m, i],
        And(_setting(f, a, b, m), 0 <= i, i < m),
        _ext_body(
            f, _cell(a, b, m, i), cell_argmin(f, a, b, m, i), cell_argmax(f, a, b, m, i)
        ),
    ),
    by=[_cell_spec, cell_argmin.defn, cell_argmax.defn],
)


def _osc(f, a, b, m, i):
    """The spread of f on cell i of m."""
    return f[cell_argmax(f, a, b, m, i)] - f[cell_argmin(f, a, b, m, i)]


def _worst(f, a, b, m, k):
    return And(
        0 <= k,
        k <= m - 1,
        ForAll(j, 0 <= j, j <= m - 1, _osc(f, a, b, m, j) <= _osc(f, a, b, m, k)),
    )


# Choose a cell with the largest spread.
@Theorem(
    ForAll(
        [f, a, b, m], Exists(k, Implies(_setting(f, a, b, m), _worst(f, a, b, m, k)))
    )
)
def _exists_worst_cell(l):
    f, a, b, m = l.fixes()
    l.cases(_setting(f, a, b, m))
    k0, _ = l.obtain(
        Exists(k, _worst(f, a, b, m, k)),
        by=[exists_argmax(Lambda(j, _osc(f, a, b, m, j)), m - 1)],
    )
    l.exists(k0)
    l.auto()
    l.exists(smt.IntVal(0))
    l.auto()


(_wc,), _worst_spec = kd.kernel.choose(_exists_worst_cell)
worst_cell = define("worst_cell", [f, a, b, m], _wc(f, a, b, m))
worst_cell_spec = kd.prove(
    ForAll(
        [f, a, b, m], _setting(f, a, b, m), _worst(f, a, b, m, worst_cell(f, a, b, m))
    ),
    by=[_worst_spec, worst_cell.defn],
)


def _low(f, a, b, m):
    return Lambda(i, f[cell_argmin(f, a, b, m, i)])


def _high(f, a, b, m):
    return Lambda(i, f[cell_argmax(f, a, b, m, i)])


grid_gap = define(
    "grid_gap",
    [f, a, b, m],
    weighted_sum(_grid(a, b, m), _high(f, a, b, m), m)
    - weighted_sum(_grid(a, b, m), _low(f, a, b, m), m),
)


def _worst_min(f, a, b, m):
    return cell_argmin(f, a, b, m, worst_cell(f, a, b, m))


def _worst_max(f, a, b, m):
    return cell_argmax(f, a, b, m, worst_cell(f, a, b, m))


@Theorem(
    ForAll(
        [f, a, b, m],
        _setting(f, a, b, m),
        And(
            real.icc(a, b)[_worst_min(f, a, b, m)],
            real.icc(a, b)[_worst_max(f, a, b, m)],
            _worst_max(f, a, b, m) - _worst_min(f, a, b, m)
            <= (1 / ToReal(m)) * (b - a),
            _worst_min(f, a, b, m) - _worst_max(f, a, b, m)
            <= (1 / ToReal(m)) * (b - a),
            0 <= grid_gap(f, a, b, m),
            grid_gap(f, a, b, m) <= _osc(f, a, b, m, worst_cell(f, a, b, m)) * (b - a),
        ),
    )
)
def grid_gap_bound(l):
    """On the m-step grid both points of the worst cell lie in [a, b], within a
    step of each other, and the gap is at most its spread times b - a."""
    f, a, b, m = l.fixes()
    l.intro()
    s0 = worst_cell(f, a, b, m)
    l.have(_worst(f, a, b, m, s0), by=[worst_cell_spec(f, a, b, m)])
    l.have(
        _ext_body(
            f, _cell(a, b, m, s0), _worst_min(f, a, b, m), _worst_max(f, a, b, m)
        ),
        by=[cell_extremes(f, a, b, m, s0)],
    )
    l.have(
        ForAll(
            i,
            0 <= i,
            i < m,
            And(
                _low(f, a, b, m)[i] <= _high(f, a, b, m)[i],
                _high(f, a, b, m)[i] - _low(f, a, b, m)[i] <= _osc(f, a, b, m, s0),
            ),
        )
    )
    with l:
        i0 = l.fix()
        l.intros()
        l.auto(by=[cell_extremes(f, a, b, m, i0)])
    l.auto(
        by=[
            grid_gap.defn(f, a, b, m),
            real.icc.defn(a, b),
            real.icc.defn(_pt(a, b, m, s0), _pt(a, b, m, s0 + 1)),
            _grid_in_icc(a, b, s0, m),
            _grid_in_icc(a, b, s0 + 1, m),
            _grid_step(a, b, s0, m),
            _gap_bound(
                a, b, m, _low(f, a, b, m), _high(f, a, b, m), _osc(f, a, b, m, s0)
            ),
        ]
    )


# The hyperreals: worst-cell points and gaps, indexed by the number of steps.
worst_mins = define("worst_mins", [f, a, b], Lambda(n, _worst_min(f, a, b, n)))
worst_maxs = define("worst_maxs", [f, a, b], Lambda(n, _worst_max(f, a, b, n)))
grid_gaps = define("grid_gaps", [f, a, b], Lambda(n, grid_gap(f, a, b, n)))


def _star_facts(f, a, b):
    C, D, G = worst_mins(f, a, b), worst_maxs(f, a, b), grid_gaps(f, a, b)
    return And(
        starset(real.icc(a, b), C),
        starset(real.icc(a, b), D),
        within_star(D - C, epsilon * star_of(2 * (b - a))),
        hle(star_of(RealVal(0)), G),
        hle(G, (starfun(f, D) - starfun(f, C)) * star_of(b - a)),
    )


@Theorem(ForAll([f, a, b], a < b, cont_on(f, real.icc(a, b)), _star_facts(f, a, b)))
def star_grid_gap(l):
    """By Łoś, the pointwise bounds hold at every unlimited number of steps."""
    f, a, b = l.fixes()
    hyps = l.intros()

    def at(lp, m0):
        lp.auto(by=[grid_gap_bound(f, a, b, m0)])

    almost_all(l, _star_facts(f, a, b), hyps, at)
    l.auto()


@Theorem(
    ForAll(
        [f, a, b, e],
        a < b,
        cont_on(f, real.icc(a, b)),
        e > 0,
        hlt(grid_gaps(f, a, b), star_of(e)),
    )
)
def grid_gap_lt(l):
    """Goldblatt Theorem 9.1.1: the gap at unlimited n is infinitesimal. The
    worst cell's points are infinitely close in *[a, b], so share a shadow r,
    and continuity at r makes their values infinitely close."""
    f, a, b, e = l.fixes()
    l.intros()
    I = real.icc(a, b)  # noqa: E741
    C, D = worst_mins(f, a, b), worst_maxs(f, a, b)
    fC, fD, K, K2 = starfun(f, C), starfun(f, D), star_of(b - a), star_of(2 * (b - a))
    zero = star_of(RealVal(0))
    l.have(_star_facts(f, a, b), by=[star_grid_gap(f, a, b)])
    l.have(
        And(limited(C), limited(D)),
        by=[_in_icc(a, b), limited.defn(C), limited.defn(D)],
    )
    r = st(C)
    l.have(is_st(C, r), by=[is_st_st(C)])
    l.have(
        I[r],
        by=[
            real.icc.defn(a, b),
            _in_icc(a, b),
            le_st_of_hle(C, a, r),
            st_le_of_hle(C, b, r),
        ],
    )
    l.have(
        infinitesimal(D - C),
        by=[
            infinitesimal_epsilon,
            limited_star_of(2 * (b - a)),
            infinitesimal_mul_limited(epsilon, K2),
            infinitesimal_of_within_star(D - C, epsilon * K2),
        ],
    )
    l.have(And(D == C + (D - C), (D - C) - zero == D - C), by=_ring)
    l.have(
        is_st(D, r),
        by=[
            is_st.defn(D - C, RealVal(0)),
            approx.defn(D - C, zero),
            is_st_add(C, D - C, r, RealVal(0)),
        ],
    )
    l.have(
        And(is_st(fC, f[r]), is_st(fD, f[r])),
        by=[
            cont_on.defn(f, I),
            ns_cont_within_of_cont_within_at(f, I, r),
            is_st.defn(C, r),
            is_st.defn(D, r),
            is_st.defn(fC, f[r]),
            is_st.defn(fD, f[r]),
        ],
    )
    bound = (fD - fC) * K
    l.have(
        is_st(bound, RealVal(0)),
        by=[
            is_st_sub(fD, fC, f[r], f[r]),
            is_st_star_of(b - a),
            is_st_mul(fD - fC, K, f[r] - f[r], b - a),
        ],
    )
    below = Implies(
        e > 0,
        ForAll(
            [X, Y2], Implies(And(hle(X, Y2), within(Y2 - zero, e)), hlt(X, star_of(e)))
        ),
    )
    l.auto(
        by=[
            is_st.defn(bound, RealVal(0)),
            approx.defn(bound, zero),
            within_of_infinitesimal(bound - zero, e),
            by_transfer(below),
        ]
    )


@Theorem(
    ForAll(
        [f, a, b, e],
        a < b,
        cont_on(f, real.icc(a, b)),
        e > 0,
        _partition_gap(f, a, b, e),
    )
)
def _small_gap_ns(l):
    """The indices with gap below e form a large set, so one is standard."""
    f, a, b, e = l.fixes()
    l.intros()
    lt, ge1 = Lambda(n, grid_gap(f, a, b, n) < e), Lambda(n, n >= 1)
    l.have(
        U[lt],
        by=[
            grid_gap_lt(f, a, b, e),
            hlt.defn(grid_gaps(f, a, b), star_of(e)),
            grid_gaps.defn(f, a, b),
            rseq.const.defn,
        ],
    )
    l.have(eventually(ge1))
    with l:
        l.unfold(eventually)
        l.exists(smt.IntVal(0))
        l.auto()
    l.have(U[ge1 & lt], by=[U_of_eventually(ge1), U_and(ge1, lt)])
    m1, _ = l.obtain(Exists(n, (ge1 & lt)[n]), by=[exists_of_U(ge1 & lt)])
    l.have(And(m1 >= 1, grid_gap(f, a, b, m1) < e), by=[])
    # That grid, with the cell extremes as heights, has gap below e.
    xs1, lo1, hi1 = _grid(a, b, m1), _low(f, a, b, m1), _high(f, a, b, m1)
    l.have(lower_heights(f, xs1, m1, lo1))
    with l:
        l.unfold(lower_heights)
        i0, _ = l.fixes()
        l.intros()
        l.auto(
            by=[
                cell_extremes(f, a, b, m1, i0),
                real.icc.defn(_pt(a, b, m1, i0), _pt(a, b, m1, i0 + 1)),
            ]
        )
    l.have(upper_heights(f, xs1, m1, hi1))
    with l:
        l.unfold(upper_heights)
        i0, _ = l.fixes()
        l.intros()
        l.auto(
            by=[
                cell_extremes(f, a, b, m1, i0),
                real.icc.defn(_pt(a, b, m1, i0), _pt(a, b, m1, i0 + 1)),
            ]
        )
    l.exists(xs1, m1, lo1, hi1)
    l.auto(by=[_uniform_partition(a, b, m1), grid_gap.defn(f, a, b, m1)])


@Theorem(
    ForAll(
        [f, a, b],
        a <= b,
        cont_on(f, real.icc(a, b)),
        Exists(Real("I"), has_darboux_integral(f, a, b, Real("I"))),
    )
)
def exists_darboux_integral_of_cont_on_ns(l):
    """Goldblatt §9.2: continuous functions are integrable. Standard:
    `contrib.analysis.darboux_integral.exists_darboux_integral_of_cont_on`."""
    f, a, b = l.fixes()
    l.intros()
    # Binder name as in exists_darboux_integral_of_small_partition_gaps.
    eps = Real("eps")
    l.have(ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)))
    with l:
        e0 = l.fix()
        l.intro()
        l.cases(a < b)
        l.auto(by=[_small_gap_ns(f, a, b, e0)])
        # a = b: the one-point partition has gap 0.
        pt = Lambda(i, a)
        l.exists(pt, smt.IntVal(0), pt, pt)
        l.auto(
            by=[
                is_partition.defn(pt, smt.IntVal(0), a, b),
                lower_heights.defn(f, pt, smt.IntVal(0), pt),
                upper_heights.defn(f, pt, smt.IntVal(0), pt),
                weighted_sum_zero(pt, pt),
            ]
        )
    l.auto(by=[exists_darboux_integral_of_small_partition_gaps(f, a, b)])
