"""Small covers of fixed oscillation sets of Darboux-integrable functions."""

from kdrag import Theorem
from kdrag.smt import (
    And,
    Const,
    Consts,
    Exists,
    ForAll,
    If,
    Ints,
    Lambda,
    Or,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.int as int_
import kdrag.real as real
from kdrag.real import rseq

from .darboux_integral import (
    _partition_gap,
    has_darboux_integral,
    is_partition,
    lower_heights,
    partition_gap_of_integrable,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .null_cover import (
    _nonnegative_lengths,
    countable_interval_cover,
    finite_interval_cover,
    interval_lengths,
    is_measure_zero,
)
from .oscillation import alpha_cont_within_at, oscillation_set

f = Const("f", real.RFun)
xs, lo, hi, L, U, h = Consts("xs lo hi L U h", real.RSeq)
n, i = Ints("n i")
a, b, p, x, y, alpha, delta, eps, eta, I = Reals("a b p x y alpha delta eps eta I")


@Theorem(
    ForAll(
        [xs, n, p],
        n >= 0,
        xs[0] <= p,
        p <= xs[n],
        Exists(i, i >= 0, i <= n, Or(p == xs[i], And(i < n, xs[i] < p, p < xs[i + 1]))),
    )
)
def _exists_vertex_or_cell(l):
    xs, n, p = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intros()
    l.exists(n - n)
    l.auto()
    cell = l.fix()
    _, earlier, _, _ = l.intros()
    l.cases(
        p <= xs[cell],
        And(xs[cell] < p, p < xs[cell + 1]),
        And(xs[cell] < p, p == xs[cell + 1]),
    )
    with l.case(p <= xs[cell]):
        witness = l.have(
            Exists(
                i,
                i >= 0,
                i <= cell,
                Or(p == xs[i], And(i < cell, xs[i] < p, p < xs[i + 1])),
            ),
            by=[],
        )
        k, _ = l.obtain(witness)
        l.exists(k)
        l.auto()
    with l.case(And(xs[cell] < p, p < xs[cell + 1])):
        l.exists(cell)
        l.auto()
    with l.case(And(xs[cell] < p, p == xs[cell + 1])):
        l.exists(cell + 1)
        l.auto()


@Theorem(
    ForAll(
        [f, a, b, xs, n, lo, hi, i, p, alpha],
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        i >= 0,
        i < n,
        xs[i] < p,
        p < xs[i + 1],
        hi[i] - lo[i] < alpha,
        alpha_cont_within_at(f, real.icc(a, b), p, alpha),
    )
)
def _alpha_cont_of_small_cell_gap(l):
    f, a, b, xs, n, lo, hi, i, p, alpha = l.fixes()
    l.intros()
    l.unfold(alpha_cont_within_at)
    radius = real.min(p - xs[i], xs[i + 1] - p)
    margins = real.min.defn(p - xs[i], xs[i + 1] - p)
    l.exists(radius)
    l.split()
    with l:
        l.auto(by=[margins])
    with l:
        x, y = l.fixes()
        l.intros()
        l.have(
            And(xs[i] <= x, x <= xs[i + 1], xs[i] <= y, y <= xs[i + 1]),
            by=[margins, real.abs.defn(p - x), real.abs.defn(p - y)],
        )
        l.have(
            And(lo[i] <= f[x], lo[i] <= f[y]),
            by=[lower_heights.defn(f, xs, n, lo)],
        )
        l.have(
            And(f[x] <= hi[i], f[y] <= hi[i]),
            by=[upper_heights.defn(f, xs, n, hi)],
        )
        l.auto(by=[real.abs.defn(f[x] - f[y])])


def _cover_lo(xs, n, eta):
    return Lambda(i, If(i <= n, xs[i] - eta, RealVal(0)))


def _cover_hi(xs, n, lo, hi, alpha, eta):
    return Lambda(
        i,
        If(
            i <= n,
            If(And(i < n, hi[i] - lo[i] >= alpha), xs[i + 1], xs[i]) + eta,
            RealVal(0),
        ),
    )


@Theorem(
    ForAll(
        [f, a, b, xs, n, lo, hi, alpha, eta],
        eta > 0,
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        finite_interval_cover(
            oscillation_set(f, real.icc(a, b), alpha),
            _cover_lo(xs, n, eta),
            _cover_hi(xs, n, lo, hi, alpha, eta),
            n + 1,
        ),
    )
)
def _finite_cover_of_partition(l):
    f, a, b, xs, n, lo, hi, alpha, eta = l.fixes()
    _, part, _, _ = l.intros()
    l.unfold(is_partition, at=part)
    l.unfold(finite_interval_cover)
    p = l.fix()
    l.intro()
    A = real.icc(a, b)
    l.have(
        And(xs[0] <= p, p <= xs[n], ~alpha_cont_within_at(f, A, p, alpha)),
        by=[oscillation_set.defn(f, A, alpha), real.icc.defn(a, b)],
    )
    location = l.have(
        Exists(i, i >= 0, i <= n, Or(p == xs[i], And(i < n, xs[i] < p, p < xs[i + 1]))),
        by=[_exists_vertex_or_cell(xs, n, p)],
    )
    cell, _ = l.obtain(location)
    l.cases(p == xs[cell], And(cell < n, xs[cell] < p, p < xs[cell + 1]))
    with l.case(p == xs[cell]):
        l.exists(cell)
        l.auto()
    with l.case(And(cell < n, xs[cell] < p, p < xs[cell + 1])):
        l.have(
            hi[cell] - lo[cell] >= alpha,
            by=[_alpha_cont_of_small_cell_gap(f, a, b, xs, n, lo, hi, cell, p, alpha)],
        )
        l.exists(cell)
        l.auto()


@Theorem(
    ForAll(
        [xs, lo, hi, n, L, U, alpha, eta],
        n >= 0,
        alpha > 0,
        ForAll(
            i,
            i >= 0,
            i < n,
            alpha * interval_lengths(L, U)[i]
            <= (hi[i] - lo[i]) * (xs[i + 1] - xs[i]) + 2 * alpha * eta,
        ),
        alpha * rseq.finsum(interval_lengths(L, U), n)
        <= weighted_sum(xs, hi, n)
        - weighted_sum(xs, lo, n)
        + 2 * alpha * ToReal(n) * eta,
    )
)
def _sum_cell_lengths(l):
    xs, lo, hi, n, L, U, alpha, eta = l.fixes()
    l.intro()
    l.intro()
    lengths = interval_lengths(L, U)
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(
        by=[
            weighted_sum_zero(xs, lo),
            weighted_sum_zero(xs, hi),
            rseq.finsum.defn(lengths, 0),
            rseq.cumsum.defn(lengths),
        ]
    )
    cell = l.fix()
    _, ih, compare = l.intros()
    # The comparison for the first cell + 1 cells restricts to the first cell cells.
    # Instantiate it at an explicit index: a one-shot `have` here depended on seed and import state (#235).
    smaller = l.have(
        ForAll(
            i,
            i >= 0,
            i < cell,
            alpha * lengths[i]
            <= (hi[i] - lo[i]) * (xs[i + 1] - xs[i]) + 2 * alpha * eta,
        )
    )
    with l:
        j = l.fix()
        l.intros()
        l.specialize(compare, j, keep=True)
        l.auto()
    l.specialize(ih, smaller)
    l.specialize(compare, cell)
    l.auto(
        by=[
            weighted_sum_succ(xs, lo, cell),
            weighted_sum_succ(xs, hi, cell),
            rseq.finsum_succ(lengths, cell),
        ]
    )


@Theorem(
    ForAll(
        [f, a, b, xs, n, lo, hi, alpha, eta],
        alpha > 0,
        eta > 0,
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        alpha
        * rseq.finsum(
            interval_lengths(
                _cover_lo(xs, n, eta), _cover_hi(xs, n, lo, hi, alpha, eta)
            ),
            n + 1,
        )
        <= weighted_sum(xs, hi, n)
        - weighted_sum(xs, lo, n)
        + 2 * alpha * ToReal(n + 1) * eta,
    )
)
def _cover_length_bound(l):
    f, a, b, xs, n, lo, hi, alpha, eta = l.fixes()
    _, _, part, _, _ = l.intros()
    l.unfold(is_partition, at=part)
    L, U = _cover_lo(xs, n, eta), _cover_hi(xs, n, lo, hi, alpha, eta)
    lengths = interval_lengths(L, U)
    l.have(
        ForAll(
            i,
            i >= 0,
            i < n,
            alpha * lengths[i]
            <= (hi[i] - lo[i]) * (xs[i + 1] - xs[i]) + 2 * alpha * eta,
        )
    )
    with l:
        cell = l.fix()
        l.intros()
        l.have(xs[cell] <= xs[cell + 1], by=[])
        l.have(lo[cell] <= f[xs[cell]], by=[lower_heights.defn(f, xs, n, lo)])
        l.have(f[xs[cell]] <= hi[cell], by=[upper_heights.defn(f, xs, n, hi)])
        l.cases(hi[cell] - lo[cell] >= alpha, hi[cell] - lo[cell] < alpha)
        with l.case(hi[cell] - lo[cell] >= alpha):
            l.have(lengths[cell] == xs[cell + 1] - xs[cell] + 2 * eta, by=[])
            l.auto()
        with l.case(hi[cell] - lo[cell] < alpha):
            l.have(lengths[cell] == 2 * eta, by=[])
            l.auto()
    l.have(
        alpha * rseq.finsum(lengths, n)
        <= weighted_sum(xs, hi, n)
        - weighted_sum(xs, lo, n)
        + 2 * alpha * ToReal(n) * eta,
        by=[_sum_cell_lengths(xs, lo, hi, n, L, U, alpha, eta)],
    )
    # The last cell has no height. Leaving its length to the final step depended on import state.
    l.have(lengths[n] == 2 * eta, by=[])
    succ = l.have(
        rseq.finsum(lengths, n + 1) == rseq.finsum(lengths, n) + 2 * eta,
        by=[rseq.finsum_succ(lengths, n)],
    )
    l.rw(succ)
    l.auto()


@Theorem(
    ForAll(
        [f, a, b, alpha, eps],
        alpha > 0,
        eps > 0,
        _partition_gap(f, a, b, alpha * eps / 2),
        Exists(
            [L, U, n],
            n >= 0,
            finite_interval_cover(oscillation_set(f, real.icc(a, b), alpha), L, U, n),
            _nonnegative_lengths(L, U),
            ForAll(i, i >= n, L[i] == U[i]),
            rseq.finsum(interval_lengths(L, U), n) < eps,
        ),
    )
)
def exists_small_cover_of_oscillation_set(l):
    """Abbott 7.6.12(a). Cover high-gap cells and the partition vertices."""
    f, a, b, alpha, epsilon = l.fixes()
    _, _, gap = l.intros()
    (xs, n, lo, hi), _ = l.obtain(gap)
    l.have(n >= 0, by=[is_partition.defn(xs, n, a, b)])
    amount = l.have(Exists(eta, eta > 0, 2 * ToReal(n + 1) * eta == epsilon / 2))
    with l:
        l.exists(epsilon / (4 * ToReal(n + 1)))
        l.auto()
    pad, _ = l.obtain(amount)
    L, U = _cover_lo(xs, n, pad), _cover_hi(xs, n, lo, hi, alpha, pad)
    l.exists(L, U, n + 1)
    l.split()
    l.auto()
    l.auto(by=[_finite_cover_of_partition(f, a, b, xs, n, lo, hi, alpha, pad)])
    with l:
        l.fix()
        l.intro()
        l.have(
            ForAll(i, i >= 0, i < n, xs[i] <= xs[i + 1]),
            by=[is_partition.defn(xs, n, a, b)],
        )
        l.auto()
    with l:
        l.auto()
    with l:
        l.auto(by=[_cover_length_bound(f, a, b, xs, n, lo, hi, alpha, pad)])


@Theorem(
    ForAll(
        [h, n],
        ForAll(i, i >= n, h[i] == 0),
        rseq.has_sum(h, rseq.finsum(h, n)),
    )
)
def has_sum_finsum_of_zero_tail(l):
    """A series that vanishes from n onward sums to its n-term prefix."""
    h, n = l.fixes()
    zero = l.intro()
    total = rseq.finsum(h, n)
    constant = l.have(ForAll(i, i >= 0, rseq.finsum(h, n + i) == total))
    with l:
        k = l.fix()
        l.intro()
        l.induct(k, using=int_.induct_nat)
        l.auto()
        step = l.fix()
        l.intros()
        l.specialize(zero, n + step)
        l.auto(by=[rseq.finsum_succ(h, n + step)])
        l.assumption()
    l.unfold(rseq.has_sum)
    l.unfold(rseq.has_lim)
    l.fix()
    l.intro()
    l.exists(n)
    index = l.fix()
    l.intro()
    l.specialize(constant, index - n)
    l.have(rseq.finsum(h, index) == total, by=[])
    l.auto(by=[rseq.finsum.defn(h, index), real.abs.defn(0)])


@Theorem(
    ForAll(
        [f, a, b, I, alpha],
        has_darboux_integral(f, a, b, I),
        alpha > 0,
        is_measure_zero(oscillation_set(f, real.icc(a, b), alpha)),
    )
)
def is_measure_zero_oscillation_set_of_darboux_integrable(l):
    """Every fixed positive oscillation scale is null for an integrable function."""
    f, a, b, I, alpha = l.fixes()
    l.intros()
    l.unfold(is_measure_zero)
    epsilon = l.fix()
    l.intro()
    l.have(Exists(I, has_darboux_integral(f, a, b, I)))
    with l:
        l.exists(I)
        l.assumption()
    l.have(
        _partition_gap(f, a, b, alpha * epsilon / 2),
        by=[partition_gap_of_integrable(f, a, b, alpha * epsilon / 2)],
    )
    bad = oscillation_set(f, real.icc(a, b), alpha)
    cover = l.have(
        Exists(
            [L, U, n],
            n >= 0,
            finite_interval_cover(bad, L, U, n),
            _nonnegative_lengths(L, U),
            ForAll(i, i >= n, L[i] == U[i]),
            rseq.finsum(interval_lengths(L, U), n) < epsilon,
        ),
        by=[exists_small_cover_of_oscillation_set(f, a, b, alpha, epsilon)],
    )
    (left, right, count), facts = l.obtain(cover)
    _, covers, _, zero, _ = l.andE(facts)
    lengths = interval_lengths(left, right)
    l.have(ForAll(i, i >= count, lengths[i] == 0))
    with l:
        cell = l.fix()
        l.intro()
        l.specialize(zero, cell)
        l.auto()
    l.exists(left, right, rseq.finsum(lengths, count))
    l.split()
    with l:
        l.unfold(finite_interval_cover, at=covers)
        l.unfold(countable_interval_cover)
        point = l.fix()
        l.intro()
        covered = l.have(
            Exists(i, i >= 0, i < count, left[i] < point, point < right[i]), by=[]
        )
        cell, _ = l.obtain(covered)
        l.exists(cell)
        l.auto()
    l.assumption()
    l.auto(by=[has_sum_finsum_of_zero_tail(lengths, count)])
    l.assumption()
