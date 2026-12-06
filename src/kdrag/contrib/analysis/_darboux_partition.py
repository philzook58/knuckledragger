"""Partitions and weighted rectangles shared by the Darboux proofs."""

from kdrag import Theorem, define
from kdrag.smt import And, Consts, ForAll, If, Ints, Lambda, RealVal, Reals, Store
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .integral import le_of_monotone_steps

xs, zs, lower, upper, low = Consts("xs zs lower upper low", real.RSeq)
f = real.f
a, b, x, rect_lo = Reals("a b x rect_lo")
i, n, k = Ints("i n k")


# Zero-width cells contribute zero and match the tagged-partition convention.
is_partition = define(
    "analysis.is_partition",
    [xs, n, a, b],
    And(
        n >= 0,
        xs[0] == a,
        xs[n] == b,
        ForAll(i, i >= 0, i < n, xs[i] <= xs[i + 1]),
    ),
)


weighted_sum = define(
    "analysis.weighted_partition_sum",
    [xs, lower, n],
    rseq.finsum(Lambda(i, lower[i] * (xs[i + 1] - xs[i])), n),
)


@Theorem(ForAll([xs, lower], weighted_sum(xs, lower, 0) == 0))
def weighted_sum_zero(l):
    xs, lower = l.fixes()
    l.unfold(weighted_sum)
    l.unfold(rseq.finsum)
    terms = Lambda(i, lower[i] * (xs[i + 1] - xs[i]))
    l.auto(by=[rseq.cumsum.defn(terms)])


@Theorem(
    ForAll(
        [xs, lower, n],
        weighted_sum(xs, lower, n + 1)
        == weighted_sum(xs, lower, n) + lower[n] * (xs[n + 1] - xs[n]),
    )
)
def weighted_sum_succ(l):
    xs, lower, n = l.fixes()
    l.unfold(weighted_sum)
    l.auto(by=[rseq.finsum_succ(Lambda(i, lower[i] * (xs[i + 1] - xs[i])), n)])


@Theorem(
    ForAll(
        [xs, lower, n, a],
        n >= 0,
        ForAll(i, i >= 0, i <= n, xs[i] == a),
        weighted_sum(xs, lower, n) == 0,
    )
)
def _weighted_sum_eq_zero_of_constant_points(l):
    xs, lower, n, a = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(xs, lower)])
    k = l.fix()
    _, prior, constant = l.intros()
    l.have(ForAll(i, i >= 0, i <= k, xs[i] == a), by=[])
    l.specialize(constant, k, keep=True)
    l.specialize(constant, k + 1)
    l.auto(by=[weighted_sum_succ(xs, lower, k)])
    l.auto()


N, M = Ints("N M")


def _monotone_prefix(xs, N):
    return ForAll(i, i >= 0, i < N, xs[i] <= xs[i + 1])


def _last_start(xs, n):
    return xs[If(n == 0, 0, n - 1)]


def _partial_weighted_sum(xs, h, n, x):
    return If(
        n == 0, RealVal(0), weighted_sum(xs, h, n - 1) + h[n - 1] * (x - xs[n - 1])
    )


@Theorem(
    ForAll(
        [xs, lower, N, n],
        _monotone_prefix(xs, N),
        n >= 0,
        n <= N,
        _last_start(xs, n) <= xs[0],
        _partial_weighted_sum(xs, lower, n, xs[0]) == 0,
    )
)
def _partial_weighted_sum_at_start(l):
    xs, lower, N, n = l.fixes()
    l.intros()
    l.cases(n == 0, n > 0)
    with l.case(n == 0):
        l.auto()
    with l.case(n > 0):
        l.have(_monotone_prefix(xs, n - 1), by=[])
        l.have(
            ForAll(i, i >= 0, i <= n - 1, And(xs[0] <= xs[i], xs[i] <= xs[n - 1])),
            by=[le_of_monotone_steps(xs, n - 1)],
        )
        l.have(ForAll(i, i >= 0, i <= n - 1, xs[i] == xs[0]), by=[])
        l.auto(by=[_weighted_sum_eq_zero_of_constant_points(xs, lower, n - 1, xs[0])])


@Theorem(
    ForAll(
        [xs, lower, n],
        n >= 0,
        _partial_weighted_sum(xs, lower, n, xs[n]) == weighted_sum(xs, lower, n),
    )
)
def _partial_weighted_sum_at_end(l):
    xs, lower, n = l.fixes()
    l.intro()
    l.cases(n == 0, n > 0)
    l.auto(by=[weighted_sum_zero(xs, lower)])
    l.auto(by=[weighted_sum_succ(xs, lower, n - 1)])


lower_heights = define(
    "analysis.lower_heights",
    [f, xs, n, lower],
    ForAll([i, x], i >= 0, i < n, xs[i] <= x, x <= xs[i + 1], lower[i] <= f[x]),
)
upper_heights = define(
    "analysis.upper_heights",
    [f, xs, n, upper],
    ForAll([i, x], i >= 0, i < n, xs[i] <= x, x <= xs[i + 1], f[x] <= upper[i]),
)


@Theorem(
    ForAll(
        [zs, low, k, n, x, rect_lo],
        n >= 0,
        k >= n,
        weighted_sum(Store(zs, k + 1, x), Store(low, k, rect_lo), n)
        == weighted_sum(zs, low, n),
    )
)
def _weighted_sum_store_beyond_prefix(l):
    zs, low, k, n, x, rect_lo = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    stored_points, stored_heights = Store(zs, k + 1, x), Store(low, k, rect_lo)
    l.intro()
    l.auto(
        by=[
            weighted_sum_zero(stored_points, stored_heights),
            weighted_sum_zero(zs, low),
        ]
    )
    j = l.fix()
    l.intros()
    l.auto(
        by=[
            weighted_sum_succ(stored_points, stored_heights, j),
            weighted_sum_succ(zs, low, j),
        ]
    )
    l.auto()


@Theorem(
    ForAll(
        [zs, low, k, x, rect_lo],
        k >= 0,
        weighted_sum(Store(zs, k + 1, x), Store(low, k, rect_lo), k + 1)
        == weighted_sum(zs, low, k) + rect_lo * (x - zs[k]),
    )
)
def _weighted_sum_append(l):
    zs, low, k, x, rect_lo = l.fixes()
    l.intro()
    l.auto(
        by=[
            _weighted_sum_store_beyond_prefix(zs, low, k, k, x, rect_lo),
            weighted_sum_succ(Store(zs, k + 1, x), Store(low, k, rect_lo), k),
        ]
    )
