"""Dense oscillation and the Dirichlet function."""

from kdrag import Theorem, define
from kdrag.smt import And, Consts, Exists, ForAll, If, Ints, Lambda, Reals, RealVal
import kdrag.int as int_
import kdrag.real as real
from kdrag.real.cont import f as _real_f

from .darboux_integral import (
    _partition_gap,
    has_darboux_integral,
    is_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)
from .darboux_interval import partition_gap_of_integrable
from .integral import le_of_monotone_steps
from .rational import exists_irrational_between, exists_rational_between, is_rational

f = _real_f
xs, lo, hi = Consts("xs lo hi", real.RSeq)
a, b, x, y, u, v, I = Reals("a b x y u v I")
i, n = Ints("i n")


def _oscillates_between(f, a, b, u, v):
    return ForAll(
        [x, y],
        a <= x,
        x < y,
        y <= b,
        Exists(upt, x < upt, upt < y, f[upt] <= u),
    ) & ForAll(
        [x, y],
        a <= x,
        x < y,
        y <= b,
        Exists(upt, x < upt, upt < y, v <= f[upt]),
    )


upt = Reals("pt")[0]


@Theorem(
    ForAll(
        [xs, lo, hi, n, u, v],
        n >= 0,
        ForAll(
            i,
            i >= 0,
            i < n,
            (hi[i] - lo[i]) * (xs[i + 1] - xs[i]) >= (v - u) * (xs[i + 1] - xs[i]),
        ),
        weighted_sum(xs, hi, n) - weighted_sum(xs, lo, n) >= (v - u) * (xs[n] - xs[0]),
    )
)
def _weighted_gap_ge_of_cell_gaps(l):
    xs, lo, hi, n, u, v = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(xs, lo), weighted_sum_zero(xs, hi)])
    cell = l.fix()
    _, prefix, gaps = l.intros()
    l.have(
        ForAll(
            i,
            i >= 0,
            i < cell,
            (hi[i] - lo[i]) * (xs[i + 1] - xs[i]) >= (v - u) * (xs[i + 1] - xs[i]),
        ),
        by=[],
    )
    l.specialize(gaps, cell)
    l.auto(by=[weighted_sum_succ(xs, lo, cell), weighted_sum_succ(xs, hi, cell)])


@Theorem(
    ForAll(
        [f, a, b, u, v, xs, n, lo, hi],
        _oscillates_between(f, a, b, u, v),
        is_partition(xs, n, a, b),
        lower_heights(f, xs, n, lo),
        upper_heights(f, xs, n, hi),
        weighted_sum(xs, hi, n) - weighted_sum(xs, lo, n) >= (v - u) * (b - a),
    )
)
def _gap_ge_of_oscillates_between(l):
    f, a, b, u, v, xs, n, lo, hi = l.fixes()
    oscillates, partition, lower, upper = l.intros()
    below, above = l.andE(oscillates)
    l.unfold(is_partition, at=partition)
    l.have(
        ForAll(i, i >= 0, i <= n, And(a <= xs[i], xs[i] <= b)),
        by=[le_of_monotone_steps(xs, n)],
    )
    l.have(
        ForAll(
            i,
            i >= 0,
            i < n,
            (hi[i] - lo[i]) * (xs[i + 1] - xs[i]) >= (v - u) * (xs[i + 1] - xs[i]),
        )
    )
    with l:
        cell = l.fix()
        l.intros()
        left, right = xs[cell], xs[cell + 1]
        l.have(left <= right, by=[])
        l.cases(left == right, left < right)
        with l.case(left == right):
            l.auto()
        with l.case(left < right):
            l.specialize(below, left, right)
            l.specialize(above, left, right)
            low_point = l.have(Exists(upt, left < upt, upt < right, f[upt] <= u), by=[])
            high_point = l.have(
                Exists(upt, left < upt, upt < right, v <= f[upt]), by=[]
            )
            low_point, _ = l.obtain(low_point)
            high_point, _ = l.obtain(high_point)
            l.have(lo[cell] <= u, by=[lower_heights.defn(f, xs, n, lo)])
            l.have(v <= hi[cell], by=[upper_heights.defn(f, xs, n, hi)])
            l.auto()
    l.auto(by=[_weighted_gap_ge_of_cell_gaps(xs, lo, hi, n, u, v)])


@Theorem(
    ForAll(
        [f, a, b, u, v],
        a < b,
        u < v,
        _oscillates_between(f, a, b, u, v),
        ~Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def not_darboux_integrable_of_dense_oscillation(l):
    """A fixed nonzero oscillation on every open cell prevents integrability."""
    f, a, b, u, v = l.fixes()
    l.intros()
    l.contra()
    epsilon = (v - u) * (b - a)
    gap = l.have(
        _partition_gap(f, a, b, epsilon),
        by=[partition_gap_of_integrable(f, a, b, epsilon)],
    )
    (xs, n, lo, hi), _ = l.obtain(gap)
    l.auto(by=[_gap_ge_of_oscillates_between(f, a, b, u, v, xs, n, lo, hi)])


dirichlet = define(
    "analysis.dirichlet", [x], If(is_rational(x), RealVal(1), RealVal(0))
)


@Theorem(
    ForAll(
        [a, b],
        a < b,
        ~Exists(I, has_darboux_integral(Lambda(x, dirichlet(x)), a, b, I)),
    )
)
def dirichlet_not_darboux_integrable(l):
    """Abbott 7.3.3. Dirichlet's function fails the small-gap criterion."""
    a, b = l.fixes()
    l.intro()
    f = Lambda(x, dirichlet(x))
    l.have(_oscillates_between(f, a, b, RealVal(0), RealVal(1)))
    with l:
        l.split()
        for dense in (exists_irrational_between, exists_rational_between):
            with l:
                left, right = l.fixes()
                l.intros()
                l.auto(by=[dirichlet.defn, dense(left, right)])
    l.auto(by=[not_darboux_integrable_of_dense_oscillation(f, a, b, 0, 1)])
