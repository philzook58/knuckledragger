"""Joining Darboux estimates across adjacent closed intervals."""

from kdrag import Theorem, define
from kdrag.smt import And, Consts, Exists, ForAll, If, Ints, IntVal, Lambda, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real

from .cont import cont_on, cont_on_mono
from .darboux_integral import (
    _partition_gap,
    darboux_partition_integrability_criterion,
    exists_darboux_integral_of_cont_on,
    has_darboux_integral,
    is_partition,
    lower_heights,
    upper_heights,
    weighted_sum,
    weighted_sum_succ,
    weighted_sum_zero,
)

f = real.f
xs, ys, lo, hi, left_lo, left_hi, right_lo, right_hi = Consts(
    "xs ys lo hi left_lo left_hi right_lo right_hi", real.RSeq
)
i, n, m, k = Ints("i n m k")
a, b, c, x, B, I, eps, eta = Reals("a b c x B I eps eta")


_join_cells = define(
    "analysis.join_partition_cells",
    [xs, ys, n],
    Lambda(i, If(i < n, xs[i], ys[i - n])),
)


@Theorem(
    ForAll(
        [xs, ys, lo, hi, n, k],
        xs[n] == ys[0],
        k >= 0,
        k <= n,
        weighted_sum(_join_cells(xs, ys, n), _join_cells(lo, hi, n), k)
        == weighted_sum(xs, lo, k),
    )
)
def _weighted_sum_join_prefix(l):
    xs, ys, lo, hi, n, k = l.fixes()
    l.intro()
    l.intro()
    points, heights = _join_cells(xs, ys, n), _join_cells(lo, hi, n)
    l.induct(k, using=int_.induct_nat)
    l.intro()
    l.auto(by=[weighted_sum_zero(points, heights), weighted_sum_zero(xs, lo)])
    cell = l.fix()
    l.intros()
    l.auto(
        by=[
            weighted_sum_succ(points, heights, cell),
            weighted_sum_succ(xs, lo, cell),
            _join_cells.defn(xs, ys, n),
            _join_cells.defn(lo, hi, n),
        ]
    )


@Theorem(
    ForAll(
        [xs, ys, lo, hi, n, m],
        xs[n] == ys[0],
        n >= 0,
        m >= 0,
        weighted_sum(_join_cells(xs, ys, n), _join_cells(lo, hi, n), n + m)
        == weighted_sum(xs, lo, n) + weighted_sum(ys, hi, m),
    )
)
def weighted_sum_join(l):
    """Joining at a shared endpoint adds the weighted sums."""
    xs, ys, lo, hi, n, m = l.fixes()
    l.intros()
    points, heights = _join_cells(xs, ys, n), _join_cells(lo, hi, n)
    l.induct(m, using=int_.induct_nat)
    l.auto(
        by=[_weighted_sum_join_prefix(xs, ys, lo, hi, n, n), weighted_sum_zero(ys, hi)]
    )
    cell = l.fix()
    l.intros()
    l.auto(
        by=[
            weighted_sum_succ(points, heights, n + cell),
            weighted_sum_succ(ys, hi, cell),
            _join_cells.defn(xs, ys, n),
            _join_cells.defn(lo, hi, n),
        ]
    )


@Theorem(
    ForAll(
        [xs, ys, n, m, a, c, b],
        is_partition(xs, n, a, c),
        is_partition(ys, m, c, b),
        is_partition(_join_cells(xs, ys, n), n + m, a, b),
    )
)
def _is_partition_join(l):
    xs, ys, n, m, a, c, b = l.fixes()
    l.unfold(is_partition)
    left, right = l.intros()
    _, _, _, left_steps = l.andE(left)
    _, _, _, right_steps = l.andE(right)
    l.split()
    l.auto()
    l.auto(by=[_join_cells.defn(xs, ys, n)])
    l.auto(by=[_join_cells.defn(xs, ys, n)])
    cell = l.fix()
    l.intros()
    l.specialize(left_steps, cell)
    l.specialize(right_steps, cell - n)
    l.auto(by=[_join_cells.defn(xs, ys, n)])


def _join_heights_statement(heights):
    return ForAll(
        [f, xs, ys, lo, hi, n, m],
        xs[n] == ys[0],
        n >= 0,
        m >= 0,
        heights(f, xs, n, lo),
        heights(f, ys, m, hi),
        heights(f, _join_cells(xs, ys, n), n + m, _join_cells(lo, hi, n)),
    )


def _prove_join_heights(l, heights):
    f, xs, ys, lo, hi, n, m = l.fixes()
    l.unfold(heights)
    _, _, _, left, right = l.intros()
    cell, value = l.fixes()
    l.intros()
    l.specialize(left, cell, value)
    l.specialize(right, cell - n, value)
    l.auto(by=[_join_cells.defn(xs, ys, n), _join_cells.defn(lo, hi, n)])


@Theorem(_join_heights_statement(lower_heights))
def _lower_heights_join(l):
    _prove_join_heights(l, lower_heights)


@Theorem(_join_heights_statement(upper_heights))
def _upper_heights_join(l):
    _prove_join_heights(l, upper_heights)


@Theorem(
    ForAll(
        [f, a, c, b, eps, eta],
        _partition_gap(f, a, c, eps),
        _partition_gap(f, c, b, eta),
        _partition_gap(f, a, b, eps + eta),
    )
)
def partition_gap_join(l):
    """The gap of the joined partition is the sum of the individual gaps."""
    f, a, c, b, eps, eta = l.fixes()
    left, right = l.intros()
    (xs, n, left_low, left_high), left_facts = l.obtain(left)
    (ys, m, right_low, right_high), right_facts = l.obtain(right)
    l.andE(left_facts)
    l.andE(right_facts)
    l.have(
        And(n >= 0, m >= 0, xs[n] == ys[0]),
        by=[is_partition.defn(xs, n, a, c), is_partition.defn(ys, m, c, b)],
    )
    points = _join_cells(xs, ys, n)
    low, high = (
        _join_cells(left_low, right_low, n),
        _join_cells(left_high, right_high, n),
    )
    l.exists(points, n + m, low, high)
    l.split()
    l.auto(by=[_is_partition_join(xs, ys, n, m, a, c, b)])
    l.auto(by=[_lower_heights_join(f, xs, ys, left_low, right_low, n, m)])
    l.auto(by=[_upper_heights_join(f, xs, ys, left_high, right_high, n, m)])
    l.auto(
        by=[
            weighted_sum_join(xs, ys, left_low, right_low, n, m),
            weighted_sum_join(xs, ys, left_high, right_high, n, m),
        ]
    )


def _bounded_on(f, a, b, B):
    return ForAll(x, a <= x, x <= b, real.abs(f[x]) <= B)


@Theorem(
    ForAll(
        [f, a, b, B, eps],
        a <= b,
        _bounded_on(f, a, b, B),
        2 * B * (b - a) < eps,
        _partition_gap(f, a, b, eps),
    )
)
def partition_gap_of_abs_le(l):
    """One cell suffices when its width times the oscillation bound is small."""
    f, a, b, B, eps = l.fixes()
    _, bounded, _ = l.intros()
    points = Lambda(i, If(i <= 0, a, b))
    low, high = Lambda(i, -B), Lambda(i, B)
    l.exists(points, IntVal(1), low, high)
    l.split()
    with l:
        l.unfold(is_partition)
        l.auto()
    for heights in (lower_heights, upper_heights):
        with l:
            l.unfold(heights)
            _, value = l.fixes()
            l.intros()
            l.specialize(bounded, value)
            l.auto(by=[real.abs.defn(f[value])])
    l.auto(
        by=[
            weighted_sum_succ(points, low, 0),
            weighted_sum_zero(points, low),
            weighted_sum_succ(points, high, 0),
            weighted_sum_zero(points, high),
        ]
    )


@Theorem(ForAll([f, a], Exists(I, has_darboux_integral(f, a, a, I))))
def exists_darboux_integral_same_endpoint(l):
    """An interval of zero length is integrable for any integrand."""
    f, a = l.fixes()
    l.rw(darboux_partition_integrability_criterion(f, a, a))
    epsilon = l.fix()
    l.intro()
    l.have(_bounded_on(f, a, a, real.abs(f[a])), by=[])
    l.auto(by=[partition_gap_of_abs_le(f, a, a, real.abs(f[a]), epsilon)])


@Theorem(
    ForAll(
        [f, a, b, eps],
        Exists(I, has_darboux_integral(f, a, b, I)),
        eps > 0,
        _partition_gap(f, a, b, eps),
    )
)
def partition_gap_of_integrable(l):
    """Extract a small-gap partition at a specified tolerance."""
    f, a, b, epsilon = l.fixes()
    _, positive = l.intros()
    gaps = l.have(
        ForAll(eps, eps > 0, _partition_gap(f, a, b, eps)),
        by=[darboux_partition_integrability_criterion(f, a, b)],
    )
    l.specialize(gaps, epsilon, positive)
    l.assumption()


@Theorem(
    ForAll(
        [f, a, c, b],
        Exists(I, has_darboux_integral(f, a, c, I)),
        Exists(I, has_darboux_integral(f, c, b, I)),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_join(l):
    """Integrability on adjacent intervals implies integrability on their union."""
    f, a, c, b = l.fixes()
    l.intros()
    l.rw(darboux_partition_integrability_criterion(f, a, b))
    epsilon = l.fix()
    l.intro()
    half = epsilon / 2
    l.have(
        _partition_gap(f, a, c, half), by=[partition_gap_of_integrable(f, a, c, half)]
    )
    l.have(
        _partition_gap(f, c, b, half), by=[partition_gap_of_integrable(f, c, b, half)]
    )
    l.auto(by=[partition_gap_join(f, a, c, b, half, half)])


@Theorem(
    ForAll(
        [a, b, B, eps],
        a < b,
        B >= 0,
        eps > 0,
        Exists(eta, eta > 0, eta < b - a, 2 * B * eta < eps / 2),
    )
)
def _exists_short_cell_width(l):
    a, b, B, eps = l.fixes()
    l.intros()
    bound = eps / (4 * (B + 1))
    l.have(And(bound > 0, 4 * (B + 1) * bound == eps), by=[])
    l.exists(If(bound < b - a, bound / 2, (b - a) / 2))
    l.auto()


@Theorem(
    ForAll(
        [f, a, b, B],
        a <= b,
        _bounded_on(f, a, b, B),
        ForAll(c, a < c, c < b, Exists(I, has_darboux_integral(f, c, b, I))),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_integrable_right_subintervals(l):
    """Abbott 7.3.2. Trim a short cell from the left endpoint."""
    f, a, b, B = l.fixes()
    _, bounded, integrable = l.intros()
    l.cases(a == b, a < b)
    with l.case(a == b):
        l.auto(by=[exists_darboux_integral_same_endpoint(f, a)])
    with l.case(a < b):
        l.rw(darboux_partition_integrability_criterion(f, a, b))
        epsilon = l.fix()
        l.intro()
        l.specialize(bounded, a, keep=True)
        l.have(B >= 0, by=[real.abs.defn(f[a])])
        short = l.have(
            Exists(eta, eta > 0, eta < b - a, 2 * B * eta < epsilon / 2),
            by=[_exists_short_cell_width(a, b, B, epsilon)],
        )
        width, _ = l.obtain(short)
        cut = a + width
        half = epsilon / 2
        l.have(_bounded_on(f, a, cut, B), by=[])
        l.have(
            _partition_gap(f, a, cut, half),
            by=[partition_gap_of_abs_le(f, a, cut, B, half)],
        )
        l.specialize(integrable, cut)
        l.have(
            _partition_gap(f, cut, b, half),
            by=[partition_gap_of_integrable(f, cut, b, half)],
        )
        l.auto(by=[partition_gap_join(f, a, cut, b, half, half)])


@Theorem(
    ForAll(
        [f, a, b, B],
        a <= b,
        _bounded_on(f, a, b, B),
        ForAll(c, a < c, c < b, Exists(I, has_darboux_integral(f, a, c, I))),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_integrable_left_subintervals(l):
    """Abbott 7.3.2 at the right endpoint."""
    f, a, b, B = l.fixes()
    _, bounded, integrable = l.intros()
    l.cases(a == b, a < b)
    with l.case(a == b):
        l.auto(by=[exists_darboux_integral_same_endpoint(f, a)])
    with l.case(a < b):
        l.rw(darboux_partition_integrability_criterion(f, a, b))
        epsilon = l.fix()
        l.intro()
        l.specialize(bounded, b, keep=True)
        l.have(B >= 0, by=[real.abs.defn(f[b])])
        short = l.have(
            Exists(eta, eta > 0, eta < b - a, 2 * B * eta < epsilon / 2),
            by=[_exists_short_cell_width(a, b, B, epsilon)],
        )
        width, _ = l.obtain(short)
        cut = b - width
        half = epsilon / 2
        l.have(_bounded_on(f, cut, b, B), by=[])
        l.have(
            _partition_gap(f, cut, b, half),
            by=[partition_gap_of_abs_le(f, cut, b, B, half)],
        )
        l.specialize(integrable, cut)
        l.have(
            _partition_gap(f, a, cut, half),
            by=[partition_gap_of_integrable(f, a, cut, half)],
        )
        l.auto(by=[partition_gap_join(f, a, cut, b, half, half)])


@Theorem(
    ForAll(
        [f, a, b, c, B],
        a <= c,
        c <= b,
        _bounded_on(f, a, b, B),
        cont_on(f, Lambda(x, And(a <= x, x <= b, x != c))),
        Exists(I, has_darboux_integral(f, a, b, I)),
    )
)
def exists_darboux_integral_of_cont_on_except_point(l):
    """A bounded function continuous away from one point is integrable."""
    f, a, b, missing, B = l.fixes()
    l.intros()
    domain = Lambda(x, And(a <= x, x <= b, x != missing))
    # Apply the right-endpoint and left-endpoint results on the two sides.
    l.have(Exists(I, has_darboux_integral(f, a, missing, I)))
    with l:
        l.have(_bounded_on(f, a, missing, B), by=[])
        l.have(
            ForAll(c, a < c, c < missing, Exists(I, has_darboux_integral(f, a, c, I)))
        )
        with l:
            cut = l.fix()
            l.intros()
            interval = real.icc(a, cut)
            l.have(interval <= domain, by=[real.icc.defn(a, cut)])
            l.have(cont_on(f, interval), by=[cont_on_mono(f, domain, interval)])
            l.auto(by=[exists_darboux_integral_of_cont_on(f, a, cut)])
        l.auto(
            by=[
                exists_darboux_integral_of_integrable_left_subintervals(
                    f, a, missing, B
                )
            ]
        )
    l.have(Exists(I, has_darboux_integral(f, missing, b, I)))
    with l:
        l.have(_bounded_on(f, missing, b, B), by=[])
        l.have(
            ForAll(c, missing < c, c < b, Exists(I, has_darboux_integral(f, c, b, I)))
        )
        with l:
            cut = l.fix()
            l.intros()
            interval = real.icc(cut, b)
            l.have(interval <= domain, by=[real.icc.defn(cut, b)])
            l.have(cont_on(f, interval), by=[cont_on_mono(f, domain, interval)])
            l.auto(by=[exists_darboux_integral_of_cont_on(f, cut, b)])
        l.auto(
            by=[
                exists_darboux_integral_of_integrable_right_subintervals(
                    f, missing, b, B
                )
            ]
        )
    l.auto(by=[exists_darboux_integral_join(f, a, missing, b)])
