"""Countable open interval covers of arbitrarily small total length."""

from kdrag import Theorem, define
from kdrag.smt import And, Consts, Exists, ForAll, If, Ints, BoolVal, Lambda, Reals
import kdrag.contrib.junk_drawer.real as real
from kdrag.contrib.junk_drawer.real import rseq

from ._choice import exists_seq_of_forall_exists
from .compact import exists_subseq_of_is_compact, is_compact
from .rseq import has_lim_shift
from .series import cumsum_monotone_of_nonneg
from .subsequence import is_subseq_index, le_subseq_index

indices = rseq.F
A, B = Consts("A B", real.RSet)
lo, hi, seq = Consts("lo hi seq", real.RSeq)
i, n, N = Ints("i n N")
x, y, eps, total = Reals("x y eps total")


def interval_lengths(lo, hi):
    return Lambda(i, If(i < 0, 0, hi[i] - lo[i]))


def _inside(lo, hi, i, x):
    return And(lo[i] < x, x < hi[i])


countable_interval_cover = define(
    "analysis.countable_interval_cover",
    [A, lo, hi],
    ForAll(x, A[x], Exists(i, i >= 0, _inside(lo, hi, i, x))),
)

finite_interval_cover = define(
    "analysis.finite_interval_cover",
    [A, lo, hi, n],
    ForAll(x, A[x], Exists(i, i >= 0, i < n, _inside(lo, hi, i, x))),
)


def _nonnegative_lengths(lo, hi):
    return ForAll(i, i >= 0, lo[i] <= hi[i])


def _short_cover(A, eps):
    return Exists(
        [lo, hi, total],
        countable_interval_cover(A, lo, hi),
        _nonnegative_lengths(lo, hi),
        rseq.has_sum(interval_lengths(lo, hi), total),
        total < eps,
    )


is_measure_zero = define(
    "analysis.is_measure_zero",
    [A],
    ForAll(eps, eps > 0, _short_cover(A, eps)),
)


@Theorem(ForAll([A, B], B <= A, is_measure_zero(A), is_measure_zero(B)))
def is_measure_zero_mono(l):
    """A subset inherits the same covers and length bounds."""
    A, B = l.fixes()
    l.unfold(is_measure_zero)
    _, null = l.intros()
    epsilon = l.fix()
    positive = l.intro()
    (lo, hi, total), facts = l.obtain(l.specialize(null, epsilon, positive))
    covers, _, _, _ = l.andE(facts)
    l.exists(lo, hi, total)
    l.split()
    with l:
        l.unfold(countable_interval_cover, at=covers)
        l.unfold(countable_interval_cover)
        point = l.fix()
        l.intro()
        l.have(A[point], by=[])
        l.auto()
    l.assumption()
    l.assumption()
    l.assumption()


def _misses_prefix(A, lo, hi, n, x):
    return And(A[x], ForAll(i, i >= 0, i < n, ~_inside(lo, hi, i, x)))


@Theorem(
    ForAll(
        [A, lo, hi, n],
        ~finite_interval_cover(A, lo, hi, n),
        Exists(y, _misses_prefix(A, lo, hi, n, y)),
    )
)
def _exists_point_missing_prefix(l):
    A, lo, hi, n = l.fixes()
    l.unfold(finite_interval_cover)
    l.auto()


@Theorem(
    ForAll(
        [A, lo, hi],
        ~Exists(n, n >= 0, finite_interval_cover(A, lo, hi, n)),
        Exists(seq, ForAll(n, n >= 0, _misses_prefix(A, lo, hi, n, seq[n]))),
    )
)
def _exists_sequence_missing_prefixes(l):
    A, lo, hi = l.fixes()
    l.intro()
    missed = Lambda([n, y], _misses_prefix(A, lo, hi, n, y))
    available = l.have(ForAll(n, n >= 0, Exists(y, missed[n, y])))
    with l:
        index = l.fix()
        l.intro()
        l.beta()
        l.auto(by=[_exists_point_missing_prefix(A, lo, hi, index)])
    sequence, misses = l.obtain(
        l.specialize(exists_seq_of_forall_exists, missed, available)
    )
    l.exists(sequence)
    l.auto()


@Theorem(
    ForAll(
        [A, lo, hi, seq, indices, x],
        countable_interval_cover(A, lo, hi),
        A[x],
        is_subseq_index(indices),
        rseq.has_lim(rseq.dommap(indices, seq), x),
        Exists(
            [n, i], n >= 0, i >= 0, i < indices[n], _inside(lo, hi, i, seq[indices[n]])
        ),
    )
)
def _exists_covered_subseq_term(l):
    A, lo, hi, sequence, indices, point = l.fixes()
    _, in_set, _, limit = l.intros()
    covers = l.have(
        countable_interval_cover.defn(A, lo, hi).thm.arg(1),
        by=[countable_interval_cover.defn(A, lo, hi)],
    )
    cell, _ = l.obtain(l.specialize(covers, point, in_set))
    radius = real.min(point - lo[cell], hi[cell] - point)
    positive = l.have(
        radius > 0, by=[real.min.defn(point - lo[cell], hi[cell] - point)]
    )
    subseq = rseq.dommap(indices, sequence)
    l.specialize(rseq.eventually_near, subseq, point, radius, limit, positive)
    cutoff_fact = l.have(
        Exists(N, ForAll(n, n > N, real.abs(subseq[n] - point) < radius)),
        by=[rseq.eventually.defn(rseq.near(subseq, point, radius))],
    )
    cutoff, close = l.obtain(cutoff_fact)
    j = If(cutoff >= cell, cutoff + 1, cell + 1)
    beyond = l.have(j > cutoff, by=[])
    l.have(indices[j] >= j, by=[le_subseq_index(indices, j)])
    l.specialize(close, j, beyond)
    l.exists(j, cell)
    l.auto(
        by=[
            rseq.dommap.defn(indices, sequence),
            real.min.defn(point - lo[cell], hi[cell] - point),
            real.abs.defn(sequence[indices[j]] - point),
        ]
    )


@Theorem(
    ForAll(
        [A, lo, hi, seq],
        is_compact(A),
        countable_interval_cover(A, lo, hi),
        ForAll(n, n >= 0, _misses_prefix(A, lo, hi, n, seq[n])),
        BoolVal(False),
    )
)
def _false_of_sequence_missing_prefixes(l):
    A, lo, hi, sequence = l.fixes()
    compact, _, misses = l.intros()
    members = l.have(ForAll(n, n >= 0, A[sequence[n]]))
    with l:
        index = l.fix()
        positive = l.intro()
        l.specialize(misses, index, positive, keep=True)
        l.auto()
    (indices, point), facts = l.obtain(
        l.specialize(exists_subseq_of_is_compact, A, sequence, compact, members)
    )
    l.andE(facts)
    covered = l.have(
        Exists(
            [n, i],
            n >= 0,
            i >= 0,
            i < indices[n],
            _inside(lo, hi, i, sequence[indices[n]]),
        ),
        by=[_exists_covered_subseq_term(A, lo, hi, sequence, indices, point)],
    )
    (j, cell), _ = l.obtain(covered)
    nonnegative = l.have(indices[j] >= 0, by=[])
    _, avoids = l.andE(l.specialize(misses, indices[j], nonnegative))
    l.specialize(avoids, cell)
    l.auto()


@Theorem(
    ForAll(
        [A, lo, hi],
        is_compact(A),
        countable_interval_cover(A, lo, hi),
        Exists(n, n >= 0, finite_interval_cover(A, lo, hi, n)),
    )
)
def exists_finite_prefix_of_compact_interval_cover(l):
    """A countable open interval cover of a compact set has a finite prefix cover."""
    A, lo, hi = l.fixes()
    l.intros()
    l.contra()
    chosen = l.have(
        Exists(seq, ForAll(n, n >= 0, _misses_prefix(A, lo, hi, n, seq[n]))),
        by=[_exists_sequence_missing_prefixes(A, lo, hi)],
    )
    sequence, _ = l.obtain(chosen)
    l.auto(by=[_false_of_sequence_missing_prefixes(A, lo, hi, sequence)])


@Theorem(
    ForAll(
        [lo, hi, n, total],
        _nonnegative_lengths(lo, hi),
        n >= 0,
        rseq.has_sum(interval_lengths(lo, hi), total),
        rseq.finsum(interval_lengths(lo, hi), n) <= total,
    )
)
def _cover_prefix_length_le(l):
    lo, hi, count, total = l.fixes()
    l.intros()
    lengths = interval_lengths(lo, hi)
    partial = rseq.cumsum(lengths)
    tail = rseq.shift(partial, -count)
    l.have(ForAll(i, lengths[i] >= 0), by=[])
    bound_limit = rseq.ge_of_has_lim(tail, total, partial[count])
    tail_bound = l.have(bound_limit.thm.arg(1).arg(0))
    with l:
        index = l.fix()
        l.intro()
        l.auto(
            by=[
                rseq.shift.defn(partial, -count),
                cumsum_monotone_of_nonneg(lengths, count, index + count),
            ]
        )
    limit = l.have(
        rseq.has_lim(tail, total),
        by=[rseq.has_sum.defn(lengths, total), has_lim_shift(partial, total, -count)],
    )
    l.specialize(bound_limit, limit, tail_bound)
    l.auto(by=[rseq.finsum.defn(lengths, count)])


@Theorem(
    ForAll(
        [A, eps],
        is_compact(A),
        is_measure_zero(A),
        eps > 0,
        Exists(
            [lo, hi, n],
            n >= 0,
            finite_interval_cover(A, lo, hi, n),
            _nonnegative_lengths(lo, hi),
            rseq.finsum(interval_lengths(lo, hi), n) <= eps,
        ),
    )
)
def exists_small_finite_cover_of_is_compact_of_is_measure_zero(l):
    """Compact null sets have finite covers with the same length budget."""
    A, epsilon = l.fixes()
    compact, _, positive = l.intros()
    null = l.have(is_measure_zero.defn(A).thm.arg(1), by=[is_measure_zero.defn(A)])
    (lo, hi, total), facts = l.obtain(l.specialize(null, epsilon, positive))
    covers, _, _, _ = l.andE(facts)
    n, facts = l.obtain(
        l.specialize(
            exists_finite_prefix_of_compact_interval_cover, A, lo, hi, compact, covers
        )
    )
    l.andE(facts)
    l.exists(lo, hi, n)
    l.auto(by=[_cover_prefix_length_le(lo, hi, n, total)])
