"""Length budgets for cells contained in a finite family of intervals."""

from kdrag import Theorem, define
from kdrag.smt import And, Consts, ForAll, Ints, Lambda, Reals
import kdrag.theories.int as int_
import kdrag.contrib.junk_drawer.real as real
from kdrag.contrib.junk_drawer.real import rseq

from .finsum import finsum_sub
from .null_cover import _nonnegative_lengths, interval_lengths

lo, hi, h = Consts("lo hi h", real.RSeq)
i, j, n = Ints("i j n")
u, v = Reals("u v")


def _clipped_points(lo, hi, x):
    return Lambda(i, real.min(real.max(x, lo[i]), hi[i]))


cover_progress = define(
    "analysis.cover_progress",
    [lo, hi, n, u],
    rseq.finsum(_clipped_points(lo, hi, u), n),
)


def _increments(lo, hi, u, v):
    return rseq.sub(_clipped_points(lo, hi, v), _clipped_points(lo, hi, u))


@Theorem(
    ForAll(
        [lo, hi, u, v, i],
        lo[i] <= hi[i],
        u <= v,
        And(
            0 <= _increments(lo, hi, u, v)[i],
            _increments(lo, hi, u, v)[i] <= hi[i] - lo[i],
        ),
    )
)
def _increment_bounds(l):
    lo, hi, u, v, i = l.fixes()
    l.intros()
    l.auto(
        by=[
            rseq.sub.defn(_clipped_points(lo, hi, v), _clipped_points(lo, hi, u)),
            real.max.defn(u, lo[i]),
            real.max.defn(v, lo[i]),
            real.min.defn(real.max(u, lo[i]), hi[i]),
            real.min.defn(real.max(v, lo[i]), hi[i]),
        ]
    )


@Theorem(
    ForAll(
        [h, n],
        n >= 0,
        ForAll(i, i >= 0, h[i] >= 0),
        ForAll(j, j >= 0, j < n, h[j] <= rseq.finsum(h, n)),
    )
)
def _le_finsum_of_nonnegative(l):
    h, n = l.fixes()
    l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto()
    k = l.fix()
    _, earlier = l.intros()
    index = l.fix()
    l.intros()
    l.specialize(earlier, index)
    l.auto(by=[rseq.finsum_nonneg(h, k), rseq.finsum_succ(h, k)])


@Theorem(
    ForAll(
        [lo, hi, n, u, v],
        cover_progress(lo, hi, n, v) - cover_progress(lo, hi, n, u)
        == rseq.finsum(_increments(lo, hi, u, v), n),
    )
)
def _cover_progress_sub(l):
    lo, hi, n, u, v = l.fixes()
    l.unfold(cover_progress)
    l.auto(by=[finsum_sub(_clipped_points(lo, hi, v), _clipped_points(lo, hi, u), n)])


@Theorem(
    ForAll(
        [lo, hi, n, u, v],
        n >= 0,
        _nonnegative_lengths(lo, hi),
        u <= v,
        And(
            0 <= cover_progress(lo, hi, n, v) - cover_progress(lo, hi, n, u),
            cover_progress(lo, hi, n, v) - cover_progress(lo, hi, n, u)
            <= rseq.finsum(interval_lengths(lo, hi), n),
        ),
    )
)
def cover_progress_bounds(l):
    """The total increase across a segment is at most the cover budget."""
    lo, hi, n, u, v = l.fixes()
    count, _, _ = l.intros()
    increments, lengths = _increments(lo, hi, u, v), interval_lengths(lo, hi)
    nonnegative = l.have(ForAll(i, i >= 0, increments[i] >= 0))
    with l:
        index = l.fix()
        l.intro()
        l.auto(by=[_increment_bounds(lo, hi, u, v, index)])
    monotone = rseq.cumsum_mono(increments, lengths, n)
    comparison = l.have(monotone.thm.arg(0))
    with l:
        index = l.fix()
        l.intro()
        l.auto(by=[_increment_bounds(lo, hi, u, v, index)])
    l.specialize(rseq.finsum_nonneg(increments, n), nonnegative, count)
    l.specialize(monotone, comparison, count)
    l.have(
        rseq.finsum(increments, n) <= rseq.finsum(lengths, n),
        by=[rseq.finsum.defn(increments, n), rseq.finsum.defn(lengths, n)],
    )
    l.auto(by=[_cover_progress_sub(lo, hi, n, u, v)])


@Theorem(
    ForAll(
        [lo, hi, n, u, v, j],
        n >= 0,
        _nonnegative_lengths(lo, hi),
        j >= 0,
        j < n,
        lo[j] <= u,
        u <= v,
        v <= hi[j],
        v - u <= cover_progress(lo, hi, n, v) - cover_progress(lo, hi, n, u),
    )
)
def le_cover_progress_of_contained(l):
    """A cell in a cover interval uses at most the progress across the cell."""
    lo, hi, n, u, v, j = l.fixes()
    l.intros()
    increments = _increments(lo, hi, u, v)
    l.have(ForAll(i, i >= 0, increments[i] >= 0))
    with l:
        index = l.fix()
        l.intro()
        l.auto(by=[_increment_bounds(lo, hi, u, v, index)])
    l.have(
        increments[j] == v - u,
        by=[
            rseq.sub.defn(_clipped_points(lo, hi, v), _clipped_points(lo, hi, u)),
            real.max.defn(u, lo[j]),
            real.max.defn(v, lo[j]),
            real.min.defn(real.max(u, lo[j]), hi[j]),
            real.min.defn(real.max(v, lo[j]), hi[j]),
        ],
    )
    positive = l.have(n >= 0, by=[])
    nonnegative = l.have(ForAll(i, i >= 0, increments[i] >= 0), by=[])
    terms = l.specialize(
        _le_finsum_of_nonnegative(increments, n), positive, nonnegative
    )
    l.specialize(terms, j)
    l.auto(by=[_cover_progress_sub(lo, hi, n, u, v)])
