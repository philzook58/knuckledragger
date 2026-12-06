"""Countable unions of real sets of measure zero."""

from kdrag import FreshVar, Theorem, kernel
from kdrag.smt import (
    And,
    ArrayRef,
    Consts,
    Exists,
    ForAll,
    IntSort,
    Ints,
    Lambda,
    RealVal,
    Reals,
    substitute,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .double_sum import (
    Matrix,
    _unpair_nonneg,
    diagonal_enum,
    diagonal_enum_nonneg,
    finsum_diagonal_le_row_bounds,
    unpair_pair,
)
from .finsum import finsum_geom
from .null_cover import (
    _cover_prefix_length_le,
    _nonnegative_lengths,
    _short_cover,
    countable_interval_cover,
    interval_lengths,
    is_measure_zero,
)
from .series import exists_has_sum_of_nonneg_of_bounded

F = real.F
L, U = Consts("L U", Matrix)
B, S = Consts("B S", real.RSeq)
i, j, n, r = Ints("i j n row")
p, eps = Reals("p eps")
half = RealVal("1/2")


def _budget(eps):
    return rseq.smul(eps / 4, rseq.geom(half))


@Theorem(ForAll(n, n >= 0, rseq.geom(half)[n] > 0))
def _half_power_pos(l):
    n = l.fix()
    l.intro()  # n >= 0, so induct's side condition is a hypothesis
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[rseq.geom.defn(half), real.pownat_zero(half)])
    k = l.fix()
    l.intros()
    l.auto(by=[rseq.geom.defn(half), real.pownat_succ(half, k)])
    l.auto()


@Theorem(ForAll([eps, n], eps > 0, n >= 0, _budget(eps)[n] > 0))
def _budget_pos(l):
    eps, n = l.fixes()
    l.intros()
    l.auto(by=[rseq.smul.defn(eps / 4, rseq.geom(half)), _half_power_pos(n)])


@Theorem(ForAll([eps, n], eps > 0, n >= 0, rseq.finsum(_budget(eps), n) <= eps / 2))
def _budget_prefix_le(l):
    eps, n = l.fixes()
    l.intros()
    terms = rseq.geom(half)
    l.have(real.pownat(half, n) > 0, by=[rseq.geom.defn(half), _half_power_pos(n)])
    l.auto(by=[finsum_geom(half, n), rseq.finsum_smul(terms, eps / 4, n)])


def _chosen_rows(F, B, L, U, S):
    return ForAll(
        r,
        r >= 0,
        And(
            countable_interval_cover(F[r], L[r], U[r]),
            _nonnegative_lengths(L[r], U[r]),
            rseq.has_sum(interval_lengths(L[r], U[r]), S[r]),
            S[r] < B[r],
        ),
    )


# Use the same kernel Skolem rule as integer-indexed pointwise choice.
_F, _B, _i = FreshVar("F", F.sort()), FreshVar("B", B.sort()), FreshVar("i", IntSort())
assert isinstance(_F, ArrayRef) and isinstance(_B, ArrayRef)
(_left, _right, _total), _select = kernel.obtain(_short_cover(_F[_i], _B[_i]))


@Theorem(
    ForAll(
        [F, B],
        ForAll(i, i >= 0, is_measure_zero(F[i])),
        ForAll(i, i >= 0, B[i] > 0),
        Exists([L, U, S], _chosen_rows(F, B, L, U, S)),
    )
)
def _choose_short_covers(l):
    F, B = l.fixes()
    null, positive = l.intros()
    l.exists(
        *(
            Lambda(_i, substitute(term, (_F, F), (_B, B)))
            for term in (_left, _right, _total)
        )
    )
    index = l.fix()
    nonneg = l.intro()
    null_row = l.specialize(null, index, nonneg)
    budget_pos = l.specialize(positive, index, nonneg)
    l.unfold(is_measure_zero, at=null_row)
    l.specialize(is_measure_zero.defn(F[index]).thm.arg(1), B[index], budget_pos)
    l.auto(by=[_select.forall([_F, _B, _i])(F, B, index)])


def _length_rows(L, U):
    return Lambda(r, interval_lengths(L[r], U[r]))


@Theorem(
    ForAll(
        [L, U],
        interval_lengths(diagonal_enum(L), diagonal_enum(U))
        == diagonal_enum(_length_rows(L, U)),
    )
)
def _flattened_lengths(l):
    L, U = l.fixes()
    l.ext()
    index = l.fix()
    l.cases(index >= 0, index < 0)
    with l.case(index >= 0):
        l.auto(by=[_unpair_nonneg(index)])
    with l.case(index < 0):
        l.auto(by=[int_.natpair_to_tuple.defn(index)])


@Theorem(
    ForAll(
        [F, L, U],
        ForAll(i, i >= 0, countable_interval_cover(F[i], L[i], U[i])),
        countable_interval_cover(real.iunion(F), diagonal_enum(L), diagonal_enum(U)),
    )
)
def _diagonal_cover(l):
    F, L, U = l.fixes()
    covers = l.intro()
    l.unfold(countable_interval_cover)
    point = l.fix()
    l.unfold(real.iunion)
    member = l.intro()
    row, fact = l.obtain(member)
    nonneg, _ = l.andE(fact)
    cover = l.specialize(covers, row, nonneg)
    l.unfold(countable_interval_cover, at=cover)
    member_of_row = l.have(F[row][point], by=[])
    column, _ = l.obtain(
        l.specialize(
            countable_interval_cover.defn(F[row], L[row], U[row]).thm.arg(1),
            point,
            member_of_row,
        )
    )
    index = int_.natpair(row, column)
    l.exists(index)
    l.auto(by=[int_.natpair_pos(row, column), unpair_pair(row, column)])


@Theorem(
    ForAll(
        F,
        ForAll(i, i >= 0, is_measure_zero(F[i])),
        is_measure_zero(real.iunion(F)),
    )
)
def is_measure_zero_iunion(l):
    """Allocate a geometric length budget to each cover, then enumerate them."""
    F = l.fix()
    l.intro()
    l.unfold(is_measure_zero)
    epsilon = l.fix()
    l.intro()
    budget = _budget(epsilon)
    l.have(ForAll(i, i >= 0, budget[i] > 0))
    with l:
        row = l.fix()
        l.intro()
        l.auto(by=[_budget_pos(epsilon, row)])
    witnesses = l.have(
        Exists([L, U, S], _chosen_rows(F, budget, L, U, S)),
        by=[_choose_short_covers(F, budget)],
    )
    (left, right, totals), rows = l.obtain(witnesses)

    # Each row has nonnegative lengths and every prefix fits its budget.
    matrix = _length_rows(left, right)
    matrix_nonneg = l.have(ForAll([i, j], i >= 0, j >= 0, matrix[i][j] >= 0))
    with l:
        row, column = l.fixes()
        nonneg, _ = l.intros()
        l.specialize(rows, row, nonneg)
        l.auto()
    row_bounds = l.have(
        ForAll([i, j], i >= 0, j >= 0, rseq.finsum(matrix[i], j) <= budget[i])
    )
    with l:
        row, count = l.fixes()
        nonneg, _ = l.intros()
        l.specialize(rows, row, nonneg)
        l.auto(by=[_cover_prefix_length_le(left[row], right[row], count, totals[row])])

    lower, upper = diagonal_enum(left), diagonal_enum(right)
    lengths = interval_lengths(lower, upper)
    l.have(lengths == diagonal_enum(matrix), by=[_flattened_lengths(left, right)])
    nonnegative_lengths = l.have(ForAll(n, lengths[n] >= 0))
    with l:
        count = l.fix()
        l.auto(by=[diagonal_enum_nonneg(matrix, count)])
    partial = rseq.cumsum(lengths)
    prefix_bound = l.have(ForAll(n, n >= 0, partial[n] <= epsilon / 2))
    with l:
        count = l.fix()
        nonneg = l.intro()
        l.specialize(
            finsum_diagonal_le_row_bounds,
            matrix,
            budget,
            count,
            nonneg,
            matrix_nonneg,
            row_bounds,
        )
        l.auto(by=[_budget_prefix_le(epsilon, count), rseq.finsum.defn(lengths, count)])
    summable = l.specialize(
        exists_has_sum_of_nonneg_of_bounded,
        lengths,
        epsilon / 2,
        nonnegative_lengths,
        prefix_bound,
    )
    value, _ = l.obtain(summable)

    l.exists(lower, upper, value)
    l.split()
    with l:
        l.have(ForAll(i, i >= 0, countable_interval_cover(F[i], left[i], right[i])))
        with l:
            row = l.fix()
            nonneg = l.intro()
            l.specialize(rows, row, nonneg)
            l.auto()
        l.auto(by=[_diagonal_cover(F, left, right)])
    with l:
        l.fix()
        l.intro()
        l.auto()
    l.assumption()
    limit = l.have(rseq.has_lim(partial, value), by=[rseq.has_sum.defn(lengths, value)])
    l.specialize(rseq.le_of_has_lim, partial, value, epsilon / 2, limit, prefix_bound)
    l.auto()
