"""Enumerating a nonnegative real array by its diagonals."""

from kdrag import Theorem
from kdrag.smt import (
    And,
    ArrayRef,
    ArraySort,
    Const,
    ForAll,
    If,
    IntSort,
    Ints,
    Lambda,
    RealVal,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq
from kdrag.theories.real.rseq import finsum
from .finsum import finsum_add_at, finsum_le_finsum

Matrix = ArraySort(IntSort(), real.RSeq)
A = Const("A", Matrix)
b = rseq.b
i, j, u, v, k, n = Ints("i j u v k n")
pair = int_.natpair


@Theorem(ForAll([i, j], i >= 0, j >= 0, pair(i, j) >= i + j))
def _pair_ge_diagonal(l):
    i, j = l.fixes()
    l.intros()
    s = i + j
    l.have(s * (s + 1) >= 2 * s, by=[])
    l.auto(by=[pair.defn(i, j)])


@Theorem(
    ForAll(
        [i, j, u, v],
        i >= 0,
        j >= 0,
        u >= 0,
        v >= 0,
        i + j < u + v,
        pair(i, j) < pair(u, v),
    )
)
def _pair_lt_of_diagonal_lt(l):
    i, j, u, v = l.fixes()
    l.intros()
    s, t = i + j, u + v
    l.have((s + 1) * (s + 2) <= t * (t + 1), by=[])
    l.have(pair(i, j) < (s + 1) * (s + 2) / 2, by=[pair.defn(i, j)])
    l.auto(by=[pair.defn(u, v)])


@Theorem(
    ForAll(
        [i, j, u, v],
        i >= 0,
        j >= 0,
        u >= 0,
        v >= 0,
        pair(i, j) == pair(u, v),
        And(i == u, j == v),
    )
)
def _pair_injective(l):
    i, j, u, v = l.fixes()
    l.intros()
    l.have(
        i + j == u + v,
        by=[_pair_lt_of_diagonal_lt(i, j, u, v), _pair_lt_of_diagonal_lt(u, v, i, j)],
    )
    l.auto(by=[pair.defn(i, j), pair.defn(u, v)])


def _row(k):
    return int_.natpair_to_tuple(k)[0]


def _column(k):
    return int_.natpair_to_tuple(k)[1]


@Theorem(ForAll(k, k >= 0, And(_row(k) >= 0, _column(k) >= 0)))
def _unpair_nonneg(l):
    k = l.fix()
    l.intro()  # n >= 0, so induct's side condition is a hypothesis
    l.induct(k, using=int_.induct_nat)
    l.auto(by=[int_.natpair_to_tuple.defn(0)])
    j = l.fix()
    l.intros()
    l.auto(by=[int_.natpair_to_tuple.defn(j + 1)])
    l.auto()


@Theorem(
    ForAll([i, j], i >= 0, j >= 0, And(_row(pair(i, j)) == i, _column(pair(i, j)) == j))
)
def unpair_pair(l):
    i, j = l.fixes()
    l.intros()
    k = pair(i, j)
    l.have(k >= 0, by=[_pair_ge_diagonal(i, j)])
    l.have(And(_row(k) >= 0, _column(k) >= 0), by=[_unpair_nonneg(k)])
    l.have(pair(_row(k), _column(k)) == k, by=[int_.natpair_unpair(k)])
    l.auto(by=[_pair_injective(_row(k), _column(k), i, j)])


def diagonal_enum(A):
    return Lambda(k, A[_row(k)][_column(k)])


def _masked_row(A, i, k):
    return Lambda(j, If(And(i >= 0, j >= 0, pair(i, j) < k), A[i][j], RealVal(0)))


def _masked_sums(A, n, k):
    return Lambda(i, finsum(_masked_row(A, i, k), n))


def _row_sums(A, n):
    return Lambda(i, finsum(A[i], n))


@Theorem(
    ForAll(
        [A, i, k, n],
        i >= 0,
        k >= 0,
        k < n,
        finsum(_masked_row(A, i, k + 1), n)
        == finsum(_masked_row(A, i, k), n)
        + If(i == _row(k), A[_row(k)][_column(k)], RealVal(0)),
    )
)
def _masked_row_step(l):
    A, i, k, n = l.fixes()
    l.intros()
    row, column = _row(k), _column(k)
    l.have(And(row >= 0, column >= 0), by=[_unpair_nonneg(k)])
    l.have(pair(row, column) == k, by=[int_.natpair_unpair(k)])
    l.have(column < n, by=[_pair_ge_diagonal(row, column)])
    before, after = _masked_row(A, i, k), _masked_row(A, i, k + 1)
    added = If(i == row, A[row][column], RealVal(0))
    l.have(
        ForAll(
            j, j >= 0, j < n, after[j] == before[j] + If(j == column, added, RealVal(0))
        )
    )
    with l:
        index = l.fix()
        l.intros()
        l.have(
            (pair(i, index) == k) == And(i == row, index == column),
            by=[_pair_injective(i, index, row, column)],
        )
        l.auto()
    l.auto(by=[finsum_add_at(before, after, n, column, added)])


@Theorem(
    ForAll(
        [A, k, n],
        k >= 0,
        k < n,
        finsum(_masked_sums(A, n, k + 1), n)
        == finsum(_masked_sums(A, n, k), n) + diagonal_enum(A)[k],
    )
)
def _masked_sums_step(l):
    A, k, n = l.fixes()
    l.intros()
    row, column = _row(k), _column(k)
    l.have(And(row >= 0, column >= 0), by=[_unpair_nonneg(k)])
    l.have(pair(row, column) == k, by=[int_.natpair_unpair(k)])
    l.have(row < n, by=[_pair_ge_diagonal(row, column)])
    before, after = _masked_sums(A, n, k), _masked_sums(A, n, k + 1)
    added = diagonal_enum(A)[k]
    l.have(
        ForAll(
            i, i >= 0, i < n, after[i] == before[i] + If(i == row, added, RealVal(0))
        )
    )
    with l:
        index = l.fix()
        l.intros()
        l.auto(by=[_masked_row_step(A, index, k, n)])
    l.auto(by=[finsum_add_at(before, after, n, row, added)])


@Theorem(
    ForAll(
        [A, n, k],
        n >= 0,
        k >= 0,
        k <= n,
        finsum(diagonal_enum(A), k) <= finsum(_masked_sums(A, n, k), n),
    )
)
def _flat_prefix_le_masked_rectangle(l):
    A, n, k = l.fixes()
    l.intro()
    terms = diagonal_enum(A)
    l.intro()  # n >= 0, so induct's side condition is a hypothesis
    l.induct(k, using=int_.induct_nat)
    l.intro()
    empty = _masked_sums(A, n, 0)
    zero = rseq.zero
    assert isinstance(zero, ArrayRef)
    l.have(ForAll(i, i >= 0, i < n, zero[i] <= empty[i]))
    with l:
        index = l.fix()
        l.intros()
        row = _masked_row(A, index, 0)
        l.have(row == rseq.zero)
        with l:
            l.ext()
            column = l.fix()
            l.auto(by=[_pair_ge_diagonal(index, column), rseq.zero.defn])
        l.auto(by=[rseq.zero.defn, rseq.finsum_zero(n)])
    l.auto(
        by=[
            finsum_le_finsum(rseq.zero, empty, n),
            rseq.finsum_zero(n),
            finsum.defn(terms, 0),
            rseq.cumsum.defn(terms),
        ]
    )
    k = l.fix()
    l.intros()
    l.have(finsum(terms, k) <= finsum(_masked_sums(A, n, k), n), by=[])
    l.auto(by=[_masked_sums_step(A, k, n), rseq.finsum_succ(terms, k)])
    l.auto()


@Theorem(
    ForAll(
        [A, n],
        n >= 0,
        ForAll([i, j], i >= 0, j >= 0, A[i][j] >= 0),
        finsum(diagonal_enum(A), n) <= finsum(_row_sums(A, n), n),
    )
)
def finsum_diagonal_le_rectangle(l):
    """The first n terms fit inside the n by n square."""
    A, n = l.fixes()
    l.intros()
    mask, rows = _masked_sums(A, n, n), _row_sums(A, n)
    l.have(ForAll(i, i >= 0, i < n, mask[i] <= rows[i]))
    with l:
        index = l.fix()
        l.intros()
        row = _masked_row(A, index, n)
        l.have(ForAll(j, j >= 0, j < n, row[j] <= A[index][j]))
        with l:
            l.fix()
            l.intros()
            l.auto()
        l.auto(by=[finsum_le_finsum(row, A[index], n)])
    l.auto(
        by=[
            _flat_prefix_le_masked_rectangle(A, n, n),
            finsum_le_finsum(mask, rows, n),
        ]
    )


@Theorem(
    ForAll(
        [A, b, n],
        n >= 0,
        ForAll([i, j], i >= 0, j >= 0, A[i][j] >= 0),
        ForAll([i, j], i >= 0, j >= 0, finsum(A[i], j) <= b[i]),
        finsum(diagonal_enum(A), n) <= finsum(b, n),
    )
)
def finsum_diagonal_le_row_bounds(l):
    """A prefix of the enumeration fits within the sum of the row budgets."""
    A, b, n = l.fixes()
    l.intros()
    rows = _row_sums(A, n)
    l.have(ForAll(i, i >= 0, i < n, rows[i] <= b[i]))
    with l:
        l.fix()
        l.intros()
        l.auto()
    l.auto(by=[finsum_diagonal_le_rectangle(A, n), finsum_le_finsum(rows, b, n)])


@Theorem(
    ForAll(
        [A, k],
        k >= 0,
        ForAll([i, j], i >= 0, j >= 0, A[i][j] >= 0),
        diagonal_enum(A)[k] >= 0,
    )
)
def diagonal_enum_nonneg(l):
    A, k = l.fixes()
    l.intros()
    l.auto(by=[_unpair_nonneg(k)])
