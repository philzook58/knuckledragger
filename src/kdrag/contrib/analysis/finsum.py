"""Finite real sums: congruence, splitting, swapping, telescoping, and bounds."""

from kdrag import Theorem, prove
from kdrag.smt import And, Array, ForAll, If, IntSort, IntVal, Lambda, RealSort, RealVal, Reals
import kdrag.int as int_
import kdrag.real as real
from kdrag.real.rseq import (
    a,
    b,
    n,
    i,
    j,
    k,
    m,
    add,
    cumsum,
    cumsum_succ,
    diff,
    finsum,
    finsum_add,
    finsum_succ,
    finsum_zero,
    geom,
    sub,
    zero,
)

F = Array("F", IntSort(), IntSort(), RealSort())


@Theorem(ForAll([a, b, n], finsum(a - b, n) == finsum(a, n) - finsum(b, n)))
def finsum_sub(l):
    a, b, n = l.fixes()
    l.unfold(finsum)
    l.induct(n)
    # Each step peels one term off both sides.
    l.fix()
    l.intros()
    l.unfold(cumsum)
    l.auto(by=[sub.defn(a, b)])
    l.unfold(cumsum)
    l.auto()
    l.fix()
    l.intros()
    l.unfold(cumsum)
    l.auto(by=[sub.defn(a, b)])


@Theorem(ForAll([a, n], finsum(diff(a), n) == a[n] - a[0]))
def finsum_diff(l):
    a, n = l.fixes()
    l.unfold(finsum)
    l.induct(n)
    # Telescoping in both directions from the origin.
    l.fix()
    l.intros()
    l.unfold(cumsum)
    l.auto(by=[diff.defn(a)])
    l.unfold(cumsum)
    l.auto()
    l.fix()
    l.intros()
    l.unfold(cumsum)
    l.auto(by=[diff.defn(a)])


finsum_range_zero = prove(ForAll([a], finsum(a, 0) == 0), by=[finsum.defn, cumsum.defn])


@Theorem(
    ForAll(
        [a, b, n],
        ForAll(i, 0 <= i, i < n, a[i] == b[i]),
        n >= 0,
        finsum(a, n) == finsum(b, n),
    )
)
def finsum_congr(l):
    a, b, n = l.fixes()
    # Keep the agreement hypothesis in the induction motive.
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[finsum_range_zero])
    n = l.fix()
    l.intros()
    l.have(a[n] == b[n], by=[])
    l.auto(by=[finsum_succ(a, n), finsum_succ(b, n)])


@Theorem(
    ForAll(
        [a, n, k],
        finsum(a, n + k) == finsum(a, n) + finsum(Lambda([i], a[n + i]), k),
    )
)
def finsum_range_add(l):
    a, n, k = l.fixes()
    tail = Lambda([i], a[n + i])
    l.induct(k)
    # Each step peels the same term a[n + k] off both sides.
    k = l.fix()
    l.intros()
    l.auto(by=[finsum_succ(a, n + k - 1), finsum_succ(tail, k - 1)])
    l.auto(by=[finsum_range_zero])
    k = l.fix()
    l.intros()
    l.auto(by=[finsum_succ(a, n + k), finsum_succ(tail, k)])


@Theorem(
    ForAll(
        [a, n, k],
        k >= 0,
        ForAll(i, n <= i, i < n + k, a[i] == 0),
        finsum(a, n + k) == finsum(a, n),
    )
)
def finsum_eq_of_vanish(l):
    a, n, k = l.fixes()
    l.intros()
    tail = Lambda([i], a[n + i])
    # Split off the tail, which is a sum of zeros.
    l.rw(finsum_range_add)
    l.have(
        finsum(tail, k) == finsum(zero, k),
        by=[finsum_congr(tail, zero, k), zero.defn],
    )
    l.auto(by=[finsum_zero])


@Theorem(
    ForAll(
        [F, n, m],
        finsum(Lambda([i], finsum(Lambda([j], F[i, j]), m)), n)
        == finsum(Lambda([j], finsum(Lambda([i], F[i, j]), n)), m),
    )
)
def finsum_comm(l):
    """Swap the order of a double sum. `F[i, j]` is a higher-order pattern for `rw`."""
    F, n, m = l.fixes()
    rows = Lambda([i], finsum(Lambda([j], F[i, j]), m))

    def cols(n):
        return Lambda([j], finsum(Lambda([i], F[i, j]), n))

    def step(n):
        # Adding row n to the outer sum adds F[n, j] to every column sum.
        row = Lambda([j], F[n, j])
        return [
            finsum_succ(rows, n),
            prove(
                cols(n + 1) == cols(n) + row,
                by=[add.defn(cols(n), row), finsum_succ],
            ),
            finsum_add(cols(n), row, m),
        ]

    l.induct(n)
    k = l.fix()
    l.intros()
    l.auto(by=step(k - 1))
    # Both sides are empty sums.
    l.auto(by=[finsum_range_zero, finsum_zero, zero.defn])
    k = l.fix()
    l.intros()
    l.auto(by=step(k))


@Theorem(
    ForAll(
        [a, b, m, n],
        n >= 0,
        ForAll(i, m <= i, i < m + n, real.abs(a[i]) <= b[i]),
        real.abs(cumsum(a)[m + n] - cumsum(a)[m]) <= cumsum(b)[m + n] - cumsum(b)[m],
    )
)
def abs_cumsum_sub_le(l):
    """Termwise absolute bounds control the sum over a finite interval."""
    a, b, m, n = l.fixes()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[real.abs.defn(0)])
    k = l.fix()
    l.intros()
    index = m + k
    l.have(real.abs(a[index]) <= b[index], by=[])
    tail = cumsum(a)[index] - cumsum(a)[m]
    l.auto(
        by=[cumsum_succ(a, index), cumsum_succ(b, index), real.abs_add(tail, a[index])]
    )


@Theorem(
    ForAll(
        [a, b, n],
        ForAll(i, 0 <= i, i < n, real.abs(a[i]) <= b[i]),
        n >= 0,
        real.abs(finsum(a, n)) <= finsum(b, n),
    )
)
def abs_finsum_le(l):
    a, b, n = l.fixes()
    compare, nonneg = l.intros()
    zero = IntVal(0)
    within = l.have(ForAll(i, zero <= i, i < zero + n, real.abs(a[i]) <= b[i]), by=[])
    l.clear(compare)
    l.specialize(abs_cumsum_sub_le, a, b, zero, n, nonneg, within)
    l.clear(within)
    l.have(cumsum(a)[0] == 0, by=[cumsum.defn(a)])
    l.have(cumsum(b)[0] == 0, by=[cumsum.defn(b)])
    l.auto(by=[finsum.defn(a, n), finsum.defn(b, n)])


(r,) = Reals("r")


@Theorem(
    ForAll(
        [r, n],
        n >= 0,
        (1 - r) * finsum(geom(r), n) == 1 - real.pownat(r, n),
    )
)
def finsum_geom(l):
    """The sum of the first n powers, with the denominator cleared."""
    r, n = l.fixes()
    terms = geom(r)
    l.induct(n, using=int_.induct_nat)
    zero = IntVal(0)
    l.auto(by=[finsum.defn(terms, zero), cumsum.defn(terms), real.pownat_zero(r)])

    n = l.fix()
    l.intros()
    l.have(terms[n] == real.pownat(r, n), by=[geom.defn(r)])
    l.auto(by=[finsum_succ(terms, n), real.pownat_succ(r, n)])


@Theorem(
    ForAll(
        [a, b, n],
        n >= 0,
        ForAll(i, i >= 0, i < n, a[i] <= b[i]),
        finsum(a, n) <= finsum(b, n),
    )
)
def finsum_le_finsum(l):
    """Finite prefix sums preserve termwise order."""
    a, b, n = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[finsum.defn(a, 0), finsum.defn(b, 0), cumsum.defn(a), cumsum.defn(b)])
    k = l.fix()
    l.intros()
    l.have(finsum(a, k) <= finsum(b, k), by=[])
    l.have(a[k] <= b[k], by=[])
    l.auto(by=[finsum_succ(a, k), finsum_succ(b, k)])


@Theorem(
    ForAll(
        [a, b, n, m, real.x],
        n >= 0,
        ForAll(i, i >= 0, i < n, b[i] == a[i] + If(i == m, real.x, RealVal(0))),
        finsum(b, n) == finsum(a, n) + If(And(m >= 0, m < n), real.x, RealVal(0)),
    )
)
def finsum_add_at(l):
    """Changing one term changes each prefix containing that term."""
    a, b, n, m, value = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[finsum.defn(a, 0), finsum.defn(b, 0), cumsum.defn(a), cumsum.defn(b)])
    k = l.fix()
    l.intros()
    l.have(
        finsum(b, k) == finsum(a, k) + If(And(m >= 0, m < k), value, RealVal(0)), by=[]
    )
    l.have(b[k] == a[k] + If(k == m, value, RealVal(0)), by=[])
    l.auto(by=[finsum_succ(a, k), finsum_succ(b, k)])
