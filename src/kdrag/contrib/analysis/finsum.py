"""Finite real sums: congruence, splitting, swapping, telescoping, and bounds."""

from kdrag import Theorem, prove
from kdrag.smt import Array, ForAll, IntSort, Ints, IntVal, Lambda, RealSort, Reals
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real.rseq import (
    a,
    b,
    n,
    i,
    add,
    cumsum,
    diff,
    finsum,
    finsum_add,
    finsum_succ,
    finsum_zero,
    geom,
    sub,
    zero,
)

j, k, m = Ints("j k m")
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
        [a, b, n],
        ForAll(i, 0 <= i, i < n, real.abs(a[i]) <= b[i]),
        n >= 0,
        real.abs(finsum(a, n)) <= finsum(b, n),
    )
)
def abs_finsum_le(l):
    a, b, n = l.fixes()
    # Keep the termwise bound in the induction motive.
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[finsum.defn, cumsum.defn, real.abs.defn])
    n = l.fix()
    l.intros()
    l.have(real.abs(a[n]) <= b[n], by=[])
    # Triangle inequality on the newest term.
    l.auto(by=[finsum_succ(a, n), finsum_succ(b, n), real.abs_add(finsum(a, n), a[n])])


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
