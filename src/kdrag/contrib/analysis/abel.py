"""Abel's estimate for finite weighted sums."""

from kdrag import Theorem, prove
from kdrag.smt import ForAll, Ints, Real, Reals
import kdrag.int as int_
import kdrag.real as real
from kdrag.real import rseq

a, b = rseq.a, rseq.b
i, m, n = Ints("i m n")
B = Real("B")
x, y, z, p, q, r = Reals("x y z p q r")


def tail(a, m, n):
    return rseq.cumsum(a)[n] - rseq.cumsum(a)[m]


# Stated over plain reals, with the sum as a premise, so that using it takes no arithmetic
_abs_add_le_of_mul_sub = prove(
    ForAll(
        [x, y, z, B, p, q, r],
        z == x + y,
        real.abs(x) <= B * (p - q),
        real.abs(y) <= B * (q - r),
        real.abs(z) <= B * (p - r),
    ),
    by=[real.abs_add],
)


@Theorem(
    ForAll(
        [a, b, m, n, B],
        n >= 0,
        ForAll(i, m <= i, i < m + n, b[i + 1] <= b[i]),
        ForAll(i, m <= i, i <= m + n, real.abs(tail(a, m, i)) <= B),
        real.abs(tail(a * b, m, m + n) - tail(a, m, m + n) * b[m + n])
        <= B * (b[m] - b[m + n]),
    )
)
def _abs_weighted_tail_sub_le(l):
    a, b, m, n, B = l.fixes()
    l.intro()
    l.induct(n, using=int_.induct_nat)

    l.intros()
    l.auto(by=[real.abs.defn(0)])

    k = l.fix()
    _, previous, decreasing, bounded = l.intros()
    j = m + k
    l.have(ForAll(i, m <= i, i < j, b[i + 1] <= b[i]), by=[])
    l.have(ForAll(i, m <= i, i <= j, real.abs(tail(a, m, i)) <= B), by=[])
    # Subtract the final weight times the unweighted sum before updating the bound.
    old = tail(a * b, m, j) - tail(a, m, j) * b[j]
    l.have(real.abs(old) <= B * (b[m] - b[j]), by=[])
    l.specialize(decreasing, j)
    l.specialize(bounded, j + 1)
    change = tail(a, m, j + 1) * (b[j] - b[j + 1])
    new = tail(a * b, m, j + 1) - tail(a, m, j + 1) * b[j + 1]
    l.have(
        new == old + change,
        by=[rseq.cumsum_succ(a, j), rseq.cumsum_succ(a * b, j), rseq.mul.defn(a, b)],
    )
    l.have(
        real.abs(change) <= B * (b[j] - b[j + 1]),
        by=[
            real.abs_mul(tail(a, m, j + 1), b[j] - b[j + 1]),
            real.abs.defn(b[j] - b[j + 1]),
        ],
    )
    l.auto(by=[_abs_add_le_of_mul_sub(old, change, new, B, b[m], b[j], b[j + 1])])


@Theorem(
    ForAll(
        [a, b, m, n, B],
        m <= n,
        b[n] >= 0,
        ForAll(i, m <= i, i < n, b[i + 1] <= b[i]),
        ForAll(i, m <= i, i <= n, real.abs(tail(a, m, i)) <= B),
        real.abs(tail(a * b, m, n)) <= B * b[m],
    )
)
def abel_tail_bound(l):
    """Abbott 6.5.3. Decreasing nonnegative weights preserve a partial-sum bound."""
    a, b, m, n, B = l.fixes()
    l.intros()
    partial = tail(a, m, n)
    weighted = tail(a * b, m, n)
    l.have(real.abs(partial) <= B, by=[])
    l.have(
        real.abs(weighted - partial * b[n]) <= B * (b[m] - b[n]),
        by=[_abs_weighted_tail_sub_le(a, b, m, n - m, B)],
    )
    l.auto(
        by=[
            real.abs_triangle(weighted, 0, partial * b[n]),
            real.abs_mul(partial, b[n]),
            real.abs.defn(b[n]),
        ]
    )
