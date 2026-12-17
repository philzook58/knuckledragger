"""
Rounding error of an inner product (Higham, *Accuracy and Stability of Numerical Algorithms*, §3.1).

Left to right: p[i] ≈ x[i] y[i] (one rounded product each), then recursive summation of the p[i].
Under the standard model this gives Higham (3.5): |s_n - x^T y| <= gamma_n sum |x_i y_i|.
"""

from kdrag import Theorem, prove
from kdrag.smt import (
    Abs,
    And,
    ArraySort,
    Const,
    ForAll,
    IntSort,
    Ints,
    Lambda,
    RealSort,
    RealVal,
    Reals,
)
from kdrag.real.rseq import cumsum, cumsum_succ
from kdrag.contrib.float.summation import (
    abs_cumsum_le,
    abs_seq,
    gamma,
    rsum_error_gamma,
    rsum_step,
)

i, k, n = Ints("i k n")
(u,) = Reals("u")
x, y, p, s = (Const(name, ArraySort(IntSort(), RealSort())) for name in "xyps")


def prod_seq(x, y):
    return Lambda(i, x[i] * y[i])


def abs_prod_seq(x, y):
    return Lambda(i, Abs(x[i] * y[i]))


# Arithmetic over plain reals, so the main proofs only instantiate it.
E, E2, A, A2, e, a, P_, X_, e1, e2 = Reals("E E2 A A2 e a P X e1 e2")
_err_step = prove(
    ForAll(
        [u, E, E2, A, A2, e, a],
        E <= u * A,
        e <= u * a,
        E2 <= E + e,
        A2 == A + a,
        E2 <= u * A2,
    )
)
_abs_step = prove(
    ForAll(
        [u, E, E2, A, A2, e, a],
        E <= (1 + u) * A,
        e <= (1 + u) * a,
        E2 == E + e,
        A2 == A + a,
        E2 <= (1 + u) * A2,
    )
)
_gamma_succ = prove(
    ForAll(
        [u, k, e, e1, e2, P_, X_],
        u >= 0,
        k >= 0,
        (k + 1) * u < 1,
        e <= e1 + e2,
        e1 <= gamma(k, u) * P_,
        e2 <= u * X_,
        P_ <= (1 + u) * X_,
        RealVal(0) <= X_,
        e <= gamma(k + 1, u) * X_,
    )
)


@Theorem(
    ForAll(
        [x, y, p, u, n],
        ForAll(i, 0 <= i, i < n, Abs(p[i] - x[i] * y[i]) <= u * Abs(x[i] * y[i])),
        ForAll(
            k,
            k >= 0,
            k <= n,
            And(
                Abs(cumsum(p)[k] - cumsum(prod_seq(x, y))[k])
                <= u * cumsum(abs_prod_seq(x, y))[k],
                cumsum(abs_seq(p))[k] <= (1 + u) * cumsum(abs_prod_seq(x, y))[k],
            ),
        ),
    )
)
def _rounded_products(l):
    """Summing per-term errors: the rounded products sum to x^T y within u sum |x_i y_i|."""
    x, y, p, u, n = l.fixes()
    l.intro()
    xy = prod_seq(x, y)
    S, Sp, A, Ap = cumsum(xy), cumsum(p), cumsum(abs_prod_seq(x, y)), cumsum(abs_seq(p))
    k = l.fix()
    l.induct(k)
    l.auto()
    l.auto(
        by=[
            cumsum.defn(xy),
            cumsum.defn(p),
            cumsum.defn(abs_prod_seq(x, y)),
            cumsum.defn(abs_seq(p)),
        ]
    )
    k = l.fix()
    l.intros()
    k1 = k + 1
    # add the k-th term to every partial sum
    l.have(S[k1] == S[k] + x[k] * y[k], by=[cumsum_succ(xy, k)])
    l.have(Sp[k1] == Sp[k] + p[k], by=[cumsum_succ(p, k)])
    l.have(A[k1] == A[k] + Abs(x[k] * y[k]), by=[cumsum_succ(abs_prod_seq(x, y), k)])
    l.have(Ap[k1] == Ap[k] + Abs(p[k]), by=[cumsum_succ(abs_seq(p), k)])
    l.have(Abs(p[k] - x[k] * y[k]) <= u * Abs(x[k] * y[k]), by=[])
    l.have(Abs(Sp[k] - S[k]) <= u * A[k], by=[])
    l.have(Ap[k] <= (1 + u) * A[k], by=[])
    l.have(Abs(Sp[k1] - S[k1]) <= Abs(Sp[k] - S[k]) + Abs(p[k] - x[k] * y[k]), by=[])
    l.have(Abs(p[k]) <= (1 + u) * Abs(x[k] * y[k]), by=[])
    l.auto(
        by=[
            _err_step(
                u,
                Abs(Sp[k] - S[k]),
                Abs(Sp[k1] - S[k1]),
                A[k],
                A[k1],
                Abs(p[k] - x[k] * y[k]),
                Abs(x[k] * y[k]),
            ),
            _abs_step(u, Ap[k], Ap[k1], A[k], A[k1], Abs(p[k]), Abs(x[k] * y[k])),
        ]
    )


@Theorem(
    ForAll(
        [x, y, p, s, u, n],
        u >= 0,
        n >= 1,
        n * u < 1,
        ForAll(i, 0 <= i, i < n, Abs(p[i] - x[i] * y[i]) <= u * Abs(x[i] * y[i])),
        s[1] == p[0],
        ForAll(i, 1 <= i, i < n, rsum_step(p, s, u, i)),
        Abs(s[n] - cumsum(prod_seq(x, y))[n])
        <= gamma(n, u) * cumsum(abs_prod_seq(x, y))[n],
    )
)
def dot_error(l):
    """Higham (3.5): |fl(x^T y) - x^T y| <= gamma_n sum |x_i y_i|, evaluated left to right."""
    x, y, p, s, u, n = l.fixes()
    l.intros()
    xy = prod_seq(x, y)
    S, Sp, A, Ap = cumsum(xy), cumsum(p), cumsum(abs_prod_seq(x, y)), cumsum(abs_seq(p))
    # summing the rounded products, and the products' own rounding errors
    l.have(
        Abs(s[n] - Sp[n]) <= gamma(n - 1, u) * Ap[n], by=[rsum_error_gamma(p, s, u, n)]
    )
    l.have(
        Abs(Sp[n] - S[n]) <= u * A[n],
        by=[_rounded_products(x, y, p, u, n)],
    )
    l.have(Ap[n] <= (1 + u) * A[n], by=[_rounded_products(x, y, p, u, n)])
    l.have(Abs(s[n] - S[n]) <= Abs(s[n] - Sp[n]) + Abs(Sp[n] - S[n]), by=[])
    # sum |x_i y_i| >= 0 because sum |p_i| >= 0 and sum |p_i| <= (1 + u) sum |x_i y_i|
    l.have(RealVal(0) <= Ap[n], by=[abs_cumsum_le(p, n)])
    l.have(RealVal(0) <= A[n], by=[])
    l.auto(
        by=[
            _gamma_succ(
                u,
                n - 1,
                Abs(s[n] - S[n]),
                Abs(s[n] - Sp[n]),
                Abs(Sp[n] - S[n]),
                Ap[n],
                A[n],
            )
        ]
    )
