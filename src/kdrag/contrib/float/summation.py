"""
Rounding error of recursive summation (Higham, *Accuracy and Stability of Numerical Algorithms*, §4.2).

The computed partial sums s[1] = x[0], s[i+1] ≈ s[i] + x[i] only need Higham's standard model,
|s[i+1] - (s[i] + x[i])| <= u |s[i] + x[i]|, so the results hold for any rounding that satisfies it;
`rsum_error_flx` instantiates it for round to nearest in FLX(p) with u = 2^-p.

Python floats are binary64, so a left-to-right loop meets the bound with u = 2^-53 when
nothing underflows. (Python's own `sum` is compensated since 3.12, and NumPy's is pairwise,
so neither is recursive summation.)

>>> from fractions import Fraction
>>> xs = [0.1, 1e8, -1e8, 0.3, 2.5e-3, 7.0, -6.9]
>>> acc = xs[0]
>>> for v in xs[1:]:
...     acc = acc + v
>>> err = abs(Fraction(acc) - sum(map(Fraction, xs)))
>>> u = Fraction(1, 2**53)
>>> err <= 6 * u / (1 - 6 * u) * sum(abs(Fraction(v)) for v in xs)
True
"""

import kdrag.real as real
from kdrag import Theorem, define, prove
from kdrag.smt import (
    Abs,
    ForAll,
    Ints,
    Lambda,
    RealVal,
    Reals,
    Const,
    ArraySort,
    IntSort,
    RealSort,
)
from kdrag.real.rseq import cumsum, cumsum_succ
from kdrag.contrib.float.bpow import bpow, bpow_pos
from kdrag.contrib.float.flt import FLX_format, rnd_n_pt_flx_error
from kdrag.contrib.float.rnd import rnd_n_pt

i, k, n, p = Ints("i k n p")
u, g = Reals("u g")
x = Const("x", ArraySort(IntSort(), RealSort()))
s = Const("s", ArraySort(IntSort(), RealSort()))


def abs_seq(x):
    return Lambda(i, Abs(x[i]))


rsum_step = define(
    "rsum_step", [x, s, u, i], Abs(s[i + 1] - (s[i] + x[i])) <= u * Abs(s[i] + x[i])
)


@Theorem(ForAll([x, k], k >= 0, Abs(cumsum(x)[k]) <= cumsum(abs_seq(x))[k]))
def abs_cumsum_le(l):
    """|x_0 + ... + x_{k-1}| <= |x_0| + ... + |x_{k-1}|."""
    x, k = l.fixes()
    l.induct(k)
    l.auto()
    l.auto(by=[cumsum.defn(x), cumsum.defn(abs_seq(x))])
    k = l.fix()
    l.auto(by=[cumsum_succ(x, k), cumsum_succ(abs_seq(x), k)])


@Theorem(ForAll([u, k], u >= 0, k >= 0, real.pownat(1 + u, k) >= 1))
def pownat_ge_one(l):
    u, k = l.fixes()
    l.induct(k)
    l.auto()
    l.auto(by=[real.pownat_zero(1 + u)])
    k = l.fix()
    l.auto(by=[real.pownat_succ(1 + u, k)])


# The arithmetic of one induction step, over plain reals.
e_new, e_old, s2, a1, a2, g2 = Reals("e_new e_old s2 a1 a2 g2")
_rsum_arith = prove(
    ForAll(
        [u, g, g2, e_new, e_old, s2, a1, a2],
        u >= 0,
        g >= 1,
        g2 == (1 + u) * g,
        e_new <= (1 + u) * e_old + u * s2,
        e_old <= (g - 1) * a1,
        a1 <= a2,
        s2 <= a2,
        RealVal(0) <= a1,
        e_new <= (g2 - 1) * a2,
    )
)


@Theorem(
    ForAll(
        [x, s, u, n],
        u >= 0,
        s[1] == x[0],
        ForAll(i, 1 <= i, i < n, rsum_step(x, s, u, i)),
        ForAll(
            k,
            k >= 0,
            k < n,
            Abs(s[k + 1] - cumsum(x)[k + 1])
            <= (real.pownat(1 + u, k) - 1) * cumsum(abs_seq(x))[k + 1],
        ),
    )
)
def rsum_error(l):
    """Higham (4.3): summing n terms left to right, the error is at most ((1+u)^(n-1) - 1) sum |x_i|."""
    x, s, u, n = l.fixes()
    l.intros()
    S, A = cumsum(x), cumsum(abs_seq(x))
    k = l.fix()
    l.induct(k)
    # k < 0 is vacuous; k = 0 is the exact first term
    l.auto()
    l.auto(
        by=[
            cumsum_succ(x, 0),
            cumsum_succ(abs_seq(x), 0),
            cumsum.defn(x),
            cumsum.defn(abs_seq(x)),
            real.pownat_zero(1 + u),
        ]
    )
    k = l.fix()
    l.intros()
    # one more rounded addition: the old error grows by (1+u), plus u |exact partial sum|
    k2 = k + 1 + 1  # the goal's own index term
    e_old = Abs(s[k + 1] - S[k + 1])
    e_new = Abs(s[k2] - S[k2])
    l.have(S[k2] == S[k + 1] + x[k + 1], by=[cumsum_succ(x, k + 1)])
    l.have(A[k2] == A[k + 1] + Abs(x[k + 1]), by=[cumsum_succ(abs_seq(x), k + 1)])
    l.have(rsum_step(x, s, u, k + 1), by=[])
    l.have(
        Abs(s[k2] - (s[k + 1] + x[k + 1])) <= u * Abs(s[k + 1] + x[k + 1]),
        by=[rsum_step.defn(x, s, u, k + 1)],
    )
    l.have(Abs(s[k + 1] + x[k + 1]) <= Abs(S[k2]) + e_old, by=[])
    l.have(u * Abs(s[k + 1] + x[k + 1]) <= u * Abs(S[k2]) + u * e_old, by=[])
    l.have(e_new <= (1 + u) * e_old + u * Abs(S[k2]), by=[])
    # the premises of the step arithmetic, one at a time
    g_ = real.pownat(1 + u, k)
    l.have(e_old <= (g_ - 1) * A[k + 1], by=[])
    l.have(g_ >= 1, by=[pownat_ge_one(u, k)])
    l.have(RealVal(0) <= A[k + 1], by=[abs_cumsum_le(x, k + 1)])
    l.have(Abs(S[k2]) <= A[k2], by=[abs_cumsum_le(x, k2)])
    g2_ = real.pownat(1 + u, k + 1)
    l.have(g2_ == (1 + u) * g_, by=[real.pownat_succ(1 + u, k)])
    l.auto(by=[_rsum_arith(u, g_, g2_, e_new, e_old, Abs(S[k2]), A[k + 1], A[k2])])


def gamma(k, u):
    """Higham's gamma_k = k u / (1 - k u)."""
    return k * u / (1 - k * u)


@Theorem(
    ForAll([u, k], u >= 0, k >= 0, k * u < 1, real.pownat(1 + u, k) * (1 - k * u) <= 1)
)
def pownat_mul_le_one(l):
    """Higham Lemma 3.1 in product form: (1+u)^k (1 - k u) <= 1, so (1+u)^k - 1 <= gamma_k."""
    u, k = l.fixes()
    l.induct(k)
    l.auto()
    l.auto(by=[real.pownat_zero(1 + u)])
    k = l.fix()
    l.intros()
    g_ = real.pownat(1 + u, k)
    # (1+u)(1 - (k+1)u) = 1 - k u - (k+1) u^2 <= 1 - k u
    l.have((1 + u) * (1 - (k + 1) * u) <= 1 - k * u, by=[])
    l.have(g_ * (1 - k * u) <= 1, by=[])
    l.have(RealVal(0) <= 1 - (k + 1) * u, by=[])
    l.auto(by=[real.pownat_succ(1 + u, k), pownat_ge_one(u, k)])


e, a = Reals("e a")
_gamma_arith = prove(
    ForAll(
        [u, g, e, a, k],
        u >= 0,
        k * u < 1,
        g * (1 - k * u) <= 1,
        e <= (g - 1) * a,
        RealVal(0) <= a,
        e <= k * u / (1 - k * u) * a,
    )
)


@Theorem(
    ForAll(
        [x, s, u, n],
        u >= 0,
        n >= 1,
        (n - 1) * u < 1,
        s[1] == x[0],
        ForAll(i, 1 <= i, i < n, rsum_step(x, s, u, i)),
        Abs(s[n] - cumsum(x)[n]) <= gamma(n - 1, u) * cumsum(abs_seq(x))[n],
    )
)
def rsum_error_gamma(l):
    """Higham (4.4): |s_n - sum x_i| <= gamma_{n-1} sum |x_i|."""
    x, s, u, n = l.fixes()
    l.intros()
    k = n - 1
    l.have(
        Abs(s[k + 1] - cumsum(x)[k + 1])
        <= (real.pownat(1 + u, k) - 1) * cumsum(abs_seq(x))[k + 1],
        by=[rsum_error(x, s, u, n)],
    )
    l.auto(
        by=[
            _gamma_arith(
                u,
                real.pownat(1 + u, k),
                Abs(s[n] - cumsum(x)[n]),
                cumsum(abs_seq(x))[n],
                k,
            ),
            pownat_mul_le_one(u, k),
            abs_cumsum_le(x, n),
        ]
    )


@Theorem(
    ForAll(
        [x, s, p, n],
        p >= 1,
        n >= 1,
        (n - 1) * bpow(-p) < 1,
        s[1] == x[0],
        ForAll(i, 1 <= i, i < n, rnd_n_pt(FLX_format(p), s[i] + x[i], s[i + 1])),
        Abs(s[n] - cumsum(x)[n]) <= gamma(n - 1, bpow(-p)) * cumsum(abs_seq(x))[n],
    )
)
def rsum_error_flx(l):
    """Recursive summation rounded to nearest in FLX(p): the error is at most gamma_{n-1} sum |x_i|, u = 2^-p."""
    x, s, p, n = l.fixes()
    l.intros()
    u = bpow(-p)
    # each nearest rounding satisfies the standard model with u = 2^-p
    l.have(ForAll(i, 1 <= i, i < n, rsum_step(x, s, u, i)))
    with l:
        i_ = l.fix()
        l.intros()
        l.auto(
            by=[
                rsum_step.defn(x, s, u, i_),
                rnd_n_pt_flx_error(p, s[i_] + x[i_], s[i_ + 1]),
            ]
        )
    l.auto(by=[rsum_error_gamma(x, s, u, n), bpow_pos(-p)])
