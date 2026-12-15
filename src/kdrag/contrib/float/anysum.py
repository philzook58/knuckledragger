"""
Rounding error of summation in any order (Higham, *Accuracy and Stability of Numerical Algorithms*, §4.2).

Summation as merges on an array of slots, Higham's Algorithm 4.1: slot t of V starts as x[t],
and step t replaces slot a[t] by the rounded sum of slots a[t] and b[t] and clears slot b[t].
Recursive, pairwise and NumPy's blocked summation are all merge schedules.

Ghost arrays record what each slot stands for: S[t][j] is its exact sum, A[t][j] the sum of the
absolute values of its terms, and D[t][j] the depth of its summation tree. Every slot satisfies
|V - S| <= ((1+u)^D - 1) A (`merge_slot_bound`), and merges keep sum S and sum A over the slots
(`merge_cumsum`). When one slot r is left, its error is at most gamma_D sum |x_i| (`merge_sum_error_gamma`).

Pairwise summation merges neighbours in rounds, so its depth is ceil(log2 n). In binary64
(u = 2^-53, nothing underflowing):

>>> from fractions import Fraction
>>> xs = [0.1 * (-3) ** i for i in range(20)] + [1e-3, 7.0]
>>> V, D = list(xs), [0] * len(xs)
>>> step = 1
>>> while step < len(xs):
...     for a in range(0, len(xs) - step, 2 * step):
...         V[a], V[a + step] = V[a] + V[a + step], 0.0
...         D[a], D[a + step] = max(D[a], D[a + step]) + 1, 0
...     step *= 2
>>> D[0]
5
>>> u = Fraction(1, 2**53)
>>> err = abs(Fraction(V[0]) - sum(map(Fraction, xs)))
>>> err <= D[0] * u / (1 - D[0] * u) * sum(abs(Fraction(v)) for v in xs)
True
"""

import kdrag.real as real
from kdrag import Theorem, define, prove
from kdrag.smt import (
    Abs,
    And,
    ArraySort,
    Const,
    Consts,
    ForAll,
    If,
    IntSort,
    IntVal,
    Ints,
    K,
    RealSort,
    RealVal,
    Reals,
    Store,
)
from kdrag.real.rseq import cumsum, cumsum_succ
from kdrag.contrib.float.summation import (
    _gamma_arith,
    abs_seq,
    gamma,
    pownat_ge_one,
    pownat_mul_le_one,
)

RSeq = ArraySort(IntSort(), RealSort())
x, f, w = Consts("x f w", RSeq)
V, S, A = Consts("V S A", ArraySort(IntSort(), RSeq))
D = Const("D", ArraySort(IntSort(), ArraySort(IntSort(), IntSort())))
a, b = Consts("a b", ArraySort(IntSort(), IntSort()))
i, j, k, n, r, t, T = Ints("i j k n r t T")
u, v = Reals("u v")


def _merge(X, t, a, b, new, zero):
    """Slot a[t] of X[t] replaced by `new`, slot b[t] cleared."""
    return Store(Store(X[t], a[t], new), b[t], zero)


def _merge_step_body(V, S, A, D, w, a, b, u, t):
    return And(
        a[t] != b[t],
        Abs(w[t] - (V[t][a[t]] + V[t][b[t]])) <= u * Abs(V[t][a[t]] + V[t][b[t]]),
        V[t + 1] == _merge(V, t, a, b, w[t], RealVal(0)),
        S[t + 1] == _merge(S, t, a, b, S[t][a[t]] + S[t][b[t]], RealVal(0)),
        A[t + 1] == _merge(A, t, a, b, A[t][a[t]] + A[t][b[t]], RealVal(0)),
        D[t + 1]
        == _merge(
            D,
            t,
            a,
            b,
            If(D[t][a[t]] >= D[t][b[t]], D[t][a[t]], D[t][b[t]]) + 1,
            IntVal(0),
        ),
    )


merge_step = define(
    "merge_step",
    [V, S, A, D, w, a, b, u, t],
    _merge_step_body(V, S, A, D, w, a, b, u, t),
)

slot_bound = define(
    "slot_bound",
    [V, S, A, D, u, t, j],
    And(
        D[t][j] >= 0,
        Abs(S[t][j]) <= A[t][j],
        Abs(V[t][j] - S[t][j]) <= (real.pownat(1 + u, D[t][j]) - 1) * A[t][j],
    ),
)


@Theorem(
    ForAll(
        [u, i, k],
        u >= 0,
        i >= 0,
        k >= 0,
        real.pownat(1 + u, i) <= real.pownat(1 + u, i + k),
    )
)
def pownat_le_add(l):
    """(1+u)^i <= (1+u)^(i+k)."""
    u, i, k = l.fixes()
    l.induct(k)
    l.auto()
    l.auto()
    k = l.fix()
    l.intros()
    l.auto(by=[real.pownat_succ(1 + u, i + k), pownat_ge_one(u, i + k)])


# The arithmetic of one merge, over plain reals.
va, vb, sa, sb, aa, ab, g, ga, E, e, ea, eb, m = Reals(
    "va vb sa sb aa ab g ga E e ea eb m"
)
_merge_abs = prove(
    ForAll(
        [va, vb, sa, sb, aa, ab, v],
        Abs(sa) <= aa,
        Abs(sb) <= ab,
        And(
            Abs(sa + sb) <= aa + ab,
            Abs(v - (sa + sb)) <= Abs(v - (va + vb)) + Abs(va - sa) + Abs(vb - sb),
            Abs(va + vb) <= aa + ab + Abs(va - sa) + Abs(vb - sb),
        ),
    )
)
_merge_scale = prove(
    ForAll([g, ga, aa, ea], ga <= g, aa >= 0, ea <= (ga - 1) * aa, ea <= (g - 1) * aa)
)
_merge_arith = prove(
    ForAll(
        [u, g, E, e, ea, eb, m, aa, ab],
        u >= 0,
        g >= 1,
        E <= e + ea + eb,
        e <= u * m,
        m <= aa + ab + ea + eb,
        ea <= (g - 1) * aa,
        eb <= (g - 1) * ab,
        E <= ((1 + u) * g - 1) * (aa + ab),
    )
)


@Theorem(
    ForAll(
        [V, S, A, D, w, a, b, u, t],
        u >= 0,
        merge_step(V, S, A, D, w, a, b, u, t),
        ForAll(j, slot_bound(V, S, A, D, u, t, j)),
        ForAll(j, slot_bound(V, S, A, D, u, t + 1, j)),
    )
)
def merge_slot_bound(l):
    """One merge keeps |V - S| <= ((1+u)^D - 1) A in every slot."""
    V, S, A, D, w, a, b, u, t = l.fixes()
    l.intros()
    j = l.fix()
    t1 = t + 1
    l.have(
        _merge_step_body(V, S, A, D, w, a, b, u, t),
        by=[merge_step.defn(V, S, A, D, w, a, b, u, t)],
    )
    l.unfold(slot_bound)
    l.cases(j == b[t], And(j != a[t], j != b[t]), j == a[t])
    # the cleared slot is zero, and an untouched slot keeps its bound
    with l.case(j == b[t]):
        l.auto(by=[real.pownat_zero(1 + u)])
    with l.case(And(j != a[t], j != b[t])):
        l.auto(by=[slot_bound.defn(V, S, A, D, u, t, j)])
    # the merged slot: both children's bounds, at the larger depth, plus one rounding
    with l.case(j == a[t]):
        ai, bi = a[t], b[t]
        Va, Vb, Sa, Sb, Aa, Ab = (
            V[t][ai],
            V[t][bi],
            S[t][ai],
            S[t][bi],
            A[t][ai],
            A[t][bi],
        )
        Da, Db = D[t][ai], D[t][bi]
        dm = If(Da >= Db, Da, Db)
        g_, g2 = real.pownat(1 + u, dm), real.pownat(1 + u, dm + 1)
        l.have(slot_bound(V, S, A, D, u, t, ai), by=[])
        l.have(slot_bound(V, S, A, D, u, t, bi), by=[])
        l.have(
            And(
                Da >= 0,
                Abs(Sa) <= Aa,
                Abs(Va - Sa) <= (real.pownat(1 + u, Da) - 1) * Aa,
            ),
            by=[slot_bound.defn(V, S, A, D, u, t, ai)],
        )
        l.have(
            And(
                Db >= 0,
                Abs(Sb) <= Ab,
                Abs(Vb - Sb) <= (real.pownat(1 + u, Db) - 1) * Ab,
            ),
            by=[slot_bound.defn(V, S, A, D, u, t, bi)],
        )
        l.have(V[t1][j] == w[t], by=[])
        l.have(S[t1][j] == Sa + Sb, by=[])
        l.have(A[t1][j] == Aa + Ab, by=[])
        l.have(D[t1][j] == dm + 1, by=[])
        # both children's growth factors are at most (1+u)^max
        l.have(real.pownat(1 + u, Da) <= g_, by=[pownat_le_add(u, Da, dm - Da)])
        l.have(real.pownat(1 + u, Db) <= g_, by=[pownat_le_add(u, Db, dm - Db)])
        l.have(g2 == (1 + u) * g_, by=[real.pownat_succ(1 + u, dm)])
        ea_, eb_ = Abs(Va - Sa), Abs(Vb - Sb)
        l.have(
            ea_ <= (g_ - 1) * Aa, by=[_merge_scale(g_, real.pownat(1 + u, Da), Aa, ea_)]
        )
        l.have(
            eb_ <= (g_ - 1) * Ab, by=[_merge_scale(g_, real.pownat(1 + u, Db), Ab, eb_)]
        )
        l.auto(
            by=[
                _merge_abs(Va, Vb, Sa, Sb, Aa, Ab, w[t]),
                _merge_arith(
                    u,
                    g_,
                    Abs(w[t] - (Sa + Sb)),
                    Abs(w[t] - (Va + Vb)),
                    ea_,
                    eb_,
                    Abs(Va + Vb),
                    Aa,
                    Ab,
                ),
                pownat_ge_one(u, dm),
            ]
        )


@Theorem(
    ForAll(
        [f, i, v, n],
        n >= 0,
        cumsum(Store(f, i, v))[n]
        == cumsum(f)[n] + If(And(0 <= i, i < n), v - f[i], RealVal(0)),
    )
)
def cumsum_store(l):
    """Changing one entry changes the partial sums that include it by the difference."""
    f, i, v, n = l.fixes()
    l.induct(n)
    l.auto()
    l.auto(by=[cumsum.defn(f), cumsum.defn(Store(f, i, v))])
    n = l.fix()
    l.auto(by=[cumsum_succ(f, n), cumsum_succ(Store(f, i, v), n)])


@Theorem(
    ForAll(
        [f, r, n],
        0 <= r,
        r < n,
        ForAll(j, 0 <= j, j < n, j != r, f[j] == 0),
        cumsum(f)[n] == f[r],
    )
)
def cumsum_eq_single(l):
    """A sum with one nonzero term in range is that term."""
    f, r, n = l.fixes()
    l.intros()
    l.have(ForAll(k, k >= 0, k <= n, cumsum(f)[k] == If(r < k, f[r], RealVal(0))))
    with l:
        k0 = l.fix()
        l.induct(k0)
        l.auto()
        l.auto(by=[cumsum.defn(f)])
        k1 = l.fix()
        l.intros()
        l.auto(by=[cumsum_succ(f, k1)])
    l.auto()


@Theorem(
    ForAll(
        [V, S, A, D, w, a, b, u, t, n],
        merge_step(V, S, A, D, w, a, b, u, t),
        0 <= a[t],
        a[t] < n,
        0 <= b[t],
        b[t] < n,
        And(
            cumsum(S[t + 1])[n] == cumsum(S[t])[n],
            cumsum(A[t + 1])[n] == cumsum(A[t])[n],
        ),
    )
)
def merge_cumsum(l):
    """A merge moves slot b[t] into slot a[t], so the sums over the slots stay the same."""
    V, S, A, D, w, a, b, u, t, n = l.fixes()
    l.intros()
    l.have(
        _merge_step_body(V, S, A, D, w, a, b, u, t),
        by=[merge_step.defn(V, S, A, D, w, a, b, u, t)],
    )
    # each of S and A is two stores, at a[t] and then b[t]
    by = []
    for X in [S, A]:
        new = X[t][a[t]] + X[t][b[t]]
        X1 = Store(X[t], a[t], new)
        by += [
            cumsum_store(X[t], a[t], new, n),
            cumsum_store(X1, b[t], RealVal(0), n),
        ]
    l.auto(by=by)


def _merges(x, V, S, A, D, w, a, b, u, n, T):
    """Hypotheses: slots start as x[0..n), and T merges of in-range slots follow."""
    return [
        V[0] == x,
        S[0] == x,
        A[0] == abs_seq(x),
        D[0] == K(IntSort(), IntVal(0)),
        ForAll(
            t,
            0 <= t,
            t < T,
            And(
                merge_step(V, S, A, D, w, a, b, u, t),
                0 <= a[t],
                a[t] < n,
                0 <= b[t],
                b[t] < n,
            ),
        ),
    ]


@Theorem(
    ForAll(
        [x, V, S, A, D, w, a, b, u, n, T],
        u >= 0,
        *_merges(x, V, S, A, D, w, a, b, u, n, T),
        ForAll(
            t,
            0 <= t,
            t <= T,
            And(
                ForAll(j, slot_bound(V, S, A, D, u, t, j)),
                cumsum(S[t])[n] == cumsum(x)[n],
                cumsum(A[t])[n] == cumsum(abs_seq(x))[n],
            ),
        ),
    )
)
def merge_sum(l):
    """Higham Algorithm 4.1: after any merges every slot keeps its bound, and the slot sums are unchanged."""
    x, V, S, A, D, w, a, b, u, n, T = l.fixes()
    l.intros()
    t = l.fix()
    l.induct(t)
    l.auto()
    # the start: each slot is one exact term at depth 0
    l.have(ForAll(j, slot_bound(V, S, A, D, u, 0, j)))
    with l:
        j0 = l.fix()
        l.auto(by=[slot_bound.defn(V, S, A, D, u, 0, j0), real.pownat_zero(1 + u)])
    l.auto()
    t = l.fix()
    l.intros()
    l.auto(
        by=[
            merge_slot_bound(V, S, A, D, w, a, b, u, t),
            merge_cumsum(V, S, A, D, w, a, b, u, t, n),
        ]
    )


@Theorem(
    ForAll(
        [x, V, S, A, D, w, a, b, u, n, T, r],
        u >= 0,
        T >= 0,
        *_merges(x, V, S, A, D, w, a, b, u, n, T),
        0 <= r,
        r < n,
        ForAll(j, 0 <= j, j < n, j != r, A[T][j] == 0),
        Abs(V[T][r] - cumsum(x)[n])
        <= (real.pownat(1 + u, D[T][r]) - 1) * cumsum(abs_seq(x))[n],
    )
)
def merge_sum_error(l):
    """When only slot r holds terms, it is within ((1+u)^D - 1) sum |x_i| of the exact sum."""
    x, V, S, A, D, w, a, b, u, n, T, r = l.fixes()
    l.intros()
    l.have(
        And(
            ForAll(j, slot_bound(V, S, A, D, u, T, j)),
            cumsum(S[T])[n] == cumsum(x)[n],
            cumsum(A[T])[n] == cumsum(abs_seq(x))[n],
        ),
        by=[merge_sum(x, V, S, A, D, w, a, b, u, n, T)],
    )
    # the other slots are empty, so slot r holds both sums
    l.have(ForAll(j, 0 <= j, j < n, j != r, S[T][j] == 0))
    with l:
        j0 = l.fix()
        l.intros()
        l.auto(by=[slot_bound.defn(V, S, A, D, u, T, j0)])
    l.have(cumsum(S[T])[n] == S[T][r], by=[cumsum_eq_single(S[T], r, n)])
    l.have(cumsum(A[T])[n] == A[T][r], by=[cumsum_eq_single(A[T], r, n)])
    l.auto(by=[slot_bound.defn(V, S, A, D, u, T, r)])


@Theorem(
    ForAll(
        [x, V, S, A, D, w, a, b, u, n, T, r],
        u >= 0,
        T >= 0,
        *_merges(x, V, S, A, D, w, a, b, u, n, T),
        0 <= r,
        r < n,
        ForAll(j, 0 <= j, j < n, j != r, A[T][j] == 0),
        D[T][r] * u < 1,
        Abs(V[T][r] - cumsum(x)[n]) <= gamma(D[T][r], u) * cumsum(abs_seq(x))[n],
    )
)
def merge_sum_error_gamma(l):
    """Higham (4.6) with the tree depth: |fl(sum) - sum x_i| <= gamma_D sum |x_i|."""
    x, V, S, A, D, w, a, b, u, n, T, r = l.fixes()
    l.intros()
    d = D[T][r]
    err, tot = Abs(V[T][r] - cumsum(x)[n]), cumsum(abs_seq(x))[n]
    l.have(
        err <= (real.pownat(1 + u, d) - 1) * tot,
        by=[merge_sum_error(x, V, S, A, D, w, a, b, u, n, T, r)],
    )
    l.have(
        d >= 0,
        by=[
            merge_sum(x, V, S, A, D, w, a, b, u, n, T),
            slot_bound.defn(V, S, A, D, u, T, r),
        ],
    )
    l.have(
        RealVal(0) <= tot,
        by=[
            merge_sum(x, V, S, A, D, w, a, b, u, n, T),
            slot_bound.defn(V, S, A, D, u, T, r),
            cumsum_eq_single(A[T], r, n),
        ],
    )
    l.auto(
        by=[
            _gamma_arith(u, real.pownat(1 + u, d), err, tot, d),
            pownat_mul_le_one(u, d),
        ]
    )
