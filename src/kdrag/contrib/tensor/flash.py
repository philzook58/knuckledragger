"""
FlashAttention's online softmax computes softmax attention.

FlashAttention (Dao et al., 2022) works through the keys block by block. A block keeps
its max `m`, its weight sum `l = Σ exp(s - m)`, and its weighted values
`o = Σ exp(s - m) v`. Merging two blocks rescales each by `exp(m_block - m)` for the
merged max `m`. `attention_row` and `flash_row` are plain NumPy for one query row; the
theorems are about their traces (`trace.Sym`), with symbolic sizes.

Over the reals, the max is only there for floating point: the merge is right for any
shift, because softmax is shift invariant. The premises `exp_add` and `exp_pos` are all
the proofs use about `exp`. So the theorem also covers an empty block (`k = 0` or
`k = n`), where NumPy's max raises and the trace's is an unspecified value.
"""

import numpy as np

from kdrag import Theorem
from kdrag.smt import ArraySort, Consts, ForAll, IntSort, Ints, Lambda, Reals, RealSort
import kdrag.real as real
import kdrag.smt as smt
from kdrag.real.rseq import finsum_nonneg, finsum_smul, finsum_succ, smul
from kdrag.contrib.analysis.finsum import finsum_congr, finsum_range_add
from kdrag.contrib.tensor import atl
from kdrag.contrib.tensor.trace import Sym


def attention_row(s, v):
    """`softmax(s) @ v`, shifted by the max as usual."""
    p = np.exp(s - s.max())
    return (p @ v) / p.sum()


def flash_row(s, v, k):
    """`attention_row` as two blocks, `[0, k)` and `[k, n)`, merged by online softmax."""
    s1, v1, s2, v2 = s[:k], v[:k], s[k:], v[k:]
    m1, m2 = s1.max(), s2.max()
    p1, p2 = np.exp(s1 - m1), np.exp(s2 - m2)
    l1, o1 = p1.sum(), p1 @ v1
    l2, o2 = p2.sum(), p2 @ v2
    m = np.maximum(m1, m2)
    a1, a2 = np.exp(m1 - m), np.exp(m2 - m)
    return (o1 * a1 + o2 * a2) / (l1 * a1 + l2 * a2)


x, y, c, d = Reals("x y c d")
n, k, i = Ints("n k i")
s, v = Consts("s v", ArraySort(IntSort(), RealSort()))
S, V = Sym.array(s, n), Sym.array(v, n)
exp_add = ForAll([x, y], real.exp(x + y) == real.exp(x) * real.exp(y))
exp_pos = ForAll([x], real.exp(x) > 0)


def _conclusion(t):
    """`t` without its leading premises."""
    while smt.is_implies(t):
        t = t.arg(1)
    return t


# A block's statistics are sums: `l` of `weights`, `o` of `weighted_values`.
# `(p * v).sum()` traces to the same term as `p @ v`.


def weights(S, V, c):
    return np.exp(S - c)


def weighted_values(S, V, c):
    return np.exp(S - c) * V


@Theorem(
    ForAll(
        [s, c, d],
        exp_add,
        ForAll([i], real.exp(c - d) * real.exp(s[i] - c) == real.exp(s[i] - d)),
    )
)
def exp_sub_rescale(l):
    s, c, d = l.fixes()
    h = l.intro()
    i = l.fix()
    l.specialize(h, c - d, s[i] - c)
    l.auto()


def _rescale(terms):
    """Changing a block's shift from `c` to `d` multiplies its sum by `exp(c - d)`."""

    @Theorem(
        ForAll(
            [s, v, n, c, d],
            exp_add,
            terms(S, V, c).sum().item() * real.exp(c - d)
            == terms(S, V, d).sum().item(),
        )
    )
    def rescale(l):
        s, v, n, c, d = l.fixes()
        h = l.intro()
        S, V = Sym.array(s, n), Sym.array(v, n)
        a, b = terms(S, V, c).lam(), terms(S, V, d).lam()
        # exp(c - d) * exp(s[i] - c) == exp(s[i] - d) for all i. Then drop exp_add:
        # left in the context, z3 instantiates it without end.
        shift = exp_sub_rescale(s, c, d)
        l.have(shift.thm.arg(1), by=[shift])
        l.clear(h)
        # So the terms rescale, and so does their sum.
        l.have(
            ForAll([i], smul(real.exp(c - d), a)[i] == b[i]),
            by=[smul.defn, a.decl().defn, b.decl().defn],
        )
        l.auto(by=[finsum_smul(a, real.exp(c - d), n)])

    return rescale


sum_rescale, dot_rescale = _rescale(weights), _rescale(weighted_values)


def _split(terms):
    """A block's sum over `[0, n)` is its sum over `[0, k)` plus that over `[k, n)`."""

    def stat(S, V):
        return terms(S, V, c).sum().item()

    @Theorem(
        ForAll(
            [s, v, n, k, c],
            0 <= k,
            k <= n,
            stat(S, V) == stat(S[:k], V[:k]) + stat(S[k:], V[k:]),
        )
    )
    def split(l):
        s, v, n, k, c = l.fixes()
        l.intros()
        S, V = Sym.array(s, n), Sym.array(v, n)
        a, b = terms(S, V, c).lam(), terms(S[k:], V[k:], c).lam()
        # Split the range at k. The tail of `a` agrees with `b`, the terms of the views
        # `s[k:]` and `v[k:]`, on the range.
        tail = Lambda([i], a[k + i])
        l.have(
            ForAll([i], 0 <= i, i < n - k, tail[i] == b[i]),
            by=[a.decl().defn, b.decl().defn, atl.truncl(k, s, n).decl().defn],
        )
        l.auto(by=[finsum_range_add(a, k, n - k), finsum_congr(tail, b, n - k)])

    return split


sum_split, dot_split = _split(weights), _split(weighted_values)


@Theorem(ForAll([s, n, c], exp_pos, n >= 1, np.exp(S - c).sum().item() > 0))
def sum_exp_pos(l):
    s, n, c = l.fixes()
    l.intros()
    a = np.exp(Sym.array(s, n) - c).lam()
    # The weights are positive, so the sum is at least its last weight.
    l.have(ForAll([i], i >= 0, a[i] >= 0), by=[a.decl().defn])
    l.auto(by=[a.decl().defn, finsum_succ(a, n - 1), finsum_nonneg(a, n - 1)])


@Theorem(
    ForAll(
        [s, v, n, k],
        exp_add,
        exp_pos,
        n >= 1,
        0 <= k,
        k <= n,
        flash_row(S, V, k).item() == attention_row(S, V).item(),
    )
)
def flash_row_eq_attention_row(l):
    s, v, n, k = l.fixes()
    add, pos, *_ = l.intros()
    S = Sym.array(s, n)
    m1, m2, mm = S[:k].max().item(), S[k:].max().item(), S.max().item()
    m = np.maximum(S[:k].max(), S[k:].max()).item()
    s2, v2 = atl.truncl(k, s, n), atl.truncl(k, v, n)
    facts = [sum_exp_pos(s, n, mm)]
    for rescale, split in [(sum_rescale, sum_split), (dot_rescale, dot_split)]:
        facts += [
            # Rescale each block from its own max to the merged max m.
            rescale(s, v, k, m1, m),
            rescale(s2, v2, n - k, m2, m),
            # The two blocks then make up the whole row.
            split(s, v, n, k, m),
            # Softmax is shift invariant: rescale the whole row from m to the true max.
            rescale(s, v, n, mm, m),
        ]
    for f in facts:
        l.have(_conclusion(f.thm), by=[f])
    # What's left is field arithmetic, given exp(mm - m) > 0.
    l.specialize(pos, mm - m)
    l.clear(add)
    l.auto()
