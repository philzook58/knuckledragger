"""
Convergence of sequences (Goldblatt ch. 6).

A real sequence `a : RSeq` extends to hyperinteger indices: for a hyperinteger
`N : Array(Int, Int)`, the extended term is `a*(N) = [a[N[n]]]` (Goldblatt
§3.13, Isabelle `starfun`). Convergence is the existing `rseq.has_lim`; the
nonstandard form is a theorem about it, not a second predicate.
"""

import kdrag.smt as smt
from kdrag import Theorem, define, define_const, prove
from kdrag.smt import (
    And,
    ArraySort,
    Consts,
    Exists,
    ForAll,
    Implies,
    Int,
    IntSort,
    Ints,
    IntVal,
    Lambda,
    Real,
    RealVal,
)
import kdrag.theories.real as real
from kdrag.theories.real.rseq import RSeq, eventually, has_lim, is_cauchy
from kdrag.theories.real.rseq import add as rseq_add, mul as rseq_mul
from kdrag.contrib.analysis.subsequence import _cluster as is_subseq_cluster
from kdrag.contrib.analysis.subsequence import is_bounded_nonneg

from .hyperreal import star_of
from .nsa import (
    _ring,
    approx,
    approx_trans,
    limited_add,
    limited_star_of,
    infinitesimal,
    is_st,
    is_st_add,
    is_st_mul,
    is_st_st,
    limited,
    st,
    within,
    within_of_infinitesimal,
)
from .star import U, U_of_eventually, n
from .transfer import by_transfer, transfer

IntSeq = ArraySort(IntSort(), IntSort())
M, N, Z = Consts("M N Z", IntSeq)
a = Consts("a", RSeq)[0]
L, r = Real("L"), Real("r")
k, z = Ints("k z")

# Hyperintegers: order, embedding, and the positive unlimited ones (Goldblatt *ℕ∞).
hilt = define("hilt", [M, N], U[Lambda(n, M[n] < N[n])])
star_of_int = define("star_of_int", [k], Lambda(n, k))
unlimited_int = define("unlimited_int", [N], ForAll(k, hilt(star_of_int(k), N)))
omega_int = define_const("omega_int", Lambda(n, n))

# §3.13: the extended term a_N.
starseq = define("starseq", [a, N], Lambda(n, a[N[n]]))


@Theorem(unlimited_int(omega_int))
def unlimited_omega_int(l):
    """ω = [n] is beyond every integer: {n | k < n} is a tail."""
    l.unfold(unlimited_int)
    k = l.fix()
    l.unfold(hilt, star_of_int, omega_int)
    big = Lambda(n, k < n)
    l.have(eventually(big))
    with l:
        l.unfold(eventually)
        l.exists(k)
        l.auto()
    l.auto(by=[U_of_eventually(big)])


@Theorem(ForAll([M, N], unlimited_int(M), hilt(M, N), unlimited_int(N)))
def unlimited_int_of_gt(l):
    """Anything beyond an unlimited hyperinteger is unlimited."""
    M, N = l.fixes()
    l.intros()
    l.unfold(unlimited_int)
    k = l.fix()
    gt_trans = ForAll(
        [M, N],
        Implies(And(hilt(star_of_int(k), M), hilt(M, N)), hilt(star_of_int(k), N)),
    )
    l.auto(by=[unlimited_int.defn(M), by_transfer(gt_trans)])


# Binder names match `rseq.has_lim`.
n_, N_ = Int("n"), Int("N")


def _tail(a, L, r, z):
    """Past z, the terms of a are within r of L."""
    return ForAll(n_, n_ > z, real.abs(a[n_] - L) < r)


@Theorem(ForAll([a, L, r], has_lim(a, L), r > 0, Exists(N_, _tail(a, L, r, N_))))
def _has_lim_cutoff(l):
    """The cutoff of `has_lim` for a given tolerance."""
    _, _, r = l.fixes()
    l.intros()
    l.unfold(has_lim, at=0)
    l.specialize(0, r)
    l.auto()


def _star_tail(a, L, r, Z):
    """Past Z, the extended terms of a are within r of L."""
    return ForAll(N, Implies(hilt(Z, N), within(starseq(a, N) - star_of(L), r)))


@Theorem(
    ForAll(
        [a, L],
        has_lim(a, L),
        ForAll(N, unlimited_int(N), approx(starseq(a, N), star_of(L))),
    )
)
def approx_of_has_lim(l):
    """Theorem 6.1.1, ⇒: the extended tail lies in the halo of L."""
    a, L = l.fixes()
    l.intro()
    N = l.fix()
    l.intro()
    l.unfold(approx)
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    z0, _ = l.obtain(Exists(N_, _tail(a, L, r, N_)), by=[_has_lim_cutoff(a, L, r)])
    # Transfer the standard tail to the extended one; N is past z0.
    tail = Implies(_tail(a, L, r, z0), _star_tail(a, L, r, star_of_int(z0)))
    l.auto(by=[unlimited_int.defn(N), by_transfer(tail, by=[real.abs.defn])])


@Theorem(
    ForAll(
        [a, L],
        ForAll(N, unlimited_int(N), approx(starseq(a, N), star_of(L))),
        has_lim(a, L),
    )
)
def has_lim_of_approx(l):
    """Theorem 6.1.1, ⇐: past ω every extended term is within r of L, so by
    (existential) transfer some standard z works."""
    a, L = l.fixes()
    h = l.intro()
    l.unfold(has_lim)
    r = l.fix()
    l.intro()
    star_tail = Exists(Z, _star_tail(a, L, r, Z))
    l.have(star_tail)
    with l:
        l.exists(omega_int)
        N = l.fix()
        l.intro()
        l.specialize(h, N)
        l.auto(
            by=[
                unlimited_int_of_gt(omega_int, N),
                unlimited_omega_int,
                approx.defn(starseq(a, N), star_of(L)),
                within_of_infinitesimal(starseq(a, N) - star_of(L), r),
            ]
        )
    l.auto(by=[transfer(star_tail), real.abs.defn])


@Theorem(
    ForAll(
        [a, L],
        smt.Eq(
            has_lim(a, L),
            ForAll(N, unlimited_int(N), approx(starseq(a, N), star_of(L))),
        ),
    )
)
def has_lim_iff_approx(l):
    """Theorem 6.1.1 (Isabelle `LIMSEQ_NSLIMSEQ_iff`)."""
    a, L = l.fixes()
    l.auto(by=[approx_of_has_lim(a, L), has_lim_of_approx(a, L)])


# §6.3: limit laws. By Theorem 6.1.1 the limit is the shadow of every extended
# term, and shadows add and multiply (Theorem 5.6.2).
b = Consts("b", RSeq)[0]
Lm = Real("M")


@Theorem(ForAll([a, b, L, Lm], has_lim(a, L), has_lim(b, Lm), has_lim(a + b, L + Lm)))
def has_lim_add_ns(l):
    """Theorem 6.3.1(1)."""
    a, b, L, Lm = l.fixes()
    l.intros()
    l.rw(has_lim_iff_approx(a + b, L + Lm))
    N = l.fix()
    l.intro()
    aN, bN = starseq(a, N), starseq(b, N)
    l.have(starseq(a + b, N) == aN + bN, by=[starseq.defn, rseq_add.defn])
    l.have(is_st(aN, L), by=[has_lim_iff_approx(a, L), is_st.defn(aN, L)])
    l.have(is_st(bN, Lm), by=[has_lim_iff_approx(b, Lm), is_st.defn(bN, Lm)])
    l.auto(by=[is_st_add(aN, bN, L, Lm), is_st.defn(aN + bN, L + Lm)])


@Theorem(ForAll([a, b, L, Lm], has_lim(a, L), has_lim(b, Lm), has_lim(a * b, L * Lm)))
def has_lim_mul_ns(l):
    """Theorem 6.3.1(3)."""
    a, b, L, Lm = l.fixes()
    l.intros()
    l.rw(has_lim_iff_approx(a * b, L * Lm))
    N = l.fix()
    l.intro()
    aN, bN = starseq(a, N), starseq(b, N)
    l.have(starseq(a * b, N) == aN * bN, by=[starseq.defn, rseq_mul.defn])
    l.have(is_st(aN, L), by=[has_lim_iff_approx(a, L), is_st.defn(aN, L)])
    l.have(is_st(bN, Lm), by=[has_lim_iff_approx(b, Lm), is_st.defn(bN, Lm)])
    l.auto(by=[is_st_mul(aN, bN, L, Lm), is_st.defn(aN * bN, L * Lm)])


# §5.10: the hypernaturals, nonnegative almost everywhere.
is_hypernat = define("is_hypernat", [N], U[Lambda(n, N[n] >= 0)])
hypernat_omega_int = prove(
    is_hypernat(omega_int),
    by=[
        unlimited_omega_int,
        unlimited_int.defn(omega_int),
        by_transfer(
            ForAll(N, Implies(hilt(star_of_int(IntVal(-1)), N), is_hypernat(N)))
        ),
    ],
)


@Theorem(ForAll([a, N], is_bounded_nonneg(a), is_hypernat(N), limited(starseq(a, N))))
def limited_of_is_bounded_nonneg(l):
    """Theorem 6.4.1, ⇒: a bounded sequence has limited extended terms."""
    a, N = l.fixes()
    l.intros()
    l.unfold(is_bounded_nonneg, at=0)
    B0, hB = l.obtain(0)
    l.unfold(limited)
    l.exists(B0 + 1)
    # Transfer the standard bound to the extended terms.
    bound = Implies(
        hB, ForAll(N, Implies(is_hypernat(N), within(starseq(a, N), B0 + 1)))
    )
    l.auto(by=[by_transfer(bound, by=[real.abs.defn])])


@Theorem(
    ForAll(
        [a, L, N],
        unlimited_int(N),
        approx(starseq(a, N), star_of(L)),
        is_subseq_cluster(a, L),
    )
)
def cluster_of_approx(l):
    """Theorem 6.6.1, ⇐: an extended term infinitely close to L makes L a
    cluster point. Past each m some extended term is within e of L, so by
    transfer some standard term is."""
    a, L, N = l.fixes()
    l.intros()
    l.unfold(is_subseq_cluster)
    e, m = l.fixes()
    l.intro()
    star_near = Exists(
        Z, And(hilt(star_of_int(m), Z), within(starseq(a, Z) - star_of(L), e))
    )
    l.have(star_near)
    with l:
        l.exists(N)
        l.auto(
            by=[
                unlimited_int.defn(N),
                approx.defn(starseq(a, N), star_of(L)),
                within_of_infinitesimal(starseq(a, N) - star_of(L), e),
            ]
        )
    std = transfer(star_near)
    l.have(std.thm.arg(1), by=[std])
    k0, _ = l.obtain(std.thm.arg(1))
    l.exists(k0)
    l.auto(by=[real.abs.defn])


@Theorem(ForAll(a, is_bounded_nonneg(a), Exists(L, is_subseq_cluster(a, L))))
def exists_cluster_of_is_bounded_nonneg_ns(l):
    """Theorem 6.6.2 (Bolzano–Weierstrass): the shadow of a_ω is a cluster point."""
    a = l.fix()
    l.intro()
    a_omega = starseq(a, omega_int)
    l.have(
        limited(a_omega),
        by=[limited_of_is_bounded_nonneg(a, omega_int), hypernat_omega_int],
    )
    l.exists(st(a_omega))
    l.auto(
        by=[
            is_st_st(a_omega),
            is_st.defn(a_omega, st(a_omega)),
            unlimited_omega_int,
            cluster_of_approx(a, st(a_omega), omega_int),
        ]
    )


# §6.5: Cauchy sequences. Binder names match `rseq.is_cauchy`.
m_, zN = Int("m"), Int("N")


def _cauchy_tail(a, r, z):
    """Past z, any two terms of a are within r of each other."""
    return ForAll([m_, k], m_ > z, k > z, real.abs(a[m_] - a[k]) < r)


@Theorem(ForAll([a, r], is_cauchy(a), r > 0, Exists(zN, _cauchy_tail(a, r, zN))))
def _cauchy_cutoff(l):
    """The cutoff of `is_cauchy` for a given tolerance."""
    _, r = l.fixes()
    l.intros()
    l.unfold(is_cauchy, at=0)
    l.specialize(0, r)
    l.auto()


def _star_cauchy_tail(a, r, Z):
    """Past Z, any two extended terms of a are within r of each other."""
    return ForAll(
        [M, N],
        Implies(And(hilt(Z, M), hilt(Z, N)), within(starseq(a, M) - starseq(a, N), r)),
    )


@Theorem(
    ForAll(
        [a, M, N],
        is_cauchy(a),
        unlimited_int(M),
        unlimited_int(N),
        approx(starseq(a, M), starseq(a, N)),
    )
)
def approx_of_is_cauchy(l):
    """Theorem 6.5.1, ⇒: the extended terms of a Cauchy sequence are
    infinitely close to each other."""
    a, M, N = l.fixes()
    l.intros()
    l.unfold(approx)
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    z0, _ = l.obtain(Exists(zN, _cauchy_tail(a, r, zN)), by=[_cauchy_cutoff(a, r)])
    tail = Implies(_cauchy_tail(a, r, z0), _star_cauchy_tail(a, r, star_of_int(z0)))
    l.auto(
        by=[
            unlimited_int.defn(M),
            unlimited_int.defn(N),
            by_transfer(tail, by=[real.abs.defn]),
        ]
    )


@Theorem(ForAll(a, is_cauchy(a), Exists(L, has_lim(a, L))))
def exists_has_lim_of_is_cauchy_ns(l):
    """Theorem 6.5.2 (Cauchy's criterion), ⇒: the limit is the shadow of a_ω.
    a_ω is limited because it lies within 1 of a standard term (as in the proof
    of Goldblatt's Theorem 5.8.1); every extended term is ≈ a_ω ≈ its shadow."""
    a = l.fix()
    l.intro()
    a_omega = starseq(a, omega_int)
    # Within 1 of a standard term past the cutoff for 1.
    z0, _ = l.obtain(
        Exists(zN, _cauchy_tail(a, RealVal(1), zN)), by=[_cauchy_cutoff(a, RealVal(1))]
    )
    near = Implies(
        _cauchy_tail(a, RealVal(1), z0),
        ForAll(
            N,
            Implies(
                hilt(star_of_int(z0), N),
                within(starseq(a, N) - star_of(a[z0 + 1]), RealVal(1)),
            ),
        ),
    )
    l.have(within(a_omega - star_of(a[z0 + 1]), RealVal(1)))
    with l:
        l.auto(
            by=[
                unlimited_omega_int,
                unlimited_int.defn(omega_int),
                by_transfer(near, by=[real.abs.defn]),
            ]
        )
    l.have(a_omega == (a_omega - star_of(a[z0 + 1])) + star_of(a[z0 + 1]), by=_ring)
    l.have(
        limited(a_omega),
        by=[
            limited.defn(a_omega - star_of(a[z0 + 1])),
            limited_star_of(a[z0 + 1]),
            limited_add(a_omega - star_of(a[z0 + 1]), star_of(a[z0 + 1])),
        ],
    )
    Lst = st(a_omega)
    l.exists(Lst)
    l.rw(has_lim_iff_approx(a, Lst))
    N1 = l.fix()
    l.intro()
    l.auto(
        by=[
            is_st_st(a_omega),
            is_st.defn(a_omega, Lst),
            unlimited_omega_int,
            approx_of_is_cauchy(a, N1, omega_int),
            approx_trans(starseq(a, N1), a_omega, star_of(Lst)),
        ]
    )
