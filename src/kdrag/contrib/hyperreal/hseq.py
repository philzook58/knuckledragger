"""
Convergence of sequences (Goldblatt ch. 6).

A real sequence `a : RSeq` extends to hyperinteger indices: for a hyperinteger
`N : Array(Int, Int)`, the extended term is `a*(N) = [a[N[n]]]` (Goldblatt
§3.13, Isabelle `starfun`). Convergence is the existing `rseq.has_lim`; the
nonstandard form is a theorem about it, not a second predicate.
"""

from kdrag import Theorem, define, define_const
from kdrag.smt import (
    And,
    ArraySort,
    Consts,
    Exists,
    ForAll,
    Implies,
    IntSort,
    Ints,
    Lambda,
    Real,
)
import kdrag.theories.real as real
from kdrag.theories.real.rseq import RSeq, eventually, has_lim

from .hyperreal import star_of
from .nsa import approx, infinitesimal, within, within_of_infinitesimal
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


def _tail(a, L, r, z):
    """Past z, the terms of a are within r of L."""
    return ForAll(k, k > z, real.abs(a[k] - L) < r)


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
    z0, _ = l.obtain(Exists(z, _tail(a, L, r, z)), by=[has_lim.defn(a, L)])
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
        has_lim(a, L) == ForAll(N, unlimited_int(N), approx(starseq(a, N), star_of(L))),
    )
)
def has_lim_iff_approx(l):
    """Theorem 6.1.1 (Isabelle `LIMSEQ_NSLIMSEQ_iff`)."""
    a, L = l.fixes()
    l.auto(by=[approx_of_has_lim(a, L), has_lim_of_approx(a, L)])
