"""Power series and the root test (Bak & Newman §2.2).

Theorem 2.8 is stated with lim sup |C_k|^(1/k). Instead of a k-th root
function, a real sequence r with r_k ≥ 0 and r_k^k = |C_k| for k ≥ 1 is
taken as a hypothesis (`is_root_seq`), and its lim sup is the relation
`contrib.analysis.limsup.has_limsup` into the extended reals. The root test
follows Isabelle's `root_test_convergence'` and `root_test_divergence`.
"""

from kdrag import Complex, Theorem, define
from kdrag.smt import (
    And,
    Consts,
    Exists,
    ForAll,
    Function,
    If,
    IntSort,
    IntVal,
    Ints,
    Lambda,
    Not,
    Or,
    RealVal,
    Reals,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq
from kdrag.theories.real.rseq import eventually
from kdrag.theories.real.extended import EReal
from kdrag.contrib.analysis.limsup import (
    above,
    eventually_lt_of_has_limsup,
    exists_of_eventually_of_frequently,
    frequently,
    frequently_gt_of_has_limsup,
    frequently_mono,
    has_limsup,
)
from kdrag.contrib.analysis.powerseries import (
    abs_pownat_le,
    pownat_mul,
    pownat_nonneg,
    pownat_one,
)
from kdrag.contrib.analysis.series import has_sum_geom, is_summable_of_eventually_abs_le
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    norm,
    norm_eq_of_mul_self,
    norm_mul,
    norm_nonneg,
    norm_pos,
    norm_sq,
    sub,
)
from kdrag.contrib.complex.cseries import (
    has_lim_zero_of_has_sum,
    has_sum as cseries_has_sum,
    is_summable,
    is_summable_of_norm,
)

c = Consts("c", cseq.CSeq)[0]
r = Consts("r", rseq.RSeq)[0]
z, w = Consts("z w", Complex)
k = Ints("k")[0]
m, x = Reals("m x")
one, zero = Complex.C(1, 0), Complex.C(0, 0)

cpow = Function("C.pow", Complex, IntSort(), Complex)
cpow = define("C.pow", [z, k], If(k <= 0, one, z * cpow(z, k - 1)))


@Theorem(ForAll([z, k], k >= 0, norm(cpow(z, k)) == real.pownat(norm(z), k)))
def norm_cpow(l):
    z, k = l.fixes()
    l.intro()
    l.induct(k, using=int_.induct_nat)
    # |z^0| = |1| = 1.
    l.auto(
        by=[
            cpow.defn(z, 0),
            real.pownat_zero(norm(z)),
            norm_eq_of_mul_self(one, 1),
            norm_sq.defn(one),
        ]
    )
    # |z^(j+1)| = |z| |z^j|.
    j = l.fix()
    l.intros()
    l.auto(
        by=[
            cpow.defn(z, j + 1),
            norm_mul(z, cpow(z, j)),
            real.pownat_succ(norm(z), j),
        ]
    )


b = Consts("b", rseq.RSeq)[0]

is_root_seq = define(
    "RSeq.is_root_seq",
    [r, b],
    ForAll(k, k >= 1, And(r[k] >= 0, real.pownat(r[k], k) == b[k])),
)


@Theorem(
    ForAll(
        [x, m, k],
        RealVal(0) <= x,
        x <= m,
        k >= 0,
        real.pownat(x, k) <= real.pownat(m, k),
    )
)
def pownat_le_pownat(l):
    x, m, k = l.fixes()
    l.intros()
    l.auto(
        by=[
            abs_pownat_le(x, m, k),
            pownat_nonneg(x, k),
            pownat_nonneg(m, k),
            real.abs.defn(x),
            real.abs.defn(m),
            real.abs.defn(real.pownat(x, k)),
            real.abs.defn(real.pownat(m, k)),
        ]
    )


@Theorem(
    ForAll(
        [c, r, m],
        is_root_seq(r, Lambda(k, norm(c[k]))),
        RealVal(0) <= m,
        m < 1,
        eventually(Lambda(k, r[k] < m)),
        is_summable(c),
    )
)
def root_test_convergence(l):
    """Eventually |c_k|^(1/k) < m < 1 makes the series absolutely convergent."""
    c, r, m = l.fixes()
    roots, nonneg, small, tail = l.intros()
    l.unfold(eventually, at=tail)
    cutoff, below = l.obtain(-1)
    sizes = Lambda(k, norm(c[k]))
    unfolded = is_root_seq.defn(r, sizes)
    roots = l.have(unfolded.thm.arg(1), by=[unfolded])
    # Past the cutoff (and from 1 on), |c_k| = r_k^k <= m^k.
    begin = If(cutoff >= 0, cutoff + 1, 1)
    l.have(ForAll(k, k >= begin, real.abs(sizes[k]) <= rseq.geom(m)[k]))
    with l:
        j = l.fix()
        l.intro()
        l.specialize(below, j)
        l.specialize(roots, j)
        l.auto(
            by=[
                pownat_le_pownat(r[j], m, j),
                rseq.geom.defn(m),
                norm_nonneg(c[j]),
                real.abs.defn(norm(c[j])),
            ]
        )
    # Compare with the geometric series.
    l.have(
        rseq.is_summable(rseq.geom(m)),
        by=[has_sum_geom(m), real.abs.defn(m), rseq.is_summable.defn(rseq.geom(m))],
    )
    l.have(
        rseq.is_summable(sizes),
        by=[is_summable_of_eventually_abs_le(sizes, rseq.geom(m), begin)],
    )
    l.auto(by=[is_summable_of_norm(c)])


@Theorem(eventually(Lambda(k, k >= 1)))
def _eventually_ge_one(l):
    l.unfold(eventually)
    l.exists(IntVal(0))
    l.auto()


@Theorem(
    ForAll(
        [c, r],
        is_root_seq(r, Lambda(k, norm(c[k]))),
        frequently(Lambda(k, r[k] >= 1)),
        Not(is_summable(c)),
    )
)
def root_test_divergence(l):
    """|c_k|^(1/k) >= 1 infinitely often keeps the terms away from 0."""
    c, r = l.fixes()
    _, often = l.intros()
    sizes = Lambda(k, norm(c[k]))
    unfolded = is_root_seq.defn(r, sizes)
    roots = l.have(unfolded.thm.arg(1), by=[unfolded])
    l.intro()
    # A convergent series has terms tending to 0, so eventually |c_k| < 1.
    total, sums = l.obtain(
        l.have(Exists(w, cseries_has_sum(c, w)), by=[is_summable.defn(c)])
    )
    l.have(cseq.has_lim(c, zero), by=[has_lim_zero_of_has_sum(c, total)])
    small = Lambda(k, And(cseq.near(c, zero, 1)[k], k >= 1))
    l.have(eventually(cseq.near(c, zero, 1)), by=[cseq.eventually_near(c, zero, 1)])
    l.have(eventually(Lambda(k, k >= 1)), by=[_eventually_ge_one])
    l.have(
        eventually(small),
        by=[rseq.eventually_and(cseq.near(c, zero, 1), Lambda(k, k >= 1))],
    )
    j, both = l.obtain(
        Exists(k, And(small[k], r[k] >= 1)),
        by=[exists_of_eventually_of_frequently(small, Lambda(k, r[k] >= 1))],
    )
    # There r_j >= 1 gives |c_j| = r_j^j >= 1.
    l.specialize(roots, j)
    l.auto(
        by=[
            pownat_le_pownat(1, r[j], j),
            pownat_one(j),
            sub.defn(c[j], zero),
        ]
    )


C = Consts("C", cseq.CSeq)[0]
L = Consts("L", EReal)[0]
d, x0 = Reals("d x0")


def terms(C, z):
    """The terms C_k z^k of the power series at z."""
    return Lambda(k, C[k] * cpow(z, k))


def sizes(C):
    """The moduli |C_k| of the coefficients."""
    return Lambda(k, norm(C[k]))


@Theorem(
    ForAll(
        [C, r, z],
        is_root_seq(r, sizes(C)),
        is_root_seq(Lambda(k, r[k] * norm(z)), sizes(terms(C, z))),
    )
)
def is_root_seq_terms(l):
    """r_k |z| is the k-th root of |C_k z^k|."""
    C, r, z = l.fixes()
    l.intro()
    unfolded = is_root_seq.defn(r, sizes(C))
    roots = l.have(unfolded.thm.arg(1), by=[unfolded])
    l.unfold(is_root_seq)
    j = l.fix()
    l.intro()
    l.specialize(roots, j)
    # (r_j |z|)^j = r_j^j |z|^j = |C_j| |z^j| = |C_j z^j|.
    l.auto(
        by=[
            pownat_mul(r[j], norm(z), j),
            norm_cpow(z, j),
            norm_mul(C[j], cpow(z, j)),
            norm_nonneg(z),
        ]
    )


@Theorem(
    ForAll(
        [x0, x],
        x0 >= 0,
        x >= 0,
        x0 * x < 1,
        Exists(d, And(d * (2 * (x + 1)) == 1 - x0 * x, d > 0)),
    )
)
def _exists_gap(l):
    """A positive step d with (x0 + d) x still below 1, when x >= 0."""
    x0, x = l.fixes()
    l.intros()
    l.exists((1 - x0 * x) / (2 * (x + 1)))
    l.auto()


@Theorem(
    ForAll(
        [C, r, z, x],
        is_root_seq(r, sizes(C)),
        has_limsup(r, EReal.Real(x)),
        norm(z) * x < 1,
        is_summable(terms(C, z)),
    )
)
def is_summable_of_norm_mul_limsup_lt_one(l):
    """Bak & Newman Theorem 2.8, parts 1 and 3: convergence for |z| < 1/L."""
    C, r, z, x = l.fixes()
    roots, limsup, inside = l.intros()
    s = norm(z)
    l.have(s >= 0, by=[norm_nonneg(z)])
    # Aim between max(x, 0) and 1/|z|: c = max(x, 0) + d with d (2(|z| + 1)) = 1 - max(x, 0) |z|.
    x0_val = If(x >= 0, x, RealVal(0))
    l.have(x0_val * s < 1, by=[])
    delta, spec = l.obtain(
        Exists(d, And(d * (2 * (s + 1)) == 1 - x0_val * s, d > 0)),
        by=[_exists_gap(x0_val, s)],
    )
    c = x0_val + delta
    l.have(c * s < 1, by=[])
    l.have(c >= 0, by=[])
    m = (c * s + 1) / 2
    scaled = Lambda(k, r[k] * s)
    # Eventually r_k < c, so r_k |z| <= c |z| < m < 1.
    l.have(
        eventually(Lambda(k, r[k] < c)),
        by=[eventually_lt_of_has_limsup(r, EReal.Real(x), c)],
    )
    l.have(ForAll(k, r[k] < c, scaled[k] < m))
    with l:
        l.fix()
        l.intro()
        l.auto()
    l.have(
        eventually(Lambda(k, scaled[k] < m)),
        by=[rseq.eventually_mono(Lambda(k, r[k] < c), Lambda(k, scaled[k] < m))],
    )
    l.auto(
        by=[
            is_root_seq_terms(C, r, z),
            root_test_convergence(terms(C, z), scaled, m),
        ]
    )


@Theorem(ForAll(x, x > 0, Exists(d, d * x == 1)))
def _exists_inv(l):
    x = l.fix()
    l.intro()
    l.exists(1 / x)
    l.auto()


@Theorem(
    ForAll(
        [C, r, z, L],
        is_root_seq(r, sizes(C)),
        has_limsup(r, L),
        z != zero,
        Or(L.is_Inf, And(L.is_Real, norm(z) * L.val > 1)),
        Not(is_summable(terms(C, z))),
    )
)
def not_summable_of_one_lt_norm_mul_limsup(l):
    """Bak & Newman Theorem 2.8, parts 2 and 3: divergence for |z| > 1/L."""
    C, r, z, L = l.fixes()
    roots, limsup, nonzero, outside = l.intros()
    s = norm(z)
    l.have(s > 0, by=[norm_pos(z)])
    # c = 1/|z| lies below L, so r_k > c, i.e. r_k |z| > 1, infinitely often.
    c, spec = l.obtain(Exists(d, d * s == 1), by=[_exists_inv(s)])
    l.have(above(L, c), by=[])
    scaled = Lambda(k, r[k] * s)
    l.have(frequently(Lambda(k, r[k] > c)), by=[frequently_gt_of_has_limsup(r, L, c)])
    l.have(ForAll(k, r[k] > c, scaled[k] >= 1))
    with l:
        l.fix()
        l.intro()
        l.auto()
    l.have(
        frequently(Lambda(k, scaled[k] >= 1)),
        by=[frequently_mono(Lambda(k, r[k] > c), Lambda(k, scaled[k] >= 1))],
    )
    l.auto(
        by=[
            is_root_seq_terms(C, r, z),
            root_test_divergence(terms(C, z), scaled),
        ]
    )
