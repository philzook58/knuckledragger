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
from kdrag.contrib.analysis.root import root, root_spec
from kdrag.contrib.analysis.series import (
    has_sum_geom,
    has_sum_shift,
    has_sum_smul,
    is_summable_of_eventually_abs_le,
)
from kdrag.theories.real.complex import mul_assoc, mul_comm, mul_one, mul_zero
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    mul,
    norm,
    norm_eq_of_mul_self,
    norm_mul,
    norm_nonneg,
    norm_pos,
    norm_sq,
    norm_sub_rev,
    sub,
)
from kdrag.contrib.complex.field import div_mul_cancel
from kdrag.contrib.complex.cseries import (
    has_sum_congr_nonneg as has_sum_congr_nonneg_c,
    has_sum_mul_left,
    has_sum_shift as has_sum_shift_c,
    norm_le_of_has_sum,
    has_lim_zero_of_has_sum,
    has_sum as cseries_has_sum,
    is_summable,
    is_summable_of_norm,
)

c = Consts("c", cseq.CSeq)[0]
r = Consts("r", rseq.RSeq)[0]
z, w, c0 = Consts("z w c0", Complex)
k, i = Ints("k i")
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


def roots(C):
    """The k-th roots |C_k|^(1/k) of the coefficient moduli."""
    return Lambda(k, root(norm(C[k]), k))


@Theorem(ForAll(C, is_root_seq(roots(C), Lambda(k, norm(C[k])))))
def is_root_seq_roots(l):
    """`roots(C)` discharges the `is_root_seq` hypothesis of Theorem 2.8."""
    C = l.fix()
    l.unfold(is_root_seq)
    j = l.fix()
    l.intro()
    l.auto(by=[root_spec(norm(C[j]), j), norm_nonneg(C[j])])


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


# Bak & Newman §2.3: the uniqueness theorem. The radius enters as absolute
# convergence of sum |C_k| rho^k for some rho > 0, and the points z_k are
# taken in the closed disc of radius rho.

D = Consts("D", cseq.CSeq)[0]
zs = Consts("zs", cseq.CSeq)[0]
rho, M1 = Reals("rho M1")


def majorant(C, rho):
    """The real series |C_k| rho^k."""
    return Lambda(k, norm(C[k]) * real.pownat(rho, k))


def shift(C):
    """The coefficients C_{k+1}."""
    return Lambda(k, C[k + 1])


_comm_assoc = ForAll([z, w, c0], w * (z * c0) == z * (w * c0)).by(mul.defn)


@Theorem(
    ForAll(
        [C, z, k],
        k >= 0,
        terms(C, z)[k + 1] == z * terms(shift(C), z)[k],
    )
)
def terms_succ(l):
    """C_{k+1} z^{k+1} = z (C_{k+1} z^k)."""
    C, z, j = l.fixes()
    l.intro()
    l.auto(by=[cpow.defn(z, j + 1), _comm_assoc(z, C[j + 1], cpow(z, j))])


@Theorem(ForAll([x, k], x != 0, real.pownat(x, k + 1) == x * real.pownat(x, k)))
def pownat_succ_of_ne_zero(l):
    """For nonzero x the successor rule also holds at negative exponents."""
    x, j = l.fixes()
    l.intro()
    l.auto(by=[real.pownat.defn(x, j + 1), real.pownat.defn(x, j)])


@Theorem(
    ForAll(
        [C, rho],
        rho > 0,
        rseq.is_summable(majorant(C, rho)),
        rseq.is_summable(majorant(shift(C), rho)),
    )
)
def is_summable_majorant_shift(l):
    """sum |C_(k+1)| rho^k is 1/rho times a tail of sum |C_k| rho^k."""
    C, rho = l.fixes()
    positive, summable = l.intros()
    full = majorant(C, rho)
    total, sums = l.obtain(
        l.have(Exists(m, rseq.has_sum(full, m)), by=[rseq.is_summable.defn(full)])
    )
    tail = Lambda(k, full[k + 1])
    l.have(rseq.has_sum(tail, total - full[0]), by=[has_sum_shift(full, total)])
    scaled = rseq.smul(1 / rho, tail)
    l.have(
        rseq.has_sum(scaled, (1 / rho) * (total - full[0])),
        by=[has_sum_smul(tail, 1 / rho, total - full[0])],
    )
    l.have(scaled == majorant(shift(C), rho))
    with l:
        l.ext()
        j = l.fix()
        l.auto(by=[rseq.smul.defn(1 / rho, tail), pownat_succ_of_ne_zero(rho, j)])
    l.auto(by=[rseq.is_summable.defn(majorant(shift(C), rho))])


@Theorem(
    ForAll(
        [D, z, w],
        cseries_has_sum(terms(D, z), w),
        cseries_has_sum(Lambda(k, z * terms(shift(D), z)[k]), w - D[0]),
    )
)
def has_sum_terms_shift(l):
    """sum D_k z^k = D_0 + z sum D_(k+1) z^k."""
    D, z, w = l.fixes()
    l.intro()
    full = terms(D, z)
    scaled = Lambda(k, z * terms(shift(D), z)[k])
    # Drop the first term, then factor z out of the rest.
    l.have(
        cseries_has_sum(Lambda(k, full[k + 1]), w - full[0]),
        by=[has_sum_shift_c(full, w)],
    )
    l.have(full[0] == D[0], by=[cpow.defn(z, 0), mul_one(D[0])])
    l.have(ForAll(k, k >= 0, Lambda(k, full[k + 1])[k] == scaled[k]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(by=[terms_succ(D, z, j)])
    l.auto(by=[has_sum_congr_nonneg_c(Lambda(k, full[k + 1]), scaled, w - D[0])])


@Theorem(
    ForAll(
        [D, z, rho, M1],
        rho > 0,
        norm(z) <= rho,
        cseries_has_sum(terms(D, z), zero),
        rseq.has_sum(majorant(shift(D), rho), M1),
        norm(D[0]) <= norm(z) * M1,
    )
)
def norm_first_coeff_le(l):
    """If the series vanishes at z, then |D_0| <= |z| sum |D_(k+1)| rho^k."""
    D, z, rho, M1 = l.fixes()
    positive, inside, sums, bounded = l.intros()
    rest = terms(shift(D), z)
    scaled = Lambda(k, z * rest[k])
    # 0 = D_0 + z (sum D_(k+1) z^k).
    l.have(cseries_has_sum(scaled, zero - D[0]), by=[has_sum_terms_shift(D, z, zero)])
    # |z D_(k+1) z^k| <= |z| |D_(k+1)| rho^k, a majorant summing to |z| M1.
    bound = rseq.smul(norm(z), majorant(shift(D), rho))
    l.have(ForAll(k, k >= 0, norm(scaled[k]) <= bound[k]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(
            by=[
                norm_mul(z, rest[j]),
                norm_mul(D[j + 1], cpow(z, j)),
                norm_cpow(z, j),
                pownat_le_pownat(norm(z), rho, j),
                norm_nonneg(z),
                norm_nonneg(D[j + 1]),
                rseq.smul.defn(norm(z), majorant(shift(D), rho)),
            ]
        )
    l.have(
        rseq.has_sum(bound, norm(z) * M1),
        by=[has_sum_smul(majorant(shift(D), rho), norm(z), M1)],
    )
    l.have(
        norm(zero - D[0]) <= norm(z) * M1,
        by=[norm_le_of_has_sum(scaled, zero - D[0], bound, norm(z) * M1)],
    )
    l.auto(by=[norm_sub_rev(zero, D[0]), sub.defn(D[0], zero)])


_mul_le_mul_left = ForAll([x, m, d], x >= 0, m <= d, x * m <= x * d).by()
_mul_lt_mul_right = ForAll([x, m, d], x < m, d > 0, x * d < m * d).by()


@Theorem(ForAll([x, m], x > 0, Exists(d, d * x == m)))
def _exists_div(l):
    x, m = l.fixes()
    l.intro()
    l.exists(m / x)
    l.auto()


def _vanishes_along(D, zs, rho):
    """The series vanishes at each nonzero z_i in the closed disc of radius rho.

    The point index i must differ from the summation index k bound in `terms`.
    """
    return ForAll(
        i,
        i >= 0,
        And(
            zs[i] != zero,
            norm(zs[i]) <= rho,
            cseries_has_sum(terms(D, zs[i]), zero),
        ),
    )


@Theorem(
    ForAll(
        [D, zs, rho],
        rho > 0,
        rseq.is_summable(majorant(D, rho)),
        cseq.has_lim(zs, zero),
        _vanishes_along(D, zs, rho),
        D[0] == zero,
    )
)
def first_coeff_eq_zero(l):
    """The constant term of a series vanishing along z_k -> 0 is 0."""
    D, zs, rho = l.fixes()
    positive, summable, tends, vanishes = l.intros()
    rest = majorant(shift(D), rho)
    l.have(rseq.is_summable(rest), by=[is_summable_majorant_shift(D, rho)])
    M, sums = l.obtain(
        l.have(Exists(m, rseq.has_sum(rest, m)), by=[rseq.is_summable.defn(rest)])
    )
    l.contra()
    # Choose e with e (|M| + 1) = |D_0| > 0 ...
    gap = norm(D[0])
    scale = real.abs(M) + 1
    l.have(gap > 0, by=[norm_pos(D[0])])
    l.have(scale > 0, by=[real.abs.defn(M)])
    e, spec = l.obtain(Exists(d, d * scale == gap), by=[_exists_div(scale, gap)])
    l.have(e > 0, by=[])
    # ... and an index k >= 0 with |z_k| < e.
    near = l.have(
        eventually(cseq.near(zs, zero, e)), by=[cseq.eventually_near(zs, zero, e)]
    )
    l.unfold(eventually, at=near)
    cutoff, close = l.obtain(-1)
    j = If(cutoff >= 0, cutoff + 1, IntVal(0))
    after = l.have(j > cutoff, by=[])
    nonneg = l.have(j >= 0, by=[])
    l.specialize(close, j, after)
    at_j = l.specialize(vanishes, j, nonneg)
    point = zs[j]
    l.have(norm(point) < e, by=[sub.defn(point, zero)])
    _, inside, zero_sum = l.andE(at_j)
    bound = norm_first_coeff_le(D, point, rho, M)
    l.have(gap <= norm(point) * M, by=[bound])
    # Then |D_0| <= |z_k| M <= |z_k| (|M| + 1) < e (|M| + 1) = |D_0|.
    l.have(M <= scale, by=[real.abs.defn(M)])
    l.have(
        norm(point) * M <= norm(point) * scale,
        by=[norm_nonneg(point), _mul_le_mul_left(norm(point), M, scale)],
    )
    l.have(
        norm(point) * scale < e * scale,
        by=[_mul_lt_mul_right(norm(point), e, scale)],
    )
    l.auto()


@Theorem(
    ForAll(
        [D, z],
        z != zero,
        D[0] == zero,
        cseries_has_sum(terms(D, z), zero),
        cseries_has_sum(terms(shift(D), z), zero),
    )
)
def has_sum_shift_eq_zero(l):
    """If D_0 = 0 and the series vanishes at z != 0, so does the shifted series."""
    D, z = l.fixes()
    l.intros()
    rest = terms(shift(D), z)
    scaled = Lambda(k, z * rest[k])
    l.have(cseries_has_sum(scaled, zero - D[0]), by=[has_sum_terms_shift(D, z, zero)])
    l.have(zero - D[0] == zero, by=[sub.defn(zero, D[0])])
    # Divide by z: (1/z) (z t) = t.
    inv = one / z
    l.have(
        cseries_has_sum(Lambda(k, inv * scaled[k]), inv * zero),
        by=[has_sum_mul_left(scaled, inv, zero)],
    )
    l.have(inv * zero == zero, by=[mul_zero(inv)])
    l.have(inv * z == one, by=[div_mul_cancel(one, z)])
    l.have(ForAll(k, k >= 0, Lambda(k, inv * scaled[k])[k] == rest[k]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(
            by=[mul_assoc(inv, z, rest[j]), mul_comm(one, rest[j]), mul_one(rest[j])]
        )
    l.auto(by=[has_sum_congr_nonneg_c(Lambda(k, inv * scaled[k]), rest, zero)])


nn = Ints("nn")[0]


def shift_by(C, nn):
    """The coefficients C_(k+n)."""
    return Lambda(k, C[k + nn])


def _invariant(C, zs, rho, nn):
    D = shift_by(C, nn)
    return And(rseq.is_summable(majorant(D, rho)), _vanishes_along(D, zs, rho))


@Theorem(
    ForAll(
        [C, zs, rho],
        rho > 0,
        cseq.has_lim(zs, zero),
        _invariant(C, zs, rho, 0),
        ForAll(nn, nn >= 0, _invariant(C, zs, rho, nn)),
    )
)
def _invariant_all(l):
    """Each step kills the leading coefficient and shifts the series."""
    C, zs, rho = l.fixes()
    positive, tends, base = l.intros()
    j = l.fix()
    l.intro()
    l.induct(j, using=int_.induct_nat)
    l.auto()
    n0 = l.fix()
    l.intros()
    D = shift_by(C, n0)
    l.have(shift(D) == shift_by(C, n0 + 1))
    with l:
        l.ext()
        l.fix()
        l.auto()
    l.have(D[0] == zero, by=[first_coeff_eq_zero(D, zs, rho)])
    l.have(
        rseq.is_summable(majorant(shift(D), rho)),
        by=[is_summable_majorant_shift(D, rho)],
    )
    l.have(_vanishes_along(shift(D), zs, rho))
    with l:
        p = l.fix()
        l.intro()
        l.auto(by=[has_sum_shift_eq_zero(D, zs[p])])
    l.auto()


@Theorem(
    ForAll(
        [C, zs, rho],
        rho > 0,
        rseq.is_summable(majorant(C, rho)),
        cseq.has_lim(zs, zero),
        _vanishes_along(C, zs, rho),
        ForAll(k, k >= 0, C[k] == zero),
    )
)
def eq_zero_of_vanishes_along(l):
    """Bak & Newman Theorem 2.12: a power series vanishing at nonzero points
    z_i -> 0 inside a disc of absolute convergence has all coefficients 0."""
    C, zs, rho = l.fixes()
    positive, summable, tends, vanishes = l.intros()
    l.have(shift_by(C, 0) == C)
    with l:
        l.ext()
        l.fix()
        l.auto()
    l.have(_invariant(C, zs, rho, 0), by=[])
    every = l.have(
        ForAll(nn, nn >= 0, _invariant(C, zs, rho, nn)),
        by=[_invariant_all(C, zs, rho)],
    )
    j = l.fix()
    nonneg = l.intro()
    l.specialize(every, j, nonneg)
    D = shift_by(C, j)
    l.auto(by=[first_coeff_eq_zero(D, zs, rho)])
