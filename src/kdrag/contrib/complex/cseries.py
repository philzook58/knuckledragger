"""Complex series and absolute convergence (Bak & Newman §1.4)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import And, Consts, Eq, Exists, ForAll, Lambda, Reals
from kdrag.contrib.analysis.finsum import finsum_sub
from kdrag.contrib.analysis.rseq import has_lim_shift
from kdrag.contrib.analysis.series import is_summable_of_eventually_abs_le
from kdrag.theories.real.complex import mul_zero
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    abs_im_le_norm,
    abs_re_le_norm,
    add,
    mul,
    norm,
    norm_add_le,
    norm_zero,
    sub,
)
import kdrag.theories.int as int_
from kdrag.tactics import choose_fun
import kdrag.theories.real as real
import kdrag.theories.real.rseq as rseq

from .cseq import a, b, n, w, y

zero = Complex.C(0, 0)
cumsum = define(
    "CSeq.cumsum",
    [a],
    Lambda(n, Complex.C(rseq.cumsum(cseq.re(a))[n], rseq.cumsum(cseq.im(a))[n])),
)
has_sum = define("CSeq.has_sum", [a, y], cseq.has_lim(cumsum(a), y))
is_summable = define("CSeq.is_summable", [a], Exists(y, has_sum(a, y)))


@Theorem(ForAll([a, n], cumsum(a)[n + 1] == cumsum(a)[n] + a[n]))
def cumsum_succ(l):
    a, n = l.fixes()
    l.auto(
        by=[
            cumsum.defn(a),
            rseq.cumsum_succ(cseq.re(a), n),
            rseq.cumsum_succ(cseq.im(a), n),
            add.defn(cumsum(a)[n], a[n]),
        ]
    )


@Theorem(ForAll(a, cumsum(a)[0] == zero))
def cumsum_zero(l):
    a = l.fix()
    l.unfold(cumsum)
    l.auto(by=[rseq.cumsum.defn(cseq.re(a)), rseq.cumsum.defn(cseq.im(a))])


@Theorem(
    ForAll(
        [a, y],
        Eq(
            has_sum(a, y),
            And(rseq.has_sum(cseq.re(a), y.re), rseq.has_sum(cseq.im(a), y.im)),
        ),
    )
)
def has_sum_iff_re_im(l):
    a, y = l.fixes()
    l.unfold(has_sum, rseq.has_sum)
    l.rw(cseq.has_lim_iff_re_im(cumsum(a), y))
    l.unfold(cumsum)
    l.auto()


@Theorem(ForAll(a, Eq(is_summable(a), cseq.is_cauchy(cumsum(a)))))
def is_summable_iff_cauchy(l):
    a = l.fix()
    l.unfold(is_summable).unfold(has_sum)
    l.auto(by=[cseq.is_cauchy_iff_exists_has_lim(cumsum(a))])


@Theorem(ForAll(a, rseq.is_summable(Lambda(n, norm(a[n]))), is_summable(a)))
def is_summable_of_norm(l):
    """Absolute convergence implies convergence."""
    a = l.fix()
    l.intro()
    magnitudes = Lambda(n, norm(a[n]))
    limits = []
    for part, bound in ((cseq.re, abs_re_le_norm), (cseq.im, abs_im_le_norm)):
        coordinate = part(a)
        l.have(ForAll(n, n >= 0, real.abs(coordinate[n]) <= magnitudes[n]))
        with l:
            j = l.fix()
            l.intro()
            l.auto(by=[bound(a[j])])
        converges = l.have(
            rseq.is_summable(coordinate),
            by=[is_summable_of_eventually_abs_le(coordinate, magnitudes, 0)],
        )
        l.unfold(rseq.is_summable, at=converges)
        limit, _ = l.obtain(-1)
        limits.append(limit)
    z = Complex.C(*limits)
    l.unfold(is_summable)
    l.exists(z)
    l.auto(by=[has_sum_iff_re_im(a, z)])


@Theorem(
    ForAll([rseq.a, real.x], rseq.has_sum(rseq.a, real.x), rseq.has_lim(rseq.a, 0))
)
def _real_terms_tend_to_zero(l):
    a, total = l.fixes()
    l.unfold(rseq.has_sum)
    l.intro()
    partial = rseq.cumsum(a)
    shifted = rseq.shift(partial, -1)
    l.have(rseq.has_lim(shifted, total), by=[has_lim_shift(partial, total, -1)])
    l.have(
        shifted - partial == rseq.diff(partial),
        by=[
            rseq.diff.defn(partial),
            rseq.shift.defn(partial, -1),
            rseq.sub.defn(shifted, partial),
        ],
    )
    l.auto(by=[rseq.diff_cumsum(a), rseq.has_lim_sub(shifted, partial, total, total)])


@Theorem(ForAll([a, y], has_sum(a, y), cseq.has_lim(a, zero)))
def has_lim_zero_of_has_sum(l):
    a, y = l.fixes()
    l.intro()
    l.auto(
        by=[
            has_sum_iff_re_im(a, y),
            _real_terms_tend_to_zero(cseq.re(a), y.re),
            _real_terms_tend_to_zero(cseq.im(a), y.im),
            cseq.has_lim_iff_re_im(a, zero),
        ]
    )


@Theorem(
    ForAll(
        [a, b, y, w],
        has_sum(a, y),
        has_sum(b, w),
        has_sum(Lambda(n, a[n] + b[n]), y + w),
    )
)
def has_sum_add(l):
    a, b, y, w = l.fixes()
    left, right = l.intros()
    l.rw(has_sum_iff_re_im(a, y), at=left)
    l.rw(has_sum_iff_re_im(b, w), at=right)
    l.unfold(rseq.has_sum, at=0)
    l.unfold(rseq.has_sum, at=1)
    terms = Lambda(n, a[n] + b[n])
    l.rw(has_sum_iff_re_im(terms, y + w))
    l.unfold(rseq.has_sum)
    l.split()
    for part, a_value, b_value in ((cseq.re, y.re, w.re), (cseq.im, y.im, w.im)):
        with l:
            left, right = part(a), part(b)
            l.have(part(terms) == left + right)
            with l:
                l.ext()
                j = l.fix()
                l.auto(by=[add.defn(a[j], b[j]), rseq.add.defn(left, right)])
            first, second = rseq.cumsum(left), rseq.cumsum(right)
            l.have(rseq.cumsum(part(terms)) == first + second)
            with l:
                l.ext()
                j = l.fix()
                l.auto(
                    by=[rseq.cumsum_add(left, right, j), rseq.add.defn(first, second)]
                )
            l.auto(
                by=[rseq.has_lim_add(first, second, a_value, b_value), add.defn(y, w)]
            )


@Theorem(
    ForAll(
        [a, b, y, w],
        has_sum(a, y),
        has_sum(b, w),
        has_sum(Lambda(n, a[n] - b[n]), y - w),
    )
)
def has_sum_sub(l):
    a, b, y, w = l.fixes()
    left, right = l.intros()
    l.rw(has_sum_iff_re_im(a, y), at=left)
    l.rw(has_sum_iff_re_im(b, w), at=right)
    l.unfold(rseq.has_sum, at=0)
    l.unfold(rseq.has_sum, at=1)
    terms = Lambda(n, a[n] - b[n])
    l.rw(has_sum_iff_re_im(terms, y - w))
    l.unfold(rseq.has_sum)
    l.split()
    for part, a_value, b_value in ((cseq.re, y.re, w.re), (cseq.im, y.im, w.im)):
        with l:
            left, right = part(a), part(b)
            l.have(part(terms) == left - right)
            with l:
                l.ext()
                j = l.fix()
                l.auto(by=[sub.defn(a[j], b[j]), rseq.sub.defn(left, right)])
            first, second = rseq.cumsum(left), rseq.cumsum(right)
            l.have(rseq.cumsum(part(terms)) == first - second)
            with l:
                l.ext()
                j = l.fix()
                l.auto(
                    by=[
                        finsum_sub(left, right, j),
                        rseq.sub.defn(first, second),
                        rseq.finsum.defn(left - right, j),
                        rseq.finsum.defn(left, j),
                        rseq.finsum.defn(right, j),
                    ]
                )
            l.auto(
                by=[rseq.has_lim_sub(first, second, a_value, b_value), sub.defn(y, w)]
            )


u, v, q = Consts("u v q", Complex)
B = Reals("B")[0]
bb = Consts("bb", rseq.RSeq)[0]

# Ring identities for partial sums, proved on coordinates.
_add_sub_add = ForAll([u, v, q], (u - q) + v == (u + v) - q).by(add.defn, sub.defn)
_zero_add_sub = ForAll(u, (zero + u) - u == zero).by(add.defn, sub.defn)
_mul_add = ForAll([u, v, q], q * u + q * v == q * (u + v)).by(add.defn, mul.defn)


@Theorem(
    ForAll(
        [a, b],
        ForAll(n, n >= 0, a[n] == b[n]),
        ForAll(n, n >= 0, cumsum(a)[n] == cumsum(b)[n]),
    )
)
def cumsum_congr_nonneg(l):
    a, b = l.fixes()
    agree = l.intro()
    k = l.fix()
    l.intro()
    l.induct(k, using=int_.induct_nat)
    l.auto(by=[cumsum_zero(a), cumsum_zero(b)])
    j = l.fix()
    l.intros()
    l.specialize(agree, j)
    l.auto(by=[cumsum_succ(a, j), cumsum_succ(b, j)])


@Theorem(
    ForAll(
        [a, b, y],
        has_sum(a, y),
        ForAll(n, n >= 0, a[n] == b[n]),
        has_sum(b, y),
    )
)
def has_sum_congr_nonneg(l):
    a, b, y = l.fixes()
    l.intros()
    l.unfold(has_sum)
    l.auto(
        by=[
            has_sum.defn(a, y),
            cumsum_congr_nonneg(a, b),
            cseq.has_lim_congr_nonneg(cumsum(a), cumsum(b), y),
        ]
    )


@Theorem(
    ForAll(
        [a, n],
        n >= 0,
        cumsum(Lambda(n, a[n + 1]))[n] == cumsum(a)[n + 1] - a[0],
    )
)
def cumsum_shift(l):
    a, k = l.fixes()
    l.intro()
    later = Lambda(n, a[n + 1])
    l.induct(k, using=int_.induct_nat)
    l.auto(
        by=[cumsum_zero(later), cumsum_succ(a, 0), cumsum_zero(a), _zero_add_sub(a[0])]
    )
    j = l.fix()
    l.intros()
    l.auto(
        by=[
            cumsum_succ(later, j),
            cumsum_succ(a, j + 1),
            _add_sub_add(cumsum(a)[j + 1], a[j + 1], a[0]),
        ]
    )


@Theorem(ForAll([a, y], has_sum(a, y), has_sum(Lambda(n, a[n + 1]), y - a[0])))
def has_sum_shift(l):
    """Dropping the first term subtracts it from the sum."""
    a, y = l.fixes()
    sums = l.intro()
    l.unfold(has_sum)
    l.unfold(has_sum, at=sums)
    later = Lambda(n, cumsum(a)[n + 1])
    shifted = Lambda(n, later[n] - Lambda(n, a[0])[n])
    l.have(cseq.has_lim(later, y), by=[cseq.has_lim_succ(cumsum(a), y)])
    l.have(
        cseq.has_lim(shifted, y - a[0]),
        by=[
            cseq.has_lim_const(a[0]),
            cseq.has_lim_sub(later, Lambda(n, a[0]), y, a[0]),
        ],
    )
    target = cumsum(Lambda(n, a[n + 1]))
    l.have(ForAll(n, n >= 0, shifted[n] == target[n]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(by=[cumsum_shift(a, j)])
    l.auto(by=[cseq.has_lim_congr_nonneg(shifted, target, y - a[0])])


@Theorem(
    ForAll(
        [a, q, n],
        n >= 0,
        cumsum(Lambda(n, q * a[n]))[n] == q * cumsum(a)[n],
    )
)
def cumsum_mul_left(l):
    a, q, k = l.fixes()
    l.intro()
    scaled = Lambda(n, q * a[n])
    l.induct(k, using=int_.induct_nat)
    l.auto(by=[cumsum_zero(scaled), cumsum_zero(a), mul_zero(q)])
    j = l.fix()
    l.intros()
    l.auto(
        by=[
            cumsum_succ(scaled, j),
            cumsum_succ(a, j),
            _mul_add(cumsum(a)[j], a[j], q),
        ]
    )


@Theorem(ForAll([a, q, y], has_sum(a, y), has_sum(Lambda(n, q * a[n]), q * y)))
def has_sum_mul_left(l):
    a, q, y = l.fixes()
    sums = l.intro()
    l.unfold(has_sum)
    l.unfold(has_sum, at=sums)
    scaled = Lambda(n, Lambda(n, q)[n] * cumsum(a)[n])
    l.have(
        cseq.has_lim(scaled, q * y),
        by=[
            cseq.has_lim_const(q),
            cseq.has_lim_mul(Lambda(n, q), cumsum(a), q, y),
        ],
    )
    target = cumsum(Lambda(n, q * a[n]))
    l.have(ForAll(n, n >= 0, scaled[n] == target[n]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(by=[cumsum_mul_left(a, q, j)])
    l.auto(by=[cseq.has_lim_congr_nonneg(scaled, target, q * y)])


@Theorem(
    ForAll(
        [a, bb, n],
        ForAll(n, n >= 0, norm(a[n]) <= bb[n]),
        n >= 0,
        norm(cumsum(a)[n]) <= rseq.cumsum(bb)[n],
    )
)
def norm_cumsum_le(l):
    """The finite triangle inequality."""
    a, bb, k = l.fixes()
    bound = l.intro()
    l.intro()
    l.induct(k, using=int_.induct_nat)
    l.auto(by=[cumsum_zero(a), rseq.cumsum.defn(bb), norm_zero])
    j = l.fix()
    l.intros()
    l.specialize(bound, j)
    l.auto(
        by=[
            cumsum_succ(a, j),
            rseq.cumsum_succ(bb, j),
            norm_add_le(cumsum(a)[j], a[j]),
        ]
    )


@Theorem(
    ForAll(
        [a, y, bb, B],
        has_sum(a, y),
        ForAll(n, n >= 0, norm(a[n]) <= bb[n]),
        rseq.has_sum(bb, B),
        norm(y) <= B,
    )
)
def norm_le_of_has_sum(l):
    """A summable majorant bounds the modulus of the sum."""
    a, y, bb, B = l.fixes()
    sums, bound, majorant = l.intros()
    sizes = Lambda(n, norm(cumsum(a)[n]))
    l.have(cseq.has_lim(cumsum(a), y), by=[has_sum.defn(a, y)])
    l.have(rseq.has_lim(sizes, norm(y)), by=[cseq.has_lim_norm(cumsum(a), y)])
    l.have(rseq.has_lim(rseq.cumsum(bb), B), by=[rseq.has_sum.defn(bb, B)])
    l.have(ForAll(n, n >= 0, sizes[n] <= rseq.cumsum(bb)[n]))
    with l:
        j = l.fix()
        l.intro()
        l.auto(by=[norm_cumsum_le(a, bb, j)])
    l.auto(by=[rseq.le_of_has_lim_of_has_lim(sizes, rseq.cumsum(bb), norm(y), B)])


@Theorem(ForAll([a, y, w], has_sum(a, y), has_sum(a, w), y == w))
def has_sum_unique(l):
    a, y, w = l.fixes()
    first, second = l.intros()
    l.rw(has_sum_iff_re_im(a, y), at=first)
    l.rw(has_sum_iff_re_im(a, w), at=second)
    re_sums, im_sums = rseq.cumsum(cseq.re(a)), rseq.cumsum(cseq.im(a))
    # Real limits are unique in each coordinate.
    l.auto(
        by=[
            rseq.has_sum.defn(cseq.re(a), y.re),
            rseq.has_sum.defn(cseq.re(a), w.re),
            rseq.has_sum.defn(cseq.im(a), y.im),
            rseq.has_sum.defn(cseq.im(a), w.im),
            rseq.lim_unique(re_sums, y.re, w.re),
            rseq.lim_unique(im_sums, y.im, w.im),
        ]
    )


(_tsum,), _tsum_spec = choose_fun([a], Exists(y, has_sum(a, y)))
tsum = define("CSeq.tsum", [a], _tsum(a))


@Theorem(ForAll(a, is_summable(a), has_sum(a, tsum(a))))
def has_sum_tsum(l):
    """A summable series sums to its `tsum`."""
    a = l.fix()
    l.intro()
    l.auto(by=[is_summable.defn(a), _tsum_spec(a), tsum.defn(a)])


@Theorem(ForAll([a, y], has_sum(a, y), tsum(a) == y))
def tsum_eq(l):
    a, y = l.fixes()
    l.intro()
    l.auto(
        by=[
            is_summable.defn(a),
            has_sum_tsum(a),
            has_sum_unique(a, tsum(a), y),
        ]
    )
