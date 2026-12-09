"""Complex series and absolute convergence (Bak & Newman §1.4)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import And, Eq, Exists, ForAll, Lambda
from kdrag.contrib.analysis.finsum import finsum_sub
from kdrag.contrib.analysis.rseq import has_lim_shift
from kdrag.contrib.analysis.series import is_summable_of_eventually_abs_le
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import abs_im_le_norm, abs_re_le_norm, add, norm, sub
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
