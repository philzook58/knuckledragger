"""The Bolzano–Weierstrass and Heine–Borel theorems for the complex plane."""

from kdrag import Complex, Theorem, define
from kdrag.smt import (
    And,
    Const,
    Eq,
    Exists,
    ForAll,
    If,
    Ints,
    Lambda,
    Not,
    Reals,
    ToInt,
    ToReal,
)
from kdrag.tactics import choose_fun
from kdrag.contrib.analysis.cauchy import (
    is_bounded_nonneg_of_is_cauchy,
    is_cauchy_of_has_lim,
)
from kdrag.contrib.analysis.subsequence import (
    bolzano_weierstrass as real_bolzano_weierstrass,
    has_lim_subseq as real_has_lim_subseq,
    is_bounded_nonneg as real_is_bounded_nonneg,
    is_subseq_index,
    le_subseq_index,
)
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    abs_im_le_norm,
    abs_re_le_norm,
    norm,
    norm_le_abs_re_add_abs_im,
    sub,
)
from kdrag.contrib.complex.topology import (
    A,
    ball,
    dist,
    dist_comm,
    is_bounded,
    is_closed,
    is_closed_iff_seq_limits,
    x,
    y,
    zero,
)
import kdrag.theories.int as int_
import kdrag.theories.real.rseq as rseq

from .cseq import a, n

idx = rseq.F
inner = Const("inner", idx.sort())
i, j, gap = Ints("i j gap")
B = Reals("B")[0]


def subseq(a, idx):
    return Lambda(n, a[idx[n]])


def _in_set(A, a):
    return ForAll(n, n >= 0, A[a[n]])


def _bounded(a, B):
    return ForAll(n, n >= 0, norm(a[n]) <= B)


@Theorem(
    ForAll(
        [idx, i, gap], is_subseq_index(idx), i >= 0, gap >= 0, idx[i] <= idx[i + gap]
    )
)
def _subseq_index_le_add(l):
    idx, i, gap = l.fixes()
    l.intros()
    l.induct(gap, using=int_.induct_nat)
    l.auto()
    l.fix()
    l.intros()
    l.auto(by=[is_subseq_index.defn(idx)])


@Theorem(ForAll([idx, i, j], is_subseq_index(idx), i >= 0, i < j, idx[i] < idx[j]))
def _subseq_index_lt(l):
    idx, i, j = l.fixes()
    l.intros()
    l.have(idx[i + 1] <= idx[j], by=[_subseq_index_le_add(idx, i + 1, j - (i + 1))])
    l.auto(by=[is_subseq_index.defn(idx)])


@Theorem(
    ForAll(
        [inner, idx],
        is_subseq_index(inner),
        is_subseq_index(idx),
        is_subseq_index(Lambda(n, inner[idx[n]])),
    )
)
def _subseq_index_comp(l):
    inner, idx = l.fixes()
    l.intros()
    l.unfold(is_subseq_index)
    l.split()
    with l:
        l.have(idx[0] >= 0, by=[le_subseq_index(idx, 0)])
        l.auto(by=[le_subseq_index(inner, idx[0])])
    with l:
        n = l.fix()
        l.intro()
        l.have(idx[n] >= 0, by=[le_subseq_index(idx, n)])
        l.have(idx[n] < idx[n + 1], by=[is_subseq_index.defn(idx)])
        # The strictly increasing first index map preserves the second map's order.
        l.auto(by=[_subseq_index_lt(inner, idx[n], idx[n + 1])])


@Theorem(
    ForAll(
        [a, idx, x],
        is_subseq_index(idx),
        cseq.has_lim(a, x),
        cseq.has_lim(subseq(a, idx), x),
    )
)
def has_lim_subseq(l):
    a, idx, x = l.fixes()
    l.intros()
    sequence = subseq(a, idx)
    for part in (cseq.re, cseq.im):
        l.have(
            part(sequence) == rseq.dommap(idx, part(a)),
            by=[rseq.dommap.defn(idx, part(a))],
        )
    l.auto(
        by=[
            cseq.has_lim_iff_re_im(a, x),
            cseq.has_lim_iff_re_im(sequence, x),
            real_has_lim_subseq(cseq.re(a), idx, x.re),
            real_has_lim_subseq(cseq.im(a), idx, x.im),
        ]
    )


@Theorem(ForAll([a, x, y], cseq.has_lim(a, x), cseq.has_lim(a, y), x == y))
def lim_unique(l):
    a, x, y = l.fixes()
    l.intros()
    l.auto(
        by=[
            cseq.has_lim_iff_re_im(a, x),
            cseq.has_lim_iff_re_im(a, y),
            rseq.lim_unique(cseq.re(a), x.re, y.re),
            rseq.lim_unique(cseq.im(a), x.im, y.im),
        ]
    )


@Theorem(
    ForAll(
        [a, B],
        _bounded(a, B),
        Exists([idx, x], And(is_subseq_index(idx), cseq.has_lim(subseq(a, idx), x))),
    )
)
def bolzano_weierstrass(l):
    """Extract a real-coordinate subsequence, then an imaginary-coordinate subsequence."""
    a, B = l.fixes()
    bounded = l.intro()
    real_bounded = l.have(real_is_bounded_nonneg(cseq.re(a)))
    with l:
        l.unfold(real_is_bounded_nonneg)
        l.exists(B)
        j = l.fix()
        l.intro()
        l.specialize(bounded, j)
        l.auto(by=[abs_re_le_norm(a[j])])
    (first, real_limit), first_witness = l.obtain(
        l.specialize(real_bolzano_weierstrass, cseq.re(a), real_bounded)
    )
    l.andE(first_witness)
    first_subseq = subseq(a, first)
    imag = cseq.im(first_subseq)
    imag_bounded = l.have(real_is_bounded_nonneg(imag))
    with l:
        l.unfold(real_is_bounded_nonneg)
        l.exists(B)
        j = l.fix()
        l.intro()
        l.have(first[j] >= 0, by=[le_subseq_index(first, j)])
        l.specialize(bounded, first[j])
        l.auto(by=[abs_im_le_norm(a[first[j]])])
    (second, imag_limit), second_witness = l.obtain(
        l.specialize(real_bolzano_weierstrass, imag, imag_bounded)
    )
    l.andE(second_witness)
    composed = Lambda(n, first[second[n]])
    both = subseq(a, composed)
    real_part = rseq.dommap(second, rseq.dommap(first, cseq.re(a)))
    imag_part = rseq.dommap(second, imag)
    l.have(
        cseq.re(both) == real_part,
        by=[
            rseq.dommap.defn(first, cseq.re(a)),
            rseq.dommap.defn(second, rseq.dommap(first, cseq.re(a))),
        ],
    )
    l.have(cseq.im(both) == imag_part, by=[rseq.dommap.defn(second, imag)])
    l.exists(composed, Complex.C(real_limit, imag_limit))
    l.auto(
        by=[
            _subseq_index_comp(first, second),
            cseq.has_lim_iff_re_im(both, Complex.C(real_limit, imag_limit)),
            real_has_lim_subseq(rseq.dommap(first, cseq.re(a)), second, real_limit),
        ]
    )


is_compact = define(
    "CSet.is_compact",
    [A],
    ForAll(
        a,
        _in_set(A, a),
        Exists(
            [idx, x], And(is_subseq_index(idx), cseq.has_lim(subseq(a, idx), x), A[x])
        ),
    ),
)


@Theorem(ForAll(A, is_closed(A), is_bounded(A), is_compact(A)))
def is_compact_of_is_closed_of_is_bounded(l):
    A = l.fix()
    l.unfold(is_bounded, is_compact)
    closed, bounded = l.intros()
    B, bounds = l.obtain(bounded)
    l.andE(bounds)
    a = l.fix()
    in_set = l.intro()
    bounded_sequence = l.have(_bounded(a, B))
    with l:
        j = l.fix()
        l.intro()
        l.specialize(in_set, j)
        l.have(a[j] - zero == a[j], by=[sub.defn(a[j], zero)])
        l.auto(
            by=[
                ball.defn(zero, B),
                dist.defn(zero, a[j]),
                dist.defn(a[j], zero),
                dist_comm(zero, a[j]),
            ]
        )
    (idx, limit), witness = l.obtain(
        l.specialize(bolzano_weierstrass, a, B, bounded_sequence)
    )
    l.andE(witness)
    sequence = subseq(a, idx)
    l.have(_in_set(A, sequence))
    with l:
        j = l.fix()
        l.intro()
        l.have(idx[j] >= 0, by=[le_subseq_index(idx, j)])
        l.specialize(in_set, idx[j])
        l.auto()
    l.exists(idx, limit)
    l.rw(is_closed_iff_seq_limits(A), at=closed)
    l.specialize(0, sequence, limit)
    l.auto()


@Theorem(ForAll(A, is_compact(A), is_closed(A)))
def is_closed_of_is_compact(l):
    A = l.fix()
    l.unfold(is_compact)
    compact = l.intro()
    l.rw(is_closed_iff_seq_limits(A))
    a, x = l.fixes()
    in_set, _ = l.intros()
    (idx, limit), witness = l.obtain(l.specialize(compact, a, in_set))
    l.andE(witness)
    sequence = subseq(a, idx)
    l.have(cseq.has_lim(sequence, x), by=[has_lim_subseq(a, idx, x)])
    l.auto(by=[lim_unique(sequence, x, limit)])


@Theorem(ForAll([a, x], cseq.has_lim(a, x), Exists(B, _bounded(a, B))))
def exists_bound_of_has_lim(l):
    a, x = l.fixes()
    l.intro()
    bounds = []
    for part, limit in ((cseq.re, x.re), (cseq.im, x.im)):
        sequence = part(a)
        bounded = l.have(
            real_is_bounded_nonneg(sequence),
            by=[
                cseq.has_lim_iff_re_im(a, x),
                is_cauchy_of_has_lim(sequence, limit),
                is_bounded_nonneg_of_is_cauchy(sequence),
            ],
        )
        l.unfold(real_is_bounded_nonneg, at=bounded)
        bound, estimate = l.obtain(-1)
        bounds.append((bound, estimate))
    (re_bound, re_estimate), (im_bound, im_estimate) = bounds
    l.exists(re_bound + im_bound)
    j = l.fix()
    l.intro()
    l.specialize(re_estimate, j)
    l.specialize(im_estimate, j)
    l.auto(by=[norm_le_abs_re_add_abs_im(a[j])])


def _far(A, n, x):
    return And(A[x], dist(zero, x) >= ToReal(n) + 1)


(_choose_far,), _choose_far_spec = choose_fun([A, n], Exists(x, _far(A, n, x)))


@Theorem(ForAll(A, Not(is_bounded(A)), Exists(a, ForAll(n, n >= 0, _far(A, n, a[n])))))
def _exists_unbounded_sequence(l):
    A = l.fix()
    l.unfold(is_bounded)
    l.intro()
    seq = Lambda(n, _choose_far(A, n))
    l.exists(seq)
    j = l.fix()
    l.intro()
    l.have(Exists(x, _far(A, j, x)))
    with l:
        l.contra()
        radius = ToReal(j) + 1
        l.have(Exists(B, B > 0, A <= ball(zero, B)))
        with l:
            l.exists(radius)
            l.split()
            l.auto()
            l.have(ForAll(x, A[x], ball(zero, radius)[x]))
            with l:
                l.fix()
                l.intro()
                l.auto(by=[ball.defn(zero, radius)])
            l.auto()
        l.auto()
    l.auto(by=[_choose_far_spec(A, j)])


@Theorem(ForAll(A, is_compact(A), is_bounded(A)))
def is_bounded_of_is_compact(l):
    A = l.fix()
    l.unfold(is_compact)
    compact = l.intro()
    l.contra()
    seq, far = l.obtain(
        Exists(a, ForAll(n, n >= 0, _far(A, n, a[n]))),
        by=[_exists_unbounded_sequence(A)],
    )
    in_set = l.have(_in_set(A, seq), by=[])
    (idx, limit), witness = l.obtain(l.specialize(compact, seq, in_set))
    l.andE(witness)
    sequence = subseq(seq, idx)
    bound, estimates = l.obtain(
        Exists(B, _bounded(sequence, B)), by=[exists_bound_of_has_lim(sequence, limit)]
    )
    j = If(bound < 0, 0, ToInt(bound) + 1)
    l.have(idx[j] >= j, by=[le_subseq_index(idx, j)])
    l.specialize(far, idx[j])
    l.specialize(estimates, j)
    l.have(seq[idx[j]] - zero == seq[idx[j]], by=[sub.defn(seq[idx[j]], zero)])
    l.auto(by=[dist_comm(zero, seq[idx[j]]), dist.defn(seq[idx[j]], zero)])


@Theorem(ForAll(A, Eq(is_compact(A), And(is_closed(A), is_bounded(A)))))
def is_compact_iff_is_closed_and_bounded(l):
    A = l.fix()
    l.auto(
        by=[
            is_closed_of_is_compact(A),
            is_bounded_of_is_compact(A),
            is_compact_of_is_closed_of_is_bounded(A),
        ]
    )
