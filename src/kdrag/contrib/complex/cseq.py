"""Limits of complex sequences, reduced to their real and imaginary parts.

Bak & Newman §1.4 defines convergence with the modulus. `has_lim_iff_re_im`
turns that into convergence of the two real coordinate sequences, so the
limit algebra of `kdrag.contrib.analysis.rseq` carries over.
"""

from kdrag import Complex, Theorem, complex_div as div, define
from kdrag.smt import (
    And,
    ArraySort,
    Consts,
    Eq,
    Exists,
    ForAll,
    If,
    IntSort,
    Ints,
    Lambda,
    Reals,
)
from kdrag.theories.real.rseq import eventually, eventually_and, eventually_mono
import kdrag.theories.real.rseq as rseq
import kdrag.contrib.analysis.rseq as arseq
from kdrag.contrib.analysis.cauchy import (
    exists_cauchy_cutoff,
    is_cauchy_iff_exists_has_lim as real_cauchy_criterion,
    is_cauchy_of_has_lim as real_cauchy_of_has_lim,
)
from kdrag.contrib.complex.basic import (
    abs_im_le_norm,
    abs_re_le_norm,
    mul,
    norm,
    norm_le_abs_re_add_abs_im,
    sub,
)

CSeq = ArraySort(IntSort(), Complex)
a, b = Consts("a b", CSeq)
y, w = Consts("y w", Complex)
n, m, cutoff = Ints("n m cutoff")
eps = Reals("eps")[0]


def re(a):
    """The real sequence of real parts."""
    return Lambda([n], a[n].re)


def im(a):
    """The real sequence of imaginary parts."""
    return Lambda([n], a[n].im)


def near(a, y, eps):
    """The index predicate `|a[n] - y| < eps`."""
    return Lambda([n], norm(a[n] - y) < eps)


has_lim = define(
    "CSeq.has_lim", [a, y], ForAll([eps], eps > 0, eventually(near(a, y, eps)))
)


@Theorem(ForAll([a, y, eps], has_lim(a, y), eps > 0, eventually(near(a, y, eps))))
def eventually_near(l):
    a, y, eps = l.fixes()
    l.rw(has_lim.defn(a, y))
    h = l.intro()
    l.specialize(h, eps)
    l.auto()


@Theorem(
    ForAll(
        [a, y],
        Eq(has_lim(a, y), And(rseq.has_lim(re(a), y.re), rseq.has_lim(im(a), y.im))),
    )
)
def has_lim_iff_re_im(l):
    a, y = l.fixes()
    l.split()
    with l:
        # A coordinate is at most the modulus.
        l.intro()
        l.split()
        for part, c, bound in [(re, y.re, abs_re_le_norm), (im, y.im, abs_im_le_norm)]:
            with l:
                l.rw(rseq.has_lim_iff(part(a), c))
                e = l.fix()
                l.intro()
                P, Q = near(a, y, e), rseq.near(part(a), c, e)
                l.have(eventually(P), by=[eventually_near(a, y, e)])
                l.have(ForAll([n], P[n], Q[n]))
                with l:
                    m = l.fix()
                    l.auto(by=[bound(a[m] - y), sub.defn(a[m], y)])
                l.auto(by=[eventually_mono(P, Q)])
    with l:
        # The modulus is at most the sum of the coordinates; split ε in half.
        l.intro()
        l.rw(has_lim.defn(a, y))
        e = l.fix()
        l.intro()
        Pre, Pim = rseq.near(re(a), y.re, e / 2), rseq.near(im(a), y.im, e / 2)
        both = Lambda([n], And(Pre[n], Pim[n]))
        l.have(eventually(Pre), by=[rseq.eventually_near(re(a), y.re, e / 2)])
        l.have(eventually(Pim), by=[rseq.eventually_near(im(a), y.im, e / 2)])
        l.have(eventually(both), by=[eventually_and(Pre, Pim)])
        l.have(ForAll([n], both[n], near(a, y, e)[n]))
        with l:
            m = l.fix()
            l.auto(by=[norm_le_abs_re_add_abs_im(a[m] - y), sub.defn(a[m], y)])
        l.auto(by=[eventually_mono(both, near(a, y, e))])


@Theorem(
    ForAll(
        [a, b, y, w],
        has_lim(a, y),
        has_lim(b, w),
        has_lim(Lambda([n], a[n] * b[n]), y * w),
    )
)
def has_lim_mul(l):
    a, b, y, w = l.fixes()
    ha, hb = l.intros()
    ab = Lambda([n], a[n] * b[n])
    l.rw(has_lim_iff_re_im(ab, y * w))
    l.rw(has_lim_iff_re_im(a, y), at=ha)
    l.rw(has_lim_iff_re_im(b, w), at=hb)
    # Re(ab) = Re a Re b - Im a Im b and Im(ab) = Re a Im b + Im a Re b,
    # so the real product, sum, and difference rules apply coordinatewise.
    ra, ia, rb, ib = re(a), im(a), re(b), im(b)
    l.have(
        rseq.has_lim(ra * rb, y.re * w.re), by=[arseq.has_lim_mul(ra, rb, y.re, w.re)]
    )
    l.have(
        rseq.has_lim(ia * ib, y.im * w.im), by=[arseq.has_lim_mul(ia, ib, y.im, w.im)]
    )
    l.have(
        rseq.has_lim(ra * ib, y.re * w.im), by=[arseq.has_lim_mul(ra, ib, y.re, w.im)]
    )
    l.have(
        rseq.has_lim(ia * rb, y.im * w.re), by=[arseq.has_lim_mul(ia, rb, y.im, w.re)]
    )
    l.have(re(ab) == ra * rb - ia * ib, by=[rseq.mul.defn, rseq.sub.defn, mul.defn])
    l.have(im(ab) == ra * ib + ia * rb, by=[rseq.mul.defn, rseq.add.defn, mul.defn])
    l.auto(
        by=[
            rseq.has_lim_sub(ra * rb, ia * ib, y.re * w.re, y.im * w.im),
            rseq.has_lim_add(ra * ib, ia * rb, y.re * w.im, y.im * w.re),
            mul.defn(y, w),
        ]
    )


_inv_coords = ForAll(
    y,
    And(
        (Complex.C(1, 0) / y).re == y.re / (y.re * y.re + y.im * y.im),
        (Complex.C(1, 0) / y).im == -y.im / (y.re * y.re + y.im * y.im),
    ),
).by(div.defn)


@Theorem(
    ForAll(
        a,
        And(
            re(Lambda(n, Complex.C(1, 0) / a[n]))
            == re(a) / (re(a) * re(a) + im(a) * im(a)),
            im(Lambda(n, Complex.C(1, 0) / a[n]))
            == -im(a) / (re(a) * re(a) + im(a) * im(a)),
        ),
    )
)
def _inv_seq_coords(l):
    """The coordinate sequences of 1/a, kept apart from any limit hypotheses."""
    a = l.fix()
    ra, ia = re(a), im(a)
    size = ra * ra + ia * ia
    inv = Lambda(n, Complex.C(1, 0) / a[n])
    for part, value in ((re(inv), ra / size), (im(inv), -ia / size)):
        l.have(ForAll(n, part[n] == value[n]))
        with l:
            k = l.fix()
            l.have(
                size[k] == a[k].re * a[k].re + a[k].im * a[k].im,
                by=[
                    rseq.add.defn(ra * ra, ia * ia),
                    rseq.mul.defn(ra, ra),
                    rseq.mul.defn(ia, ia),
                ],
            )
            l.have((ra / size)[k] == a[k].re / size[k], by=[rseq.div.defn(ra, size)])
            l.have(
                (-ia / size)[k] == -a[k].im / size[k],
                by=[rseq.div.defn(-ia, size), rseq.neg.defn(ia)],
            )
            l.auto(by=[_inv_coords(a[k])])
        l.have(part == value, by=[])
    l.auto()


@Theorem(
    ForAll(
        [a, y],
        has_lim(a, y),
        y != Complex.C(0, 0),
        has_lim(Lambda(n, Complex.C(1, 0) / a[n]), Complex.C(1, 0) / y),
    )
)
def has_lim_inv(l):
    a, y = l.fixes()
    ha, nonzero = l.intros()
    one = Complex.C(1, 0)
    inv = Lambda(n, one / a[n])
    l.rw(has_lim_iff_re_im(inv, one / y))
    l.rw(has_lim_iff_re_im(a, y), at=ha)
    # 1/a = (Re a, -Im a) / |a|², so the real quotient rule applies to each part.
    ra, ia = re(a), im(a)
    size, limit = ra * ra + ia * ia, y.re * y.re + y.im * y.im
    l.have(limit != 0, by=[])
    l.have(
        rseq.has_lim(ra * ra, y.re * y.re), by=[arseq.has_lim_mul(ra, ra, y.re, y.re)]
    )
    l.have(
        rseq.has_lim(ia * ia, y.im * y.im), by=[arseq.has_lim_mul(ia, ia, y.im, y.im)]
    )
    l.have(
        rseq.has_lim(size, limit),
        by=[rseq.has_lim_add(ra * ra, ia * ia, y.re * y.re, y.im * y.im)],
    )
    l.have(rseq.has_lim(-ia, -y.im), by=[rseq.has_lim_neg(ia, y.im)])
    l.have(
        rseq.has_lim(ra / size, y.re / limit),
        by=[arseq.has_lim_div(ra, size, y.re, limit)],
    )
    l.have(
        rseq.has_lim(-ia / size, -y.im / limit),
        by=[arseq.has_lim_div(-ia, size, -y.im, limit)],
    )
    l.have(re(inv) == ra / size, by=[_inv_seq_coords(a)])
    l.have(im(inv) == -ia / size, by=[_inv_seq_coords(a)])
    l.auto(by=[div.defn(one, y)])


is_cauchy = define(
    "CSeq.is_cauchy",
    [a],
    ForAll(
        eps,
        eps > 0,
        Exists(cutoff, ForAll([n, m], n > cutoff, m > cutoff, norm(a[n] - a[m]) < eps)),
    ),
)


@Theorem(
    ForAll(
        a,
        Eq(is_cauchy(a), And(rseq.is_cauchy(re(a)), rseq.is_cauchy(im(a)))),
    )
)
def is_cauchy_iff_re_im(l):
    """A complex sequence is Cauchy iff its two coordinate sequences are."""
    a = l.fix()
    l.split()
    with l:
        l.unfold(is_cauchy)
        complex_tail = l.intro()
        l.unfold(rseq.is_cauchy)
        l.split()
        for bound in (abs_re_le_norm, abs_im_le_norm):
            with l:
                eps = l.fix()
                positive = l.intro()
                cutoff, close = l.obtain(l.specialize(complex_tail, eps, positive))
                l.exists(cutoff)
                n, m = l.fixes()
                l.intros()
                l.specialize(close, n, m)
                l.auto(by=[bound(a[n] - a[m]), sub.defn(a[n], a[m])])
    with l:
        re_cauchy, im_cauchy = l.andE(l.intro())
        l.unfold(is_cauchy)
        eps = l.fix()
        l.intro()
        positive = l.have(eps / 2 > 0, by=[])
        re_cutoff, re_close = l.obtain(
            l.specialize(exists_cauchy_cutoff, re(a), eps / 2, re_cauchy, positive)
        )
        im_cutoff, im_close = l.obtain(
            l.specialize(exists_cauchy_cutoff, im(a), eps / 2, im_cauchy, positive)
        )
        l.exists(If(re_cutoff <= im_cutoff, im_cutoff, re_cutoff))
        n, m = l.fixes()
        l.intros()
        l.specialize(re_close, n, m)
        l.specialize(im_close, n, m)
        l.auto(by=[norm_le_abs_re_add_abs_im(a[n] - a[m]), sub.defn(a[n], a[m])])


@Theorem(ForAll(a, Eq(is_cauchy(a), Exists(y, has_lim(a, y)))))
def is_cauchy_iff_exists_has_lim(l):
    """Completeness of the complex plane (Bak & Newman Proposition 1.4)."""
    a = l.fix()
    l.rw(is_cauchy_iff_re_im(a))
    l.split()
    with l:
        l.rw(real_cauchy_criterion(re(a)))
        l.rw(real_cauchy_criterion(im(a)))
        re_limit, im_limit = l.andE(l.intro())
        x, _ = l.obtain(re_limit)
        y, _ = l.obtain(im_limit)
        z = Complex.C(x, y)
        l.exists(z)
        l.auto(by=[has_lim_iff_re_im(a, z)])
    with l:
        z, _ = l.obtain(l.intro())
        l.auto(
            by=[
                has_lim_iff_re_im(a, z),
                real_cauchy_of_has_lim(re(a), z.re),
                real_cauchy_of_has_lim(im(a), z.im),
            ]
        )
