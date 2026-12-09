"""Continuity within a subset of the complex plane (Bak & Newman §1.4)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import ArraySort, Consts, Eq, Exists, ForAll, If, Lambda, And
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import add, norm_add_le, sub
from kdrag.contrib.complex.topology import (
    A,
    ball,
    closure,
    dist,
    dist_comm,
    dist_eq_zero,
    dist_nonneg,
    exists_seq_of_mem_closure,
    x,
    y,
    z,
    eps,
    r,
)
from kdrag.theories.real.rseq import eventually

CFun = ArraySort(Complex, Complex)
f, g = Consts("f g", CFun)


def _continuity_radius(f, A, x, eps):
    return Exists(r, r > 0, ForAll(y, A[y], dist(y, x) < r, dist(f[y], f[x]) < eps))


cont_within_at = define(
    "CFun.cont_within_at",
    [f, A, x],
    ForAll(eps, eps > 0, _continuity_radius(f, A, x, eps)),
)
cont_on = define("CFun.cont_on", [f, A], ForAll(x, A[x], cont_within_at(f, A, x)))


@Theorem(
    ForAll(
        [cseq.a, x, eps],
        cseq.has_lim(cseq.a, x),
        eps > 0,
        Exists(
            cseq.cutoff,
            ForAll(cseq.n, cseq.n > cseq.cutoff, dist(cseq.a[cseq.n], x) < eps),
        ),
    )
)
def exists_lim_cutoff(l):
    a, x, eps = l.fixes()
    l.intros()
    near = cseq.near(a, x, eps)
    tail = l.have(eventually(near), by=[cseq.eventually_near(a, x, eps)])
    l.unfold(eventually, at=tail)
    cutoff, close = l.obtain(-1)
    l.exists(cutoff)
    n = l.fix()
    l.intro()
    l.specialize(close, n)
    l.auto(by=[dist.defn(a[n], x)])


@Theorem(
    ForAll(
        [f, A, x, eps],
        cont_within_at(f, A, x),
        eps > 0,
        _continuity_radius(f, A, x, eps),
    )
)
def exists_continuity_radius(l):
    _, _, _, eps = l.fixes()
    l.unfold(cont_within_at)
    continuous, positive = l.intros()
    l.specialize(continuous, eps, positive)
    l.assumption()


def _seq_cont_within_at(f, A, x):
    a, n = cseq.a, cseq.n
    return ForAll(
        a,
        ForAll(n, n >= 0, A[a[n]]),
        cseq.has_lim(a, x),
        cseq.has_lim(Lambda(n, f[a[n]]), f[x]),
    )


@Theorem(ForAll([f, A, x], Eq(cont_within_at(f, A, x), _seq_cont_within_at(f, A, x))))
def cont_within_at_iff_seq(l):
    f, A, x = l.fixes()
    l.split()
    with l:
        continuous = l.intro()
        a = l.fix()
        inside, tends = l.intros()
        l.unfold(cseq.has_lim)
        eps = l.fix()
        positive = l.intro()
        radius, witness = l.obtain(
            l.specialize(exists_continuity_radius, f, A, x, eps, continuous, positive)
        )
        radius_positive, nearby = l.andE(witness)
        cutoff, close = l.obtain(
            l.specialize(exists_lim_cutoff, a, x, radius, tends, radius_positive)
        )
        l.unfold(eventually)
        l.exists(If(cutoff < 0, 0, cutoff))
        n = l.fix()
        l.intro()
        nonnegative = l.have(n >= 0, by=[])
        after_cutoff = l.have(n > cutoff, by=[])
        member = l.specialize(inside, n, nonnegative)
        small = l.specialize(close, n, after_cutoff)
        l.specialize(nearby, a[n], member, small)
        l.auto(by=[dist.defn(f[a[n]], f[x])])
    with l:
        sequential = l.intro()
        l.unfold(cont_within_at)
        eps = l.fix()
        positive = l.intro()
        l.contra()
        bad = Lambda(y, And(A[y], dist(f[y], f[x]) >= eps))
        near_bad = l.have(closure(bad)[x])
        with l:
            l.unfold(closure)
            radius = l.fix()
            l.intro()
            l.contra()
            l.have(_continuity_radius(f, A, x, eps))
            with l:
                l.exists(radius)
                l.split()
                l.auto()
                point = l.fix()
                l.intros()
                l.auto(by=[ball.defn(x, radius), dist_comm(x, point)])
            l.auto()
        a, witness = l.obtain(l.specialize(exists_seq_of_mem_closure, bad, x, near_bad))
        in_bad, tends = l.andE(witness)
        inside = l.have(ForAll(cseq.n, cseq.n >= 0, A[a[cseq.n]]), by=[])
        images_tend = l.specialize(sequential, a, inside, tends)
        cutoff, close = l.obtain(
            l.specialize(
                exists_lim_cutoff,
                Lambda(cseq.n, f[a[cseq.n]]),
                f[x],
                eps,
                images_tend,
                positive,
            )
        )
        n = If(cutoff < 0, 0, cutoff) + 1
        l.specialize(in_bad, n)
        l.specialize(close, n)
        l.auto()


@Theorem(ForAll(A, cont_on(Lambda(x, x), A)))
def cont_on_id(l):
    l.fix()
    l.unfold(cont_on).unfold(cont_within_at)
    l.fix()
    l.intro()
    eps = l.fix()
    l.intro()
    l.exists(eps)
    l.auto()


@Theorem(ForAll([A, z], cont_on(Lambda(x, z), A)))
def cont_on_const(l):
    _, z = l.fixes()
    l.unfold(cont_on).unfold(cont_within_at)
    l.fix()
    l.intro()
    eps = l.fix()
    l.intro()
    l.exists(eps)
    l.auto(by=[dist_eq_zero(z, z)])


@Theorem(
    ForAll([x, y, z, cseq.w], dist(x + y, z + cseq.w) <= dist(x, z) + dist(y, cseq.w))
)
def dist_add_le(l):
    x, y, z, w = l.fixes()
    left, right = x - z, y - w
    l.have(
        (x + y) - (z + w) == left + right,
        by=[
            add.defn(x, y),
            add.defn(z, w),
            add.defn(left, right),
            sub.defn(x + y, z + w),
            sub.defn(x, z),
            sub.defn(y, w),
        ],
    )
    l.auto(
        by=[
            dist.defn(x + y, z + w),
            dist.defn(x, z),
            dist.defn(y, w),
            norm_add_le(left, right),
        ]
    )


@Theorem(
    ForAll(
        [f, g, A, x],
        cont_within_at(f, A, x),
        cont_within_at(g, A, x),
        cont_within_at(Lambda(y, f[y] + g[y]), A, x),
    )
)
def cont_within_at_add(l):
    f, g, A, x = l.fixes()
    l.unfold(cont_within_at)
    continuous_f, continuous_g = l.intros()
    eps = l.fix()
    l.intro()
    # Give each summand half the tolerance and take the smaller radius.
    positive = l.have(eps / 2 > 0, by=[])
    radius_f, witness_f = l.obtain(l.specialize(continuous_f, eps / 2, positive))
    radius_g, witness_g = l.obtain(l.specialize(continuous_g, eps / 2, positive))
    _, close_f = l.andE(witness_f)
    _, close_g = l.andE(witness_g)
    l.exists(If(radius_f <= radius_g, radius_f, radius_g))
    l.split()
    l.auto()
    y = l.fix()
    inside, _ = l.intros()
    l.specialize(close_f, y, inside)
    l.specialize(close_g, y, inside)
    l.auto(by=[dist_add_le(f[y], g[y], f[x], g[x])])


@Theorem(
    ForAll([f, g, A], cont_on(f, A), cont_on(g, A), cont_on(Lambda(x, f[x] + g[x]), A))
)
def cont_on_add(l):
    f, g, A = l.fixes()
    l.unfold(cont_on)
    continuous_f, continuous_g = l.intros()
    x = l.fix()
    member = l.intro()
    l.specialize(continuous_f, x, member)
    l.specialize(continuous_g, x, member)
    l.auto(by=[cont_within_at_add(f, g, A, x)])


@Theorem(
    ForAll(
        [f, g, A, x],
        cont_within_at(f, A, x),
        cont_within_at(g, A, x),
        cont_within_at(Lambda(y, f[y] * g[y]), A, x),
    )
)
def cont_within_at_mul(l):
    """Pointwise products preserve continuity at a point."""
    f, g, A, x = l.fixes()
    continuous_f, continuous_g = l.intros()
    l.rw(cont_within_at_iff_seq(Lambda(y, f[y] * g[y]), A, x))
    a = l.fix()
    inside, limit = l.intros()
    # Along every approaching sequence, multiply the two sequence limits.
    for function, continuous in ((f, continuous_f), (g, continuous_g)):
        l.rw(cont_within_at_iff_seq(function, A, x), at=continuous)
        l.specialize(_seq_cont_within_at(function, A, x), a, inside, limit)
    l.auto(
        by=[
            cseq.has_lim_mul(
                Lambda(cseq.n, f[a[cseq.n]]), Lambda(cseq.n, g[a[cseq.n]]), f[x], g[x]
            )
        ]
    )


@Theorem(
    ForAll(
        [f, g, A],
        cont_on(f, A),
        cont_on(g, A),
        cont_on(Lambda(x, f[x] * g[x]), A),
    )
)
def cont_on_mul(l):
    """Pointwise products preserve continuity."""
    f, g, A = l.fixes()
    l.unfold(cont_on)
    continuous_f, continuous_g = l.intros()
    x = l.fix()
    member = l.intro()
    l.specialize(continuous_f, x, member)
    l.specialize(continuous_g, x, member)
    l.auto(by=[cont_within_at_mul(f, g, A, x)])


@Theorem(
    ForAll(
        [g, A, x],
        cont_within_at(g, A, x),
        g[x] != Complex.C(0, 0),
        cont_within_at(Lambda(y, Complex.C(1, 0) / g[y]), A, x),
    )
)
def cont_within_at_inv(l):
    """Reciprocals preserve continuity where the function is nonzero."""
    g, A, x = l.fixes()
    continuous, nonzero = l.intros()
    one = Complex.C(1, 0)
    l.rw(cont_within_at_iff_seq(Lambda(y, one / g[y]), A, x))
    a = l.fix()
    inside, limit = l.intros()
    l.rw(cont_within_at_iff_seq(g, A, x), at=continuous)
    l.specialize(_seq_cont_within_at(g, A, x), a, inside, limit)
    l.auto(by=[cseq.has_lim_inv(Lambda(cseq.n, g[a[cseq.n]]), g[x])])


@Theorem(
    ForAll(
        [g, A, x],
        cont_within_at(g, A, x),
        g[x] != Complex.C(0, 0),
        Exists(r, r > 0, ForAll(y, A[y], dist(y, x) < r, g[y] != Complex.C(0, 0))),
    )
)
def exists_ne_zero_radius(l):
    """A continuous function stays nonzero near a point where it is nonzero."""
    g, A, x = l.fixes()
    continuous, nonzero = l.intros()
    zero = Complex.C(0, 0)
    # Within distance |g(x)| of g(x), the value 0 is excluded.
    gap = dist(zero, g[x])
    positive = l.have(gap > 0, by=[dist_eq_zero(zero, g[x]), dist_nonneg(zero, g[x])])
    radius, witness = l.obtain(
        l.specialize(exists_continuity_radius, g, A, x, gap, continuous, positive)
    )
    _, close = l.andE(witness)
    l.exists(radius)
    l.split()
    l.auto()
    y = l.fix()
    l.intros()
    l.specialize(close, y)
    l.auto()
