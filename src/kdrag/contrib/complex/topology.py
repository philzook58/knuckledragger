"""Discs, open and closed sets, and closure (Bak & Newman §1.4)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Consts,
    Eq,
    Exists,
    ForAll,
    If,
    Lambda,
    Or,
    RealVal,
    Reals,
    ToReal,
)
from kdrag.tactics import choose_fun
import kdrag.real as real
from kdrag.real.rseq import eventually
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    add,
    norm,
    norm_add_le,
    norm_eq_of_mul_self,
    norm_mul_self_eq_norm_sq,
    norm_nonneg,
    norm_sq,
    sub,
)

CSet = ArraySort(Complex, BoolSort())
A = Consts("A", CSet)[0]
x, y, z = Consts("x y z", Complex)
r, eps = Reals("r eps")
zero = Complex.C(0, 0)

dist = define("C.dist", [x, y], norm(x - y))
ball = define("CSet.ball", [x, r], Lambda(y, dist(x, y) < r))
closed_ball = define("CSet.closed_ball", [x, r], Lambda(y, dist(x, y) <= r))
sphere = define("CSet.sphere", [x, r], Lambda(y, dist(x, y) == r))


def interior_point(A, x):
    return Exists(eps, eps > 0, ball(x, eps) <= A)


is_open = define("CSet.is_open", [A], ForAll(x, A[x], interior_point(A, x)))
is_closed = define("CSet.is_closed", [A], is_open(~A))
is_bounded = define("CSet.is_bounded", [A], Exists(r, r > 0, A <= ball(zero, r)))
closure = define(
    "CSet.closure",
    [A],
    Lambda(x, ForAll(eps, eps > 0, Exists(y, A[y], ball(x, eps)[y]))),
)
boundary = define("CSet.boundary", [A], Lambda(x, And(closure(A)[x], closure(~A)[x])))


_ra, _ia, _s, _rb, _ib = Reals("_ra _ia _s _rb _ib")
_sq_congr = ForAll(
    [_ra, _ia, _rb, _ib],
    _ra == _rb,
    _ia == _ib,
    _ra * _ra + _ia * _ia == _rb * _rb + _ib * _ib,
).by()
_sum_sq_eq_zero = ForAll(
    [_ra, _ia], Eq(_ra * _ra + _ia * _ia == 0, And(_ra == 0, _ia == 0))
).by()


@Theorem(
    ForAll(
        [x, y],
        dist(x, y) * dist(x, y)
        == (x.re - y.re) * (x.re - y.re) + (x.im - y.im) * (x.im - y.im),
    )
)
def dist_mul_self(l):
    """The squared distance in coordinates."""
    x, y = l.fixes()
    d = x - y
    l.have(
        dist(x, y) * dist(x, y) == norm_sq(d),
        by=[dist.defn(x, y), norm_mul_self_eq_norm_sq(d)],
    )
    # Name the coordinates of d before squaring them.
    l.have(d.re == x.re - y.re, by=[sub.defn(x, y)])
    l.have(d.im == x.im - y.im, by=[sub.defn(x, y)])
    l.auto(by=[norm_sq.defn(d), _sq_congr(d.re, d.im, x.re - y.re, x.im - y.im)])


@Theorem(ForAll([x, y], Eq(dist(x, y) == 0, x == y)))
def dist_eq_zero(l):
    x, y = l.fixes()
    # |x - y| = 0 iff |x - y|^2 = 0 iff both coordinate differences vanish.
    l.have(
        Eq(dist(x, y) == 0, dist(x, y) * dist(x, y) == 0),
        by=[dist.defn(x, y), norm_nonneg(x - y)],
    )
    l.auto(by=[dist_mul_self(x, y), _sum_sq_eq_zero(x.re - y.re, x.im - y.im)])


@Theorem(ForAll([x, y], dist(x, y) >= 0))
def dist_nonneg(l):
    x, y = l.fixes()
    l.auto(by=[dist.defn(x, y), norm_nonneg(x - y)])


@Theorem(ForAll([x, y], dist(x, y) == dist(y, x)))
def dist_comm(l):
    x, y = l.fixes()
    left, right = x - y, y - x
    l.have(
        norm_sq(left) == norm_sq(right),
        by=[norm_sq.defn(left), norm_sq.defn(right), sub.defn(x, y), sub.defn(y, x)],
    )
    l.auto(
        by=[
            dist.defn(x, y),
            dist.defn(y, x),
            norm_eq_of_mul_self(left, norm(right)),
            norm_nonneg(right),
            norm_mul_self_eq_norm_sq(right),
        ]
    )


@Theorem(ForAll([x, y, z], dist(x, z) <= dist(x, y) + dist(y, z)))
def dist_triangle(l):
    x, y, z = l.fixes()
    left, right = x - y, y - z
    l.have(
        x - z == left + right,
        by=[sub.defn(x, z), sub.defn(x, y), sub.defn(y, z), add.defn(left, right)],
    )
    l.auto(
        by=[dist.defn(x, z), dist.defn(x, y), dist.defn(y, z), norm_add_le(left, right)]
    )


@Theorem(ForAll([x, r], is_open(ball(x, r))))
def is_open_ball(l):
    x, r = l.fixes()
    l.unfold(is_open)
    y = l.fix()
    l.intro()
    margin = r - dist(x, y)
    l.exists(margin)
    l.split()
    l.auto(by=[ball.defn(x, r)])
    l.have(ForAll(z, ball(y, margin)[z], ball(x, r)[z]))
    with l:
        point = l.fix()
        l.intro()
        l.auto(by=[ball.defn(y, margin), ball.defn(x, r), dist_triangle(x, y, point)])
    l.auto()


@Theorem(ForAll([x, r], is_closed(closed_ball(x, r))))
def is_closed_closed_ball(l):
    x, r = l.fixes()
    l.unfold(is_closed).unfold(is_open)
    y = l.fix()
    l.intro()
    margin = dist(x, y) - r
    l.exists(margin)
    l.split()
    l.auto(by=[closed_ball.defn(x, r)])
    l.have(ForAll(z, ball(y, margin)[z], (~closed_ball(x, r))[z]))
    with l:
        point = l.fix()
        l.intro()
        l.auto(
            by=[
                ball.defn(y, margin),
                closed_ball.defn(x, r),
                dist_triangle(x, point, y),
                dist_comm(y, point),
            ]
        )
    l.auto()


@Theorem(ForAll([A, x], A[x], closure(A)[x]))
def mem_closure(l):
    A, x = l.fixes()
    l.unfold(closure)
    l.intro()
    eps = l.fix()
    l.intro()
    l.exists(x)
    l.auto(by=[ball.defn(x, eps), dist_eq_zero(x, x)])


@Theorem(ForAll([A, x], Eq(closure(A)[x], Or(A[x], boundary(A)[x]))))
def mem_closure_iff_mem_or_boundary(l):
    A, x = l.fixes()
    l.unfold(boundary)
    l.cases(A[x])
    with l:
        l.auto(by=[mem_closure(A, x)])
    with l:
        l.auto(by=[mem_closure(~A, x)])


@Theorem(
    ForAll(
        [A, cseq.a, x],
        ForAll(cseq.n, cseq.n >= 0, A[cseq.a[cseq.n]]),
        cseq.has_lim(cseq.a, x),
        closure(A)[x],
    )
)
def mem_closure_of_has_lim(l):
    A, a, x = l.fixes()
    l.unfold(closure)
    inside, _ = l.intros()
    eps = l.fix()
    l.intro()
    close = cseq.near(a, x, eps)
    tail = l.have(eventually(close), by=[cseq.eventually_near(a, x, eps)])
    l.unfold(eventually, at=tail)
    cutoff, terms_close = l.obtain(-1)
    j = If(cutoff < 0, 0, cutoff) + 1
    l.specialize(inside, j)
    l.specialize(terms_close, j)
    l.exists(a[j])
    l.auto(by=[ball.defn(x, eps), dist.defn(a[j], x), dist_comm(a[j], x)])


def _approximation_radius(n):
    return RealVal(1) / (ToReal(n) + 1)


(_approximate,), _approximate_spec = choose_fun(
    [A, x, cseq.n],
    Exists(y, A[y], ball(x, _approximation_radius(cseq.n))[y]),
)


@Theorem(
    ForAll(
        [A, x],
        closure(A)[x],
        Exists(
            cseq.a,
            ForAll(cseq.n, cseq.n >= 0, A[cseq.a[cseq.n]]),
            cseq.has_lim(cseq.a, x),
        ),
    )
)
def exists_seq_of_mem_closure(l):
    A, x = l.fixes()
    l.unfold(closure)
    approximants = l.intro()
    a = Lambda(cseq.n, _approximate(A, x, cseq.n))
    l.exists(a)
    close = l.have(
        ForAll(
            cseq.n,
            cseq.n >= 0,
            And(A[a[cseq.n]], ball(x, _approximation_radius(cseq.n))[a[cseq.n]]),
        )
    )
    with l:
        n = l.fix()
        l.intro()
        radius = _approximation_radius(n)
        positive = l.have(radius > 0, by=[])
        l.specialize(approximants, radius, positive, keep=True)
        l.auto(by=[_approximate_spec(A, x, n)])
    l.split()
    with l:
        n = l.fix()
        l.intro()
        l.specialize(close, n)
        l.auto()
    with l:
        l.unfold(cseq.has_lim)
        eps = l.fix()
        l.intro()
        big = l.have(
            Exists(cseq.n, RealVal(1) < eps * ToReal(cseq.n)),
            by=[real.archimedes(eps, 1)],
        )
        cutoff, _ = l.obtain(big)
        l.unfold(eventually)
        l.exists(If(cutoff < 0, 0, cutoff))
        n = l.fix()
        l.intro()
        l.specialize(close, n)
        radius = _approximation_radius(n)
        l.have(radius < eps, by=[])
        l.auto(by=[ball.defn(x, radius), dist_comm(x, a[n]), dist.defn(a[n], x)])


@Theorem(ForAll([A, x], is_closed(A), closure(A)[x], A[x]))
def mem_of_mem_closure(l):
    A, x = l.fixes()
    l.unfold(closure)
    _, approximants = l.intros()
    l.contra()
    opened = l.have(
        is_open.defn(~A).thm.arg(1), by=[is_closed.defn(A), is_open.defn(~A)]
    )
    outside = l.have((~A)[x], by=[])
    radius, witness = l.obtain(l.specialize(opened, x, outside))
    positive, _ = l.andE(witness)
    l.obtain(l.specialize(approximants, radius, positive))
    l.auto()


@Theorem(
    ForAll(
        A,
        Eq(
            is_closed(A),
            ForAll(
                [cseq.a, x],
                ForAll(cseq.n, cseq.n >= 0, A[cseq.a[cseq.n]]),
                cseq.has_lim(cseq.a, x),
                A[x],
            ),
        ),
    )
)
def is_closed_iff_seq_limits(l):
    A = l.fix()
    l.split()
    with l:
        l.intro()
        a, x = l.fixes()
        l.intros()
        l.auto(by=[mem_closure_of_has_lim(A, a, x), mem_of_mem_closure(A, x)])
    with l:
        retains_limits = l.intro()
        l.unfold(is_closed).unfold(is_open)
        x = l.fix()
        l.intro()
        l.contra()
        in_closure = l.have(closure(A)[x])
        with l:
            l.unfold(closure)
            l.fix()
            l.intro()
            l.auto()
        seq, witness = l.obtain(
            l.specialize(exists_seq_of_mem_closure, A, x, in_closure)
        )
        l.andE(witness)
        l.specialize(retains_limits, seq, x)
        l.auto()
