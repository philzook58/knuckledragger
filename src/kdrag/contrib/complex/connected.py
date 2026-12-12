"""Regions and polygonal connectedness (Bak & Newman Proposition 1.7)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import (
    Reals,
    And,
    Consts,
    EmptySet,
    Eq,
    Exists,
    ForAll,
    IntVal,
    Ints,
    Lambda,
    Not,
    Or,
    Store,
)
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import (
    norm,
    norm_eq_of_mul_self,
    norm_mul_self_eq_norm_sq,
    norm_nonneg,
    norm_sq,
    sub,
)
from kdrag.contrib.complex.topology import (
    A,
    CSet,
    ball,
    dist,
    dist_nonneg,
    is_open,
    x,
    y,
    z,
)
import kdrag.real as real

U, V = Consts("U V", CSet)
r, t = real.r, real.u
path = cseq.a
last, i = Ints("last i")

is_connected = define(
    "CSet.is_connected",
    [A],
    ForAll(
        [U, V],
        is_open(U),
        is_open(V),
        A <= U | V,
        Eq(A & (U & V), EmptySet(Complex)),
        Or(A <= U, A <= V),
    ),
)
is_region = define("CSet.is_region", [A], And(is_open(A), is_connected(A)))

lerp = define(
    "C.lerp", [x, y, t], Complex.C(x.re + t * (y.re - x.re), x.im + t * (y.im - x.im))
)
segment = define(
    "CSet.segment", [x, y], Lambda(z, Exists(t, t >= 0, t <= 1, z == lerp(x, y, t)))
)


@Theorem(ForAll([x, y], segment(x, y) == segment(y, x)))
def segment_comm(l):
    x, y = l.fixes()
    l.ext()
    l.fix()
    l.unfold(segment)
    l.split()
    for first, second in ((x, y), (y, x)):
        with l:
            t, _ = l.obtain(l.intro())
            l.exists(1 - t)
            l.auto(by=[lerp.defn(first, second, t), lerp.defn(second, first, 1 - t)])


_oa, _ob, _fa, _fb, _t = Reals("_oa _ob _fa _fb _t")
_scaled_sum_sq = ForAll(
    [_oa, _ob, _fa, _fb, _t],
    _oa == _t * _fa,
    _ob == _t * _fb,
    _oa * _oa + _ob * _ob == _t * _t * (_fa * _fa + _fb * _fb),
).by()


@Theorem(ForAll([x, y, t], t >= 0, dist(x, lerp(x, y, t)) == t * dist(x, y)))
def dist_lerp_left(l):
    x, y, t = l.fixes()
    l.intro()
    z = lerp(x, y, t)
    offset = x - z
    full = x - y
    # Each coordinate of x - lerp(x, y, t) is t times that of x - y.
    l.have(full.re == x.re - y.re, by=[sub.defn(x, y)])
    l.have(full.im == x.im - y.im, by=[sub.defn(x, y)])
    l.have(offset.re == t * full.re, by=[sub.defn(x, z), lerp.defn(x, y, t)])
    l.have(offset.im == t * full.im, by=[sub.defn(x, z), lerp.defn(x, y, t)])
    l.have(
        norm_sq(offset) == t * t * norm_sq(full),
        by=[
            norm_sq.defn(offset),
            norm_sq.defn(full),
            _scaled_sum_sq(offset.re, offset.im, full.re, full.im, t),
        ],
    )
    l.have(0 <= t * norm(full), by=[norm_nonneg(full)])
    l.have(
        (t * norm(full)) * (t * norm(full)) == norm_sq(offset),
        by=[norm_mul_self_eq_norm_sq(full)],
    )
    l.auto(
        by=[
            norm_eq_of_mul_self(offset, t * norm(full)),
            dist.defn(x, z),
            dist.defn(x, y),
        ]
    )


@Theorem(ForAll([x, y, r], ball(x, r)[y], segment(x, y) <= ball(x, r)))
def segment_subset_ball(l):
    x, y, r = l.fixes()
    l.intro()
    l.have(ForAll(z, segment(x, y)[z], ball(x, r)[z]))
    with l:
        point = l.fix()
        member = l.intro()
        l.unfold(segment, at=member)
        t, _ = l.obtain(-1)
        l.have(
            dist(x, point) <= dist(x, y),
            by=[dist_lerp_left(x, y, t), dist_nonneg(x, y)],
        )
        l.auto(by=[ball.defn(x, r)])
    l.auto()


def _edges(A, path, last):
    return ForAll(i, i >= 0, i < last, segment(path[i], path[i + 1]) <= A)


joins = define(
    "CSet.joins",
    [A, x, y],
    Exists(
        [path, last],
        And(last >= 0, path[0] == x, path[last] == y, _edges(A, path, last)),
    ),
)
is_polygonally_connected = define(
    "CSet.is_polygonally_connected",
    [A],
    ForAll([x, y], A[x], A[y], joins(A, x, y)),
)


@Theorem(ForAll([A, x], joins(A, x, x)))
def joins_refl(l):
    A, x = l.fixes()
    l.unfold(joins)
    l.exists(Lambda(i, x), IntVal(0))
    l.auto()


@Theorem(ForAll([A, x, y, z], joins(A, x, y), segment(y, z) <= A, joins(A, x, z)))
def joins_snoc(l):
    """Extend a finite polygonal line by one segment."""
    A, x, y, z = l.fixes()
    l.unfold(joins)
    joined, _ = l.intros()
    (path, last), witness = l.obtain(joined)
    _, _, _, edges = l.andE(witness)
    extended = Store(path, last + 1, z)
    l.exists(extended, last + 1)
    l.split()
    l.auto()
    l.auto()
    l.auto()
    j = l.fix()
    l.intros()
    l.cases(j == last)
    with l:
        l.auto()
    with l:
        l.specialize(edges, j)
        l.auto()


@Theorem(
    ForAll(
        [A, x, y, z],
        segment(y, z) <= A,
        Eq(joins(A, x, y), joins(A, x, z)),
    )
)
def joins_iff_of_segment_subset(l):
    A, x, y, z = l.fixes()
    l.intro()
    l.auto(by=[joins_snoc(A, x, y, z), joins_snoc(A, x, z, y), segment_comm(y, z)])


def _reachable(A, x):
    return Lambda(y, And(A[y], joins(A, x, y)))


def _unreachable(A, x):
    return Lambda(y, And(A[y], Not(joins(A, x, y))))


@Theorem(
    ForAll(
        [A, x], is_open(A), And(is_open(_reachable(A, x)), is_open(_unreachable(A, x)))
    )
)
def _open_reachability_classes(l):
    A, x = l.fixes()
    l.unfold(is_open)
    opened = l.intro()
    l.split()
    for part in (_reachable(A, x), _unreachable(A, x)):
        with l:
            point = l.fix()
            l.intro()
            member = l.have(A[point], by=[])
            radius, witness = l.obtain(l.specialize(opened, point, member, keep=True))
            l.andE(witness)
            l.exists(radius)
            l.split()
            l.auto()
            l.have(ForAll(z, ball(point, radius)[z], part[z]))
            with l:
                other = l.fix()
                l.intro()
                l.have(
                    segment(point, other) <= A,
                    by=[segment_subset_ball(point, other, radius)],
                )
                l.auto(by=[joins_iff_of_segment_subset(A, x, point, other)])
            l.auto()


@Theorem(ForAll(A, is_region(A), is_polygonally_connected(A)))
def is_polygonally_connected_of_is_region(l):
    A = l.fix()
    l.unfold(is_region, is_polygonally_connected)
    opened, connected = l.andE(l.intro())
    x, y = l.fixes()
    l.intros()
    l.contra()
    reached, unreached = _reachable(A, x), _unreachable(A, x)
    both_open = l.have(
        And(is_open(reached), is_open(unreached)), by=[_open_reachability_classes(A, x)]
    )
    left_open, right_open = l.andE(both_open)
    cover = l.have(A <= reached | unreached, by=[])
    disjoint = l.have(Eq(A & (reached & unreached), EmptySet(Complex)), by=[])
    l.unfold(is_connected, at=connected)
    l.specialize(
        is_connected.defn(A).thm.arg(1),
        reached,
        unreached,
        left_open,
        right_open,
        cover,
        disjoint,
    )
    l.auto(by=[joins_refl(A, x)])
