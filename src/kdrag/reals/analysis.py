from kdrag import QExists, Theorem, define, prove
from kdrag.smt import (
    Const,
    ForAll,
    FreshConst,
    Implies,
    Lambda,
    RealSort,
    RealVal,
    Reals,
)
import kdrag.reals as real
import kdrag.contrib.junk_drawer.theories.set as set_

# https://www.philipzucker.com/knuckle_analysis1/

x, y, z, r = Reals("x y z r")

RSet = set_.Set(RealSort())
S = Const("S", RSet)


def Ball(x, r):
    """
    Ball returns a set of points y such that |y - x| < r

    >>> x,r = Reals("x r")
    >>> Ball(x,r)
    Lambda(y!..., absR(y!... - x) < r)
    """
    y = FreshConst(RealSort(), prefix="y")
    return Lambda([y], real.abs(y - x) < r)


ball = define("ball", [x, r], Ball(x, r))

is_open = define(
    "is_open",
    [S],
    ForAll([x], S[x], QExists([r], r > RealVal(0), ball(x, r) <= S)),
)
is_open_full = prove(is_open(RSet.full), unfold=1)
is_open_empty = prove(is_open(RSet.empty), unfold=1)


@Theorem(is_open(ball(0, 1)))
def is_open_unit_ball(l):
    l.unfold()
    x = l.fix()
    l.intro()
    l.exists(1 - real.abs(x))
    l.auto(unfold=2)


dist = define("R.dist", [x, y], real.abs(x - y))
dist_refl = prove(ForAll([x], dist(x, x) == 0), unfold=2)
dist_pos = prove(ForAll([x, y], Implies(x != y, dist(x, y) > 0)), unfold=2)
dist_pos2 = prove(ForAll([x, y], dist(x, y) >= 0), unfold=2)
dist_sym = prove(ForAll([x, y], dist(x, y) == dist(y, x)), unfold=2)
dist_tri = prove(ForAll([x, y, z], dist(x, z) <= dist(x, y) + dist(y, z)), unfold=2)
