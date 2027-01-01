import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.ball_lift import ball_decide, lift

Z, R = smt.IntSort(), smt.RealSort()
k, n, acc = smt.Ints("k n acc")
x, lo, hi, term = smt.Reals("x lo hi term")
third = smt.Q(1, 3)

# How often is the logistic map at 4 above 1/2? This is chaotic, and
# each step doubles the error twice.
count = smt.Function("lift_test.count", Z, R, Z, Z)
count = kd.define(
    "lift_test.count",
    [n, x, acc],
    smt.If(
        n <= 0,
        acc,
        count(n - 1, 4 * x * (1 - x), smt.If(x > smt.Q(1, 2), acc + 1, acc)),
    ),
)
# Bisection for the square root of 2
mid = (lo + hi) / 2
bisect = smt.Function("lift_test.bisect", Z, R, R, R)
bisect = kd.define(
    "lift_test.bisect",
    [n, lo, hi],
    smt.If(
        n <= 0,
        lo,
        smt.If(mid * mid < 2, bisect(n - 1, mid, hi), bisect(n - 1, lo, mid)),
    ),
)
# The Taylor series of exp, with k going up to n
exp = smt.Function("lift_test.exp", Z, Z, R, R, R)
exp = kd.define(
    "lift_test.exp",
    [k, n, x, term],
    smt.If(k > n, term, term + exp(k + 1, n, x, term * x)),
    decreases=n - k + 1,
)
tent = kd.define("lift_test.tent", [x], smt.If(x <= smt.Q(1, 2), 2 * x, 2 - 2 * x))


def test_chaotic_orbit():
    steps, one = 300, 2**1000
    v, answer = one // 3, 0
    for _ in range(steps):
        answer += 2 * v > one
        v = 4 * v * (one - v) // one
    ball_decide(count(steps, third, 0) == answer)
    with pytest.raises(ValueError, match="is false"):
        ball_decide(count(steps, third, 0) == answer + 1)
    with pytest.raises(ValueError, match="undecided with 8 limbs"):
        ball_decide(count(steps, third, 0) == answer, limbs=[8])


def test_branch_decides_the_recursive_call():
    root = bisect(60, 1, 2)
    ball_decide(smt.And(root**2 <= 2, (root + smt.Q(1, 2**59)) ** 2 > 2))


def test_other_measure():
    with pytest.raises(kd.kernel.LemmaError, match="decreases="):
        lift(exp)
    lift(exp, decreases=lambda k, n, x, term: smt.If(k > n, 0, n - k + 1))
    ball_decide(exp(1, 60, third, 1) < smt.RealVal("1.50000000000000001"))


def test_equality():
    ball_decide(tent(3) == -4)  # exact
    ball_decide(third != smt.RealVal("0.33333333333333333333333333"))
    with pytest.raises(ValueError, match="undecided"):
        ball_decide(third * 3 == 1)


def test_what_does_not_matter_can_be_undecided():
    equal = third * 3 == 1
    ball_decide(smt.Or(third < 1, equal))
    ball_decide(smt.Not(smt.And(third > 1, equal)))
    ball_decide(smt.Implies(third > 1, equal))
    with pytest.raises(ValueError, match="undecided"):
        ball_decide(smt.Or(equal, third < 1))


def test_loop_is_a_tail_call():
    ball_decide(count(100_000, 0, 0) == 0, limbs=[1])


def test_unsupported():
    for goal in [1 / tent(3) < 0, smt.ToInt(tent(3)) == -4]:
        with pytest.raises(NotImplementedError, match="cannot lift"):
            ball_decide(goal)
    with pytest.raises(ValueError, match="`x` has no definition"):
        ball_decide(x < x + 1)
