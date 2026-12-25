import doctest

import pytest

import examples.loops.arithmetic as arithmetic
import examples.loops.lists as lists
import examples.loops.loop_rule as loop_rule_
import kdrag as kd
from examples.loops.loop_rule import loop_rule
from kdrag.smt import And, Length

REFUSED = (kd.kernel.LemmaError, ValueError, TimeoutError)  # `auto` raises a ValueError
GOOD = {
    "inv": lambda n, r: And(r >= 0, r * r <= n),
    "post": lambda n, result: n < (result.r + 1) * (result.r + 1),
    "decreases": lambda n, r: n - r,
}


def test_doc():
    assert doctest.testmod(loop_rule_).failed == 0


@pytest.mark.parametrize(
    "wrong",
    [
        pytest.param(
            {"inv": lambda n, r: And(r >= 0, r <= 3, r * r <= n)}, id="inv is not kept"
        ),
        pytest.param(
            {"post": lambda n, result: result.r * result.r == n}, id="post is false"
        ),
        pytest.param({"decreases": lambda r: r}, id="grows"),
        pytest.param({"decreases": lambda r: -r}, id="has no lower bound"),
    ],
)
def test_wrong_annotation(wrong):
    assert isinstance(loop_rule(arithmetic.isqrt, **GOOD), kd.Proof)
    with pytest.raises(REFUSED):
        loop_rule(arithmetic.isqrt, **GOOD | wrong)


def test_search_needs_bound():
    with pytest.raises(REFUSED):
        loop_rule(
            lists.search,
            inv=lambda xs, i: And(0 <= i, i <= Length(xs)),
            post=lambda xs, result: result.i < Length(xs),
            decreases=lambda xs, i: Length(xs) - i,
        )


def test_unknown_variable():
    with pytest.raises(TypeError, match="has no variable m, only n, r"):
        loop_rule(arithmetic.isqrt, **GOOD | {"decreases": lambda m: m})
