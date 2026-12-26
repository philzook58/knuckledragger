import doctest

import pytest

import examples.loops.arithmetic as arithmetic
import examples.loops.suggest_invariant as suggest_invariant_
import kdrag as kd
import kdrag.smt as smt
from examples.loops.loop_rule import loop_rule
from examples.loops.suggest_invariant import suggest_invariant
from kdrag.smt import And

n0, a0, b0 = smt.Ints("n0 a0 b0")


def test_doc():
    assert doctest.testmod(suggest_invariant_).failed == 0


# What `ensures` says about the function, `post` says about its loop
@pytest.mark.parametrize(
    "f, requires, ensures, decreases, post",
    [
        pytest.param(
            arithmetic.divide,
            lambda n, d: And(n >= 0, d > 0),
            lambda n, d, result: And(
                n == result[0] * d + result[1], 0 <= result[1], result[1] < d
            ),
            lambda r: r,
            lambda d, result: And(
                n0 == result.q * d + result.r, 0 <= result.r, result.r < d
            ),
            id="divide",
        ),
        pytest.param(
            arithmetic.isqrt,
            lambda n: n >= 0,
            lambda n, result: And(
                result * result <= n, n < (result + 1) * (result + 1)
            ),
            lambda n, r: n - r,
            lambda n, result: And(
                result.r * result.r <= n, n < (result.r + 1) * (result.r + 1)
            ),
            id="isqrt",
        ),
        pytest.param(  # only the bounds, which need more than partial correctness does
            arithmetic.gcd_sub,
            lambda a, b: And(a > 0, b > 0),
            lambda a, b, result: And(0 < result, result <= a, result <= b),
            lambda a, b: a + b,
            lambda result: And(0 < result.a, result.a <= a0, result.a <= b0),
            id="gcd_sub",
        ),
    ],
)
def test_suggestion_proves(f, requires, ensures, decreases, post):
    text = suggest_invariant(f, requires=requires, ensures=ensures, decreases=decreases)
    inv = eval(text, {"And": smt.And, "Or": smt.Or, "n0": n0, "a0": a0, "b0": b0})
    assert isinstance(loop_rule(f, inv=inv, post=post, decreases=decreases), kd.Proof)


@pytest.mark.parametrize(
    "wrong, inputs",
    [
        pytest.param(
            {"ensures": lambda n, result: result * result == n},
            r"n = \d+",
            id="ensures",
        ),
        pytest.param({"decreases": lambda r: r}, r"n = \d+", id="decreases"),
        pytest.param(
            {"requires": lambda: smt.BoolVal(True)}, r"n = -\d+", id="requires"
        ),
    ],
)
def test_wrong(wrong, inputs):
    good = {
        "requires": lambda n: n >= 0,
        "ensures": lambda n, result: result * result <= n,
    }
    with pytest.raises(ValueError, match=f"wrong for {inputs}"):
        suggest_invariant(arithmetic.isqrt, **good | wrong)


def test_refused():
    yes = {"requires": lambda: smt.BoolVal(True)}
    with pytest.raises(NotImplementedError, match="has 2 loops"):
        suggest_invariant(
            arithmetic.grid, **yes, ensures=lambda m, n, result: result == m * n
        )
    with pytest.raises(NotImplementedError, match="does not see into fact"):
        suggest_invariant(
            arithmetic.fact_iter,
            **yes,
            ensures=lambda n, result: result == arithmetic.fact(n),
        )
