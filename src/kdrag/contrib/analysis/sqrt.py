"""Proved Babylonian bounds for the nonnegative square root."""

from kdrag import Lemma, prove
import kdrag.real as real
from kdrag.smt import And, ForAll, Reals

x, r, u = Reals("x r u")

_initial_bound = prove(ForAll([x, r], x >= 0, r >= 0, r * r == x, r <= x + 1))
_step = prove(
    ForAll(
        [x, r, u],
        x >= 0,
        r >= 0,
        r * r == x,
        u > 0,
        r <= u,
        And((u + x / u) / 2 > 0, r <= (u + x / u) / 2),
    )
)
_lower = prove(ForAll([x, r, u], x >= 0, r >= 0, r * r == x, u > 0, r <= u, x / u <= r))


def sqrt_bnd(n: int):
    """Prove the lower and upper bounds after n refinement steps, including x = 0."""
    goal = ForAll(
        x,
        x >= 0,
        And(
            real.sqrt_lower(n, x) <= real.sqrt(x), real.sqrt(x) <= real.sqrt_upper(x, n)
        ),
    )
    l = Lemma(goal)
    x0 = l.fix()
    l.intro()
    root = real.sqrt(x0)
    upper = x0 + 1
    l.have(root >= 0, by=[real.sqrt_pos(x0)])
    l.have(root * root == x0, by=[real.sqrt_square(x0)])
    l.have(And(upper > 0, root <= upper), by=[_initial_bound(x0, root)])
    for _ in range(n):
        step = _step(x0, root, upper)
        upper = (upper + x0 / upper) / 2
        l.have(And(upper > 0, root <= upper), by=[step])
    l.auto(by=[_lower(x0, root, upper)])
    return l.qed()
