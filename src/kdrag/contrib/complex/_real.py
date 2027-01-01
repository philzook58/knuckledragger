"""Real arithmetic steps that z3 handles reliably only as standalone lemmas.

Instantiating these at exact terms keeps the nonlinear step out of larger
proof contexts. Names and premises follow mathlib.
"""

from kdrag import Theorem
from kdrag.smt import Exists, ForAll, Reals

a, b, c, d, x, m = Reals("a b c d x m")

mul_le_mul = ForAll([a, b, c, d], a >= 0, c >= 0, a <= b, c <= d, a * c <= b * d).by()
mul_le_mul_of_nonneg_left = ForAll([a, b, c], a >= 0, b <= c, a * b <= a * c).by()
mul_lt_mul_of_pos_right = ForAll([a, b, c], a < b, c > 0, a * c < b * c).by()


@Theorem(ForAll([x, m], x > 0, Exists(d, d * x == m)))
def exists_mul_eq(l):
    """A witness d = m / x, for proofs that should not divide inside a goal."""
    x, m = l.fixes()
    l.intro()
    l.exists(m / x)
    l.auto()
