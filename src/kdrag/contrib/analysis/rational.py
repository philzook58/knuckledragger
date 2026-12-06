"""Rational and irrational reals are both dense."""

from kdrag import Theorem, define
from kdrag.smt import Exists, ForAll, Ints, RealVal, Reals, ToInt, ToReal
import kdrag.theories.int as int_
import kdrag.theories.real as real

a, b, x, y = Reals("a b x y")
n, p = Ints("n p")


is_rational = define(
    "analysis.is_rational", [x], Exists([p, n], n > 0, ToReal(n) * x == ToReal(p))
)


@Theorem(ForAll([a, b], a < b, Exists(x, a < x, x < b, is_rational(x))))
def exists_rational_between(l):
    """Abbott 1.4.3. A sufficiently fine rational grid meets the interval."""
    a, b = l.fixes()
    l.intro()
    large = l.have(
        Exists(n, 1 < (b - a) * ToReal(n)), by=[real.archimedes(b - a, RealVal(1))]
    )
    denominator, _ = l.obtain(large)
    l.have(denominator > 0, by=[])
    numerator = ToInt(a * ToReal(denominator)) + 1
    point = ToReal(numerator) / ToReal(denominator)
    l.exists(point)
    l.split()
    l.auto()
    l.auto()
    l.unfold(is_rational)
    l.exists(numerator, denominator)
    l.auto()


@Theorem(ForAll(p, p * p % 2 == 0, p % 2 == 0))
def _even_of_even_square(l):
    p = l.fix()
    l.intro()
    l.contra()
    half = p / 2
    l.have(p == 2 * half + 1, by=[])
    l.have(p * p == 2 * (2 * half * (half + 1)) + 1, by=[])
    l.auto()


@Theorem(ForAll(n, n >= 0, ForAll(p, n > 0, p * p != 2 * n * n)))
def _no_square_twice_square(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat_strong)
    n = l.fix()
    _, smaller = l.intros()
    p = l.fix()
    l.intro()
    l.contra()
    l.have(p * p % 2 == 0, by=[])
    l.have(p % 2 == 0, by=[_even_of_even_square(p)])
    half_p = p / 2
    l.have(2 * half_p * half_p == n * n, by=[])
    l.have(n * n % 2 == 0, by=[])
    l.have(n % 2 == 0, by=[_even_of_even_square(n)])
    half_n = n / 2
    l.have(half_p * half_p == 2 * half_n * half_n, by=[])
    nonnegative = l.have(half_n >= 0, by=[])
    decreases = l.have(half_n < n, by=[])
    l.specialize(l.specialize(smaller, half_n, nonnegative, decreases), half_p)
    l.auto()
    l.auto()


root_two = real.sqrt(RealVal(2))


@Theorem(~is_rational(root_two))
def irrational_sqrt_two(l):
    """Abbott 1.1.1. Halving a hypothetical numerator and denominator descends."""
    l.unfold(is_rational)
    (numerator, denominator), _ = l.obtain(l.intro())
    l.have(root_two * root_two == 2, by=[real.sqrt_square(RealVal(2))])
    l.have(
        ToReal(numerator * numerator) == ToReal(2 * denominator * denominator), by=[]
    )
    l.have(numerator * numerator == 2 * denominator * denominator, by=[])
    nonnegative = l.have(denominator >= 0, by=[])
    l.specialize(
        l.specialize(_no_square_twice_square, denominator, nonnegative), numerator
    )
    l.auto()


@Theorem(ForAll([x, y], is_rational(x), is_rational(y), is_rational(x - y)))
def is_rational_sub(l):
    """Subtract rational reals using a common positive denominator."""
    x, y = l.fixes()
    left, right = l.intros()
    l.unfold(is_rational, at=left)
    l.unfold(is_rational, at=right)
    (p, n), _ = l.obtain(is_rational.defn(x).thm.arg(1))
    (q, m), _ = l.obtain(is_rational.defn(y).thm.arg(1))
    l.unfold(is_rational)
    l.exists(p * m - q * n, n * m)
    l.auto()


@Theorem(ForAll([a, b], a < b, Exists(x, a < x, x < b, ~is_rational(x))))
def exists_irrational_between(l):
    """Abbott 1.4.4 and Exercise 1.4.5. Translate a rational by √2."""
    a, b = l.fixes()
    l.intro()
    left, right = a - root_two, b - root_two
    rational = l.have(
        Exists(x, left < x, x < right, is_rational(x)),
        by=[exists_rational_between(left, right)],
    )
    base, _ = l.obtain(rational)
    point = base + root_two
    l.exists(point)
    l.split()
    l.auto()
    l.auto()
    l.auto(by=[is_rational_sub(point, base), irrational_sqrt_two])
