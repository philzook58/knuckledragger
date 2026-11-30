"""Rational and irrational reals are both dense."""

from kdrag import Theorem, define
from kdrag.smt import Exists, ForAll, Ints, RealVal, Reals, ToInt, ToReal
import kdrag.theories.int as int_
import kdrag.theories.real as real

a, b, x = Reals("a b x")
m, n, p = Ints("m n p")


is_rational = define(
    "analysis.is_rational", [x], Exists([p, n], n > 0, ToReal(n) * x == ToReal(p))
)


@Theorem(ForAll([a, b], a < b, Exists(x, a < x, x < b, is_rational(x))))
def exists_rational_between(l):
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


root_two = real.sqrt(RealVal(2))


@Theorem(~is_rational(root_two))
def irrational_sqrt_two(l):
    l.unfold(is_rational)
    l.contra()
    ratio = l.have(Exists([p, n], n > 0, ToReal(n) * root_two == ToReal(p)), by=[])
    (numerator, denominator), _ = l.obtain(ratio)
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


@Theorem(ForAll([a, b], a < b, Exists(x, a < x, x < b, ~is_rational(x))))
def exists_irrational_between(l):
    a, b = l.fixes()
    l.intro()
    midpoint = (a + b) / 2
    rational = l.have(
        Exists(x, a < x, x < midpoint, is_rational(x)),
        by=[exists_rational_between(a, midpoint)],
    )
    base, facts = l.obtain(rational)
    _, _, rational = l.andE(facts)
    large = l.have(
        Exists(m, root_two < (b - midpoint) * ToReal(m)),
        by=[real.archimedes(b - midpoint, root_two)],
    )
    scale, _ = l.obtain(large)
    l.have(root_two >= 0, by=[real.sqrt_pos(RealVal(2))])
    l.have(scale > 0, by=[])
    point = base + root_two / ToReal(scale)
    l.exists(point)
    l.split()
    l.auto()
    l.auto()
    with l:
        other = l.contra()
        l.unfold(is_rational, at=rational)
        l.unfold(is_rational, at=other)
        left_ratio = l.have(Exists([p, n], n > 0, ToReal(n) * base == ToReal(p)), by=[])
        right_ratio = l.have(
            Exists([p, n], n > 0, ToReal(n) * point == ToReal(p)), by=[]
        )
        (p0, n0), _ = l.obtain(left_ratio)
        (r0, k0), _ = l.obtain(right_ratio)
        numerator, denominator = scale * (r0 * n0 - p0 * k0), k0 * n0
        l.have(ToReal(denominator) * root_two == ToReal(numerator), by=[])
        l.have(is_rational(root_two))
        with l:
            l.unfold(is_rational)
            l.exists(numerator, denominator)
            l.auto()
        l.auto(by=[irrational_sqrt_two])
