"""Finite complex polynomials and their derivative (Bak & Newman §2.1)."""

from kdrag import Complex, Theorem, define
from kdrag.smt import Consts, Exists, ForAll, Function, If, IntSort, Ints, Lambda
import kdrag.theories.int as int_
from kdrag.contrib.complex import cseq
from kdrag.contrib.complex.basic import add, mul, sub
from kdrag.contrib.complex.cont import (
    cont_on,
    cont_on_add,
    cont_on_const,
    cont_on_id,
    cont_on_mul,
    f,
)
from kdrag.contrib.complex.deriv import (
    has_deriv_at,
    has_deriv_at_of_factorization,
    plane,
)
from kdrag.contrib.complex.topology import A, x, y, z, zero

a = cseq.a
n, i = Ints("n i")
c, u, v, q = Consts("c u v q", Complex)


def tail(a):
    return Lambda(i, a[i + 1])


# The first n coefficients are in ascending order, starting with the constant.
eval_poly = Function("CPoly.eval", cseq.CSeq, IntSort(), Complex, Complex)
eval_poly = define(
    "CPoly.eval", [a, n, z], If(n <= 0, zero, a[0] + z * eval_poly(tail(a), n - 1, z))
)
divided_difference = Function(
    "CPoly.divided_difference", cseq.CSeq, IntSort(), Complex, Complex, Complex
)
divided_difference = define(
    "CPoly.divided_difference",
    [a, n, x, y],
    If(
        n <= 0,
        zero,
        eval_poly(tail(a), n - 1, y) + x * divided_difference(tail(a), n - 1, x, y),
    ),
)

is_polynomial = define(
    "CFun.is_polynomial",
    [f],
    Exists([a, n], n >= 0, f == Lambda(z, eval_poly(a, n, z))),
)


def derivative_eval(a, n, z):
    """Evaluate the formal derivative by the differentiated Horner recurrence."""
    return divided_difference(a, n, z, z)


@Theorem(ForAll([a, z], eval_poly(a, 0, z) == zero))
def eval_zero(l):
    a, z = l.fixes()
    l.auto(by=[eval_poly.defn(a, 0, z)])


@Theorem(
    ForAll(
        [a, n, z], n >= 0, eval_poly(a, n + 1, z) == a[0] + z * eval_poly(tail(a), n, z)
    )
)
def eval_succ(l):
    a, n, z = l.fixes()
    l.intro()
    l.auto(by=[eval_poly.defn(a, n + 1, z)])


@Theorem(ForAll([a, x, y], divided_difference(a, 0, x, y) == zero))
def divided_difference_zero(l):
    a, x, y = l.fixes()
    l.auto(by=[divided_difference.defn(a, 0, x, y)])


@Theorem(
    ForAll(
        [a, n, x, y],
        n >= 0,
        divided_difference(a, n + 1, x, y)
        == eval_poly(tail(a), n, y) + x * divided_difference(tail(a), n, x, y),
    )
)
def divided_difference_succ(l):
    a, n, x, y = l.fixes()
    l.intro()
    l.auto(by=[divided_difference.defn(a, n + 1, x, y)])


@Theorem(
    ForAll(
        [c, x, y, u, v, q],
        u - v == q * (y - x),
        (c + y * u) - (c + x * v) == (u + x * q) * (y - x),
    )
)
def _horner_increment(l):
    c, x, y, u, v, q = l.fixes()
    factor = l.intro()
    left = (c + y * u) - (c + x * v)
    l.have(left == u * (y - x) + x * (u - v))
    with l:
        l.clear(factor)
        l.unfold(add, sub, mul)
        l.auto()
    l.have((u + x * q) * (y - x) == u * (y - x) + x * (q * (y - x)))
    with l:
        l.clear(factor)
        l.unfold(add, sub, mul)
        l.auto()
    l.auto()


@Theorem(
    ForAll(
        n,
        n >= 0,
        ForAll(
            [a, x, y],
            eval_poly(a, n, y) - eval_poly(a, n, x)
            == divided_difference(a, n, x, y) * (y - x),
        ),
    )
)
def eval_sub_eq_divided_difference(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        a, x, y = l.fixes()
        l.auto(
            by=[
                eval_zero(a, x),
                eval_zero(a, y),
                divided_difference_zero(a, x, y),
                sub.defn(zero, zero),
                mul.defn(zero, y - x),
            ]
        )
    with l:
        n = l.fix()
        _, induction = l.intros()
        a, x, y = l.fixes()
        lower = tail(a)
        u, v = eval_poly(lower, n, y), eval_poly(lower, n, x)
        q = divided_difference(lower, n, x, y)
        l.specialize(induction, lower, x, y)
        l.auto(
            by=[
                eval_succ(a, n, x),
                eval_succ(a, n, y),
                divided_difference_succ(a, n, x, y),
                _horner_increment(a[0], x, y, u, v, q),
            ]
        )


@Theorem(ForAll(n, n >= 0, ForAll([a, A], cont_on(Lambda(z, eval_poly(a, n, z)), A))))
def eval_cont_on(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        a, A = l.fixes()
        l.have(Lambda(z, eval_poly(a, 0, z)) == Lambda(z, zero))
        with l:
            l.ext()
            point = l.fix()
            l.auto(by=[eval_zero(a, point)])
        l.auto(by=[cont_on_const(A, zero)])
    with l:
        n = l.fix()
        _, induction = l.intros()
        a, A = l.fixes()
        lower = tail(a)
        identity = Lambda(z, z)
        rest = Lambda(z, eval_poly(lower, n, z))
        product = Lambda(z, z * rest[z])
        l.specialize(induction, lower, A)
        l.have(cont_on(product, A), by=[cont_on_id(A), cont_on_mul(identity, rest, A)])
        l.have(Lambda(z, eval_poly(a, n + 1, z)) == Lambda(z, a[0] + product[z]))
        with l:
            l.ext()
            point = l.fix()
            l.auto(by=[eval_succ(a, n, point)])
        l.auto(by=[cont_on_const(A, a[0]), cont_on_add(Lambda(z, a[0]), product, A)])


@Theorem(
    ForAll(
        n,
        n >= 0,
        ForAll([a, x, A], cont_on(Lambda(y, divided_difference(a, n, x, y)), A)),
    )
)
def divided_difference_cont_on(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    with l:
        a, x, A = l.fixes()
        l.have(Lambda(y, divided_difference(a, 0, x, y)) == Lambda(y, zero))
        with l:
            l.ext()
            point = l.fix()
            l.auto(by=[divided_difference_zero(a, x, point)])
        l.auto(by=[cont_on_const(A, zero)])
    with l:
        n = l.fix()
        nonnegative, induction = l.intros()
        a, x, A = l.fixes()
        lower = tail(a)
        constant = Lambda(y, x)
        rest = Lambda(y, divided_difference(lower, n, x, y))
        polynomial = Lambda(y, eval_poly(lower, n, y))
        product = Lambda(y, x * rest[y])
        l.specialize(induction, lower, x, A)
        l.specialize(eval_cont_on, n, nonnegative, lower, A)
        l.have(
            cont_on(product, A),
            by=[cont_on_const(A, x), cont_on_mul(constant, rest, A)],
        )
        l.have(
            Lambda(y, divided_difference(a, n + 1, x, y))
            == Lambda(y, polynomial[y] + product[y])
        )
        with l:
            l.ext()
            point = l.fix()
            l.auto(by=[divided_difference_succ(a, n, x, point)])
        l.auto(by=[cont_on_add(polynomial, product, A)])


@Theorem(
    ForAll(
        [a, n, x],
        n >= 0,
        has_deriv_at(Lambda(z, eval_poly(a, n, z)), derivative_eval(a, n, x), x),
    )
)
def has_deriv_at_eval(l):
    """Finite polynomials are complex differentiable at every point."""
    a, n, x = l.fixes()
    nonnegative = l.intro()
    polynomial = Lambda(z, eval_poly(a, n, z))
    factor = Lambda(y, divided_difference(a, n, x, y))
    l.specialize(divided_difference_cont_on, n, nonnegative, a, x, plane)
    l.have(ForAll(y, polynomial[y] - polynomial[x] == factor[y] * (y - x)))
    with l:
        point = l.fix()
        l.specialize(eval_sub_eq_divided_difference, n, nonnegative, a, x, point)
        l.auto()
    l.auto(
        by=[
            cont_on.defn(factor, plane),
            has_deriv_at_of_factorization(polynomial, factor, x),
        ]
    )
