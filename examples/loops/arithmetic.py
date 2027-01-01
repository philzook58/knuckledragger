"""Loops on integers"""

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from examples.loops.loop_rule import loop_rule, partial_rule
from kdrag.contrib.reflect2 import reflect
from kdrag.smt import And, ForAll

a, b, d, k, m, n, q = smt.Ints("a b d k m n q")


@reflect
def divide(n: int, d: int) -> tuple[int, int]:
    q, r = 0, n
    while r >= d:
        q, r = q + 1, r - d
    return q, r


divide_loop = loop_rule(
    divide,
    inv=lambda d, r: And(d > 0, r >= 0),
    post=lambda d, q, r, result: And(
        result.q * d + result.r == q * d + r, 0 <= result.r, result.r < d
    ),
    decreases=lambda r: r,
)
quot, rem = divide(n, d)[0], divide(n, d)[1]
divide_correct = kd.prove(
    ForAll([n, d], n >= 0, d > 0, And(n == quot * d + rem, 0 <= rem, rem < d)),
    by=[divide.defn, divide_loop],
)


# Loops with an accumulator, against recursive functions


@reflect
def fact(n: int) -> int:
    return 1 if n <= 0 else n * fact(n - 1)


@reflect
def fact_iter(n: int) -> int:
    acc = 1
    while n > 0:
        acc = acc * n
        n = n - 1
    return acc


fact_loop = loop_rule(
    fact_iter,
    post=lambda n, acc, result: result.acc == acc * fact(n),
    decreases=lambda n: n,
    by=lambda n: [fact.defn(n)],
)
fact_correct = kd.prove(
    ForAll([n], fact_iter(n) == fact(n)), by=[fact_iter.defn, fact_loop]
)


@reflect
def fib(n: int) -> int:
    return n if n <= 1 else fib(n - 1) + fib(n - 2)


@reflect
def fib_iter(n: int) -> int:
    a, b = 0, 1
    for i in range(n):
        a, b = b, a + b
    return a


# Here the invariant does need to say what was done so far
fib_loop = loop_rule(
    fib_iter,
    inv=lambda a, b, i, i_stop: And(0 <= i, i <= i_stop, a == fib(i), b == fib(i + 1)),
    post=lambda i_stop, result: result.a == fib(i_stop),
    decreases=lambda i, i_stop: i_stop - i,
    by=lambda i: [fib.defn(i + 2)],
)
fib_correct = kd.prove(
    ForAll([n], n >= 0, fib_iter(n) == fib(n)),
    by=[fib_iter.defn, fib_loop, fib.defn(smt.IntVal(0)), fib.defn(smt.IntVal(1))],
)


@reflect
def isqrt(n: int) -> int:
    r = 0
    while (r + 1) * (r + 1) <= n:
        r = r + 1
    return r


isqrt_loop = loop_rule(
    isqrt,
    inv=lambda n, r: And(r >= 0, r * r <= n),
    post=lambda n, result: And(
        result.r * result.r <= n, n < (result.r + 1) * (result.r + 1)
    ),
    decreases=lambda n, r: n - r,
)
isqrt_correct = kd.prove(
    ForAll(
        [n], n >= 0, And(isqrt(n) * isqrt(n) <= n, n < (isqrt(n) + 1) * (isqrt(n) + 1))
    ),
    by=[isqrt.defn, isqrt_loop],
)


# Halving


@reflect
def times(a: int, b: int) -> int:
    acc = 0
    while b > 0:
        if b % 2 == 1:
            acc = acc + a
        a, b = a + a, b // 2
    return acc


times_loop = loop_rule(
    times,
    inv=lambda b: b >= 0,
    post=lambda a, b, acc, result: result.acc == acc + a * b,
    decreases=lambda b: b,
)
times_correct = kd.prove(
    ForAll([a, b], b >= 0, times(a, b) == a * b), by=[times.defn, times_loop]
)


@reflect
def power(n: int, a: int) -> int:  # n first, since that is what decreases
    return 1 if n <= 0 else a * power(n - 1, a)


@reflect
def power_iter(a: int, n: int) -> int:
    acc = 1
    while n > 0:
        if n % 2 == 1:
            acc = acc * a
        a, n = a * a, n // 2
    return acc


@kd.Theorem(ForAll([k], k >= 0, ForAll([a], power(k, a * a) == power(2 * k, a))))
def power_square(l):
    k = l.fix()
    l.intro()
    l.induct(k, using=int_.induct_nat)
    a = l.fix()
    l.auto(by=[power.defn(smt.IntVal(0), a * a), power.defn(2 * smt.IntVal(0), a)])
    k = l.fix()
    l.intros()
    a = l.fix()
    p = power(2 * k, a)
    l.have(power(k, a * a) == p, by=[])
    l.have(power(k + 1, a * a) == (a * a) * p, by=[power.defn(k + 1, a * a)])
    l.have(
        power(2 * (k + 1), a) == a * (a * p),
        by=[power.defn(2 * (k + 1), a), power.defn(2 * k + 1, a)],
    )
    l.auto()
    l.auto()


# One halving, with the accumulator, so that the loop has no nonlinear arithmetic left to do
@kd.Theorem(
    ForAll(
        [n, a, m],
        n > 0,
        smt.If(n % 2 == 1, m * a, m) * power(n / 2, a * a) == m * power(n, a),
    )
)
def power_halve(l):
    n, a, m = l.fixes()
    l.intro()
    p = power(2 * (n / 2), a)
    l.have(power(n / 2, a * a) == p, by=[power_square(n / 2)])
    l.have(power(n, a) == smt.If(n % 2 == 1, a * p, p), by=[power.defn(n, a)])
    l.auto()


power_loop = loop_rule(
    power_iter,
    inv=lambda n: n >= 0,
    post=lambda a, n, acc, result: result.acc == acc * power(n, a),
    decreases=lambda n: n,
    by=lambda a, n, acc: [power_halve(n, a, acc), power.defn(n, a)],
)
power_correct = kd.prove(
    ForAll([a, n], n >= 0, power_iter(a, n) == power(n, a)),
    by=[power_iter.defn, power_loop],
)


# A nested loop. The outer proof uses the inner one.


@reflect
def grid(m: int, n: int) -> int:
    c = 0
    for i in range(m):
        for j in range(n):
            c += 1
    return c


grid_inner = loop_rule(
    grid,
    loop=1,
    inv=lambda j, j_stop: And(0 <= j, j <= j_stop),
    post=lambda c, j, j_stop, result: result.c == c + j_stop - j,
    decreases=lambda j, j_stop: j_stop - j,
)
grid_outer = loop_rule(
    grid,
    inv=lambda i, i_stop, n: And(0 <= i, i <= i_stop, n >= 0),
    post=lambda c, i, i_stop, n, result: result.c == c + (i_stop - i) * n,
    decreases=lambda i, i_stop: i_stop - i,
    by=[grid_inner],
)
grid_correct = kd.prove(
    ForAll([m, n], m >= 0, n >= 0, grid(m, n) == m * n), by=[grid.defn, grid_outer]
)


# gcd: the result has the same divisors as the inputs

divides = kd.define("divides", [d, n], smt.Exists([k], n == d * k))
mul_zero = kd.prove(ForAll([d], d * 0 == 0))
divides_zero = kd.prove(ForAll([d], divides(d, 0)), by=[divides.defn, mul_zero])


@kd.Theorem(ForAll([d, a, b, q], divides(d, b), divides(d, a), divides(d, a + b * q)))
def divides_add_mul(l):
    d, a, b, q = l.fixes()
    l.unfold(divides)
    l.intro()
    l.intro()
    k1, _ = l.obtain(-2)
    k2, _ = l.obtain(-1)
    l.exists(k2 + k1 * q)
    l.auto()


# d comes last, so that these can be used at a and b for every d


@kd.Theorem(
    ForAll([a, b], ForAll([d], divides(d, b), divides(d, a - b) == divides(d, a)))
)
def divides_sub(l):
    a, b = l.fixes()
    d = l.fix()
    one = smt.IntVal(1)
    l.auto(by=[divides_add_mul(d, a, b, -one), divides_add_mul(d, a - b, b, one)])


@kd.Theorem(
    ForAll(
        [a, b], b > 0, ForAll([d], divides(d, b), divides(d, a % b) == divides(d, a))
    )
)
def divides_mod(l):
    a, b = l.fixes()
    l.intro()
    d = l.fix()
    l.intro()
    l.have(And(a % b == a + b * (-(a / b)), a == a % b + b * (a / b)), by=[])
    l.auto(by=[divides_add_mul(d, a, b, -(a / b)), divides_add_mul(d, a % b, b, a / b)])


def same_divisors(a, b, result):
    return ForAll([d], divides(d, result.a) == And(divides(d, a), divides(d, b)))


@reflect
def gcd_sub(a: int, b: int) -> int:
    while a != b:
        if a > b:
            a = a - b
        else:
            b = b - a
    return a


gcd_sub_loop = loop_rule(
    gcd_sub,
    inv=lambda a, b: And(a > 0, b > 0),
    post=same_divisors,
    decreases=lambda a, b: a + b,
    by=lambda a, b: [divides_sub(a, b), divides_sub(b, a)],
)
gcd_sub_correct = kd.prove(
    ForAll(
        [a, b, d],
        a > 0,
        b > 0,
        divides(d, gcd_sub(a, b)) == And(divides(d, a), divides(d, b)),
    ),
    by=[gcd_sub.defn, gcd_sub_loop],
)


@reflect
def gcd(a: int, b: int) -> int:
    while b != 0:
        a, b = b, a % b
    return a


gcd_loop = loop_rule(
    gcd,
    inv=lambda a, b: And(a >= 0, b >= 0),
    post=same_divisors,
    decreases=lambda b: b,
    by=lambda a, b: [divides_mod(a, b), divides_zero],
)
gcd_correct = kd.prove(
    ForAll(
        [a, b, d],
        a >= 0,
        b >= 0,
        divides(d, gcd(a, b)) == And(divides(d, a), divides(d, b)),
    ),
    by=[gcd.defn, gcd_loop],
)


# Nobody knows what decreases here


@reflect
def collatz(n: int) -> int:
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
    return n


collatz_partial = partial_rule(
    collatz, inv=lambda n: n >= 1, post=lambda result: result.n == 1
)
