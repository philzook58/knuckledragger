import math
import random
from fractions import Fraction

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib import bigint as big
from kdrag.contrib.wasm import WasmFunction, WasmTrap, native_decide

Z = smt.IntSort()
k, n, p, q = smt.Ints("k n p q")

fact = smt.Function("big_test.fact", Z, Z, Z)
fact = kd.define("big_test.fact", [n, p], smt.If(n <= 0, p, fact(n - 1, n * p)))
fib = smt.Function("big_test.fib", Z, Z, Z, Z)
fib = kd.define("big_test.fib", [n, p, q], smt.If(n <= 0, p, fib(n - 1, q, p + q)))
gcd = smt.Function("big_test.gcd", Z, Z, Z)
gcd = kd.define("big_test.gcd", [p, q], smt.If(q == 0, p, gcd(q, p % q)))
# The numerator of p/q + 1/k + ... + 1/n, in lowest terms
harmonic = smt.Function("big_test.harmonic", Z, Z, Z, Z, Z)
_g = gcd(p * k + q, q * k)
harmonic = kd.define(
    "big_test.harmonic",
    [k, n, p, q],
    smt.If(k > n, p, harmonic(k + 1, n, (p * k + q) / _g, (q * k) / _g)),
)


def test_operations_agree_with_python():
    rng = random.Random(0)

    def pick():
        bits = rng.choice([3, 31, 32, 62, 63, 64, 95, 200])
        value = rng.choice([rng.getrandbits(bits), 2**bits, 2**bits - 1])
        return rng.choice([value, -value])

    goals = []
    for _ in range(40):
        a, b = pick(), pick()
        x, y = big.literal(a), big.literal(b)
        goals += [big.add(x, y) == big.literal(a + b)]
        goals += [big.sub(x, y) == big.literal(a - b)]
        goals += [big.mul(x, y) == big.literal(a * b)]
        goals += [big.lt(x, y) == (a < b), big.eq(x, y) == (a == b)]
        if b != 0:
            r = a % abs(b)  # Int division in z3 is Euclidean
            goals += [big.div(x, y) == big.literal((a - r) // b)]
            goals += [big.mod(x, y) == big.literal(r)]
    native_decide(smt.And(goals))


def test_lifted_functions():
    big.bigint_decide(fact(300, 1) == math.factorial(300))
    a, b = 0, 1
    for _ in range(2000):
        a, b = b, a + b
    big.bigint_decide(fib(2000, 0, 1) == a)
    h = sum(Fraction(1, i) for i in range(1, 101))
    big.bigint_decide(harmonic(1, 100, 0, 1) == h.numerator)


def test_wrong_answer_is_rejected():
    with pytest.raises(ValueError, match="evaluates to False"):
        big.bigint_decide(fact(50, 1) == math.factorial(50) + 1)


def test_division_by_zero_traps():
    x, zero = big.literal(2**80), big.literal(0)
    with pytest.raises(WasmTrap):
        WasmFunction([], big.div(x, zero) == zero)()
