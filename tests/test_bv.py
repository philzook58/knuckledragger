"""The operators of `kdrag.bv` are those of z3."""

import functools
import itertools
import operator

import pytest

import kdrag as kd
import kdrag.bv as bv
import kdrag.smt as smt
from kdrag.bv import BV, BV1, BV8, BV16, BV32, BV64, BV128
from kdrag.contrib.reflect2 import reflect
from kdrag.kernel import subst, trans
from kdrag.smt import BV2Int, ForAll, Int2BV

WIDTHS = [cls.width for cls in (BV1, BV8, BV16, BV32, BV64, BV128)]
wrap = reflect(bv.wrap)


class BV4(BV):
    width = 4


class IntBlastSolver(smt.Solver):
    """z3 that treats bitvectors as ints modulo 2^w. By default it can't add signed 16-bit ones (#207)."""

    def check(self, *assumptions):
        old = smt.get_param("sat.smt"), smt.get_param("smt.bv.solver")
        smt.set_param("sat.smt", True)
        smt.set_param("smt.bv.solver", 2)
        try:
            return super().check(*assumptions)
        finally:
            smt.set_param("sat.smt", old[0])
            smt.set_param("smt.bv.solver", int(old[1]))


def prove(thm, **kwargs):
    return kd.prove(thm, solver=IntBlastSolver, **kwargs)


def sint(x):
    """`int(x)`"""
    return BV2Int(x, is_signed=True)


@pytest.mark.parametrize("w", WIDTHS)
def test_conversions(w):
    """`BV.wrap(n)` keeps `wrap(n)`, and that is the signed value of z3's `Int2BV`. So is `x.unsigned()`."""
    n, x = smt.Int("n"), smt.BitVec("x", w)
    size = smt.IntVal(2**w)
    prove(ForAll([n], sint(Int2BV(n, w)) == wrap(n, size)), by=[wrap.defn])
    prove(ForAll([x], Int2BV(sint(x), w) == x))
    prove(ForAll([x], BV2Int(x) == sint(x) % size))


def prove_mul(w):
    """Multiplication, by rewriting, since z3 is unreliable on the product of two signed values."""
    N = smt.IntVal(2**w)
    m, k, u, v, a, b = smt.Ints("m k u v a b")
    x, y = smt.BitVecs("x y", w)

    def sign(x):
        return smt.If(x < 0, smt.IntVal(1), smt.IntVal(0))

    def carry(u, v, a, b):
        return N * a * b - a * v - b * u

    signed = prove(ForAll([x], sint(x) == BV2Int(x) - N * sign(x)))
    expanded = (u - N * a) * (v - N * b) == u * v + N * carry(u, v, a, b)
    expand = kd.prove(ForAll([u, v, a, b], expanded))
    periodic = prove(ForAll([m, k], Int2BV(m + N * k, w) == Int2BV(m, w)))
    unsigned_mul = prove(ForAll([x, y], Int2BV(BV2Int(x) * BV2Int(y), w) == x * y))

    def worker(x, y, goal):
        ts = BV2Int(x), BV2Int(y), sign(x), sign(y)
        t, step1 = subst(goal.arg(0), [signed(x), signed(y)])
        t, step2 = subst(t, [expand(*ts)])
        step3 = periodic(ts[0] * ts[1], carry(*ts))
        return functools.reduce(trans, [step1, step2, step3, unsigned_mul(x, y)])

    return ForAll([x, y], Int2BV(sint(x) * sint(y), w) == x * y).fun(worker)


@pytest.mark.parametrize("w", WIDTHS)
def test_operators(w):
    """`self.wrap(op(int(self), int(other)))` is `op` on bitvectors, and comparisons are those of the ints."""
    x, y = smt.BitVecs("x y", w)
    for op in (operator.add, operator.sub):
        prove(ForAll([x, y], Int2BV(op(sint(x), sint(y)), w) == op(x, y)))
    prove_mul(w)
    for op in (operator.neg, lambda x: smt.If(x >= 0, x, -x)):
        prove(ForAll([x], Int2BV(op(sint(x)), w) == op(x)))
    prove(ForAll([x], Int2BV(-sint(x) - 1, w) == ~x))  # Python's `~` on ints
    for op in (operator.eq, operator.lt, operator.le):
        prove(ForAll([x, y], op(sint(x), sint(y)) == op(x, y)))
    prove(ForAll([x, y], (BV2Int(x) < BV2Int(y)) == smt.ULT(x, y)))


OPS = {
    "+": operator.add,
    "-": operator.sub,
    "*": operator.mul,
    "&": operator.and_,
    "|": operator.or_,
    "^": operator.xor,
    "<<": operator.lshift,
    ">>": operator.rshift,
}


def value(t) -> int:
    return smt.simplify(t).as_signed_long()


@pytest.mark.parametrize("op", OPS.values(), ids=OPS)
def test_every_bv4(op):
    """Also the operators that ints in z3 do not have."""
    for a, b in itertools.product(range(-8, 8), repeat=2):
        x, y = BV4(a), BV4(b)
        want = value(op(smt.BitVecVal(a, 4), smt.BitVecVal(b, 4)))
        for got in (op(x, y), op(x, b), op(a, y)):  # an int on either side
            assert type(got) is BV4 and got == want, (x, y)
        assert x.lshr(y) == value(smt.LShR(smt.BitVecVal(a, 4), smt.BitVecVal(b, 4)))


def test_out_of_range():
    """Only the results of operators wrap."""
    for v in (-129, 128, 2**70):
        makes = [BV8, lambda v: BV8(1) + v, lambda v: v * BV8(1), lambda v: BV8(1) << v]
        for make in makes:
            with pytest.raises(OverflowError, match="does not fit in BV8"):
                make(v)
        assert BV8.wrap(v) == value(smt.BitVecVal(v, 8))
    with pytest.raises(TypeError):
        BV8(1.5)  # type: ignore[ty:invalid-argument-type]


def test_errors():
    for op in OPS.values():
        with pytest.raises(TypeError, match="different widths"):
            op(BV8(1), BV16(1))
    x = smt.BitVec("x", 8)
    assert (BV8(1) + x).eq(1 + x) and (x + BV8(-1)).eq(x + -1)
    assert smt.sort_of(BV4).eq(smt.BitVecSort(4))
    with pytest.raises(NotImplementedError):
        smt.sort_of(BV)
