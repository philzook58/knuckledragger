"""
Integers as bit streams: `of_int(a)` is the two's complement expansion of `a`.

`test_bit(a, n)` is Rocq's `Z.testbit` and Python's `(a >> n) & 1`, False for
negative n. `of_int` is an injective ring embedding of the integers into the
2-adic integers: it sends `+`, `-` and Python's `~a == -a - 1` to the stream
operations.
"""

from kdrag import Theorem, define, prove
from kdrag.smt import (
    Abs,
    And,
    BoolSort,
    ForAll,
    Function,
    If,
    IntSort,
    IntVal,
    Ints,
    Not,
    Or,
    Xor,
)

from kdrag.contrib.bitvec.bitstream import (
    add,
    add_assoc,
    add_comm,
    add_neg_cancel,
    add_zero,
    c,
    carry,
    get_adc,
    get_not,
    get_one,
    get_ones,
    get_shl,
    get_zero,
    mk,
    n,
    neg,
    one,
    ones,
    shr,
    sub_eq_add_neg,
    sub_self,
    wf,
    wf_adc,
    x,
    y,
    zero,
    zero_shl,
)

a, b, k = Ints("a b k")

test_bit = Function("test_bit", IntSort(), IntSort(), BoolSort())
test_bit = define(
    "test_bit",
    [a, n],
    If(n < 0, False, If(n == 0, a % 2 == 1, test_bit(a / 2, n - 1))),
)
of_int = define("BitStream.of_int", [a], mk(lambda i: test_bit(a, i)))

get_of_int = prove(
    ForAll([a, n], of_int(a)[n] == test_bit(a, n)), by=[of_int.defn, test_bit.defn]
)
wf_of_int = prove(ForAll([a], wf(of_int(a))), by=[get_of_int, test_bit.defn, wf.defn])
test_bit_succ = ForAll([a, n], n >= 0, test_bit(a, n + 1) == test_bit(a / 2, n)).fun(
    lambda a, n, goal: goal.by(test_bit.defn(a, n + 1))
)


@Theorem(ForAll([n], And(Not(test_bit(0, n)), test_bit(-1, n) == (n >= 0))))
def test_bit_zero_neg_one(l):
    """0 has no bits set and -1 has every bit set (0 / 2 == 0, -1 / 2 == -1)."""
    n = l.fix()
    l.induct(n)
    l.auto(by=[test_bit.defn])
    l.auto(by=[test_bit.defn])
    l.auto(by=[test_bit.defn])


of_int_zero = prove(of_int(0) == zero, by=[get_of_int, get_zero, test_bit_zero_neg_one])
of_int_neg_one = prove(
    of_int(-1) == ones, by=[get_of_int, get_ones, test_bit_zero_neg_one]
)
of_int_one = prove(
    of_int(1) == one, by=[get_of_int, get_one, test_bit.defn, test_bit_zero_neg_one]
)


# The next two compare bit n through ground instances at n. Leaving z3 to
# instantiate test_bit.defn timed out under some random seeds.
@Theorem(ForAll([a], of_int(2 * a) == of_int(a) << 1))
def of_int_two_mul(l):
    a = l.fix()
    bits = ForAll([n], of_int(2 * a)[n] == (of_int(a) << 1)[n]).fun(
        lambda n, goal: goal.by(
            get_of_int(2 * a, n),
            get_shl(of_int(a), 1, n),
            get_of_int(a, n - 1),
            test_bit.defn(2 * a, n),
        )
    )
    l.auto(by=[bits])


@Theorem(ForAll([a], of_int(a / 2) == of_int(a) >> 1))
def of_int_ediv_two(l):
    a = l.fix()
    bits = ForAll([n], of_int(a / 2)[n] == (of_int(a) >> 1)[n]).fun(
        lambda n, goal: goal.by(
            get_of_int(a / 2, n),
            shr.defn(of_int(a), 1),
            get_shl(of_int(a), -1, n),
            get_of_int(a, n + 1),
            test_bit_succ(a, n),
            test_bit.defn(a / 2, n),
        )
    )
    l.auto(by=[bits])


ediv_two_not = prove(ForAll([a], (-a - 1) / 2 == -(a / 2) - 1))


@Theorem(
    ForAll([n], ForAll([a], test_bit(-a - 1, n) == And(n >= 0, Not(test_bit(a, n)))))
)
def test_bit_not(l):
    """-a - 1 is odd exactly when a is even, and (-a - 1) / 2 == -(a / 2) - 1."""
    n = l.fix()
    l.induct(n)
    l.auto(by=[test_bit.defn])
    l.auto(by=[test_bit.defn])
    n = l.fix()
    l.intro()
    ih = l.intro()
    a = l.fix()
    l.specialize(ih, a / 2)
    l.auto(by=[test_bit_succ, ediv_two_not])


of_int_not = prove(
    ForAll([a], of_int(-a - 1) == ~of_int(a)), by=[get_of_int, get_not, test_bit_not]
)


def _maj(p, q, r):
    return Or(And(p, q), And(p, r), And(q, r))


def _b2i(p):
    return If(p, IntVal(1), IntVal(0))


@Theorem(
    ForAll(
        [x, y, c, n],
        n >= 0,
        carry(n + 1, x, y, c) == carry(n, x >> 1, y >> 1, _maj(x[0], y[0], c)),
    )
)
def carry_succ_shr(l):
    """The carry into bit n + 1 is the carry into bit n of the streams shifted down by one."""
    x, y, c, n = l.fixes()
    l.induct(n)
    l.auto()
    l.auto(by=[carry.defn])
    l.fix()
    l.auto(by=[carry.defn, shr.defn, get_shl])


@Theorem(
    ForAll(
        [n],
        ForAll(
            [a, b, c],
            n >= 0,
            test_bit(a + b + _b2i(c), n)
            == Xor(
                Xor(test_bit(a, n), test_bit(b, n)), carry(n, of_int(a), of_int(b), c)
            ),
        ),
    )
)
def test_bit_add(l):
    """Schoolbook addition of the binary expansions, peeling off bit 0."""
    n = l.fix()
    l.induct(n)
    l.auto()
    l.auto(by=[test_bit.defn, carry.defn])
    n = l.fix()
    l.intro()
    ih = l.intro()
    a, b, c = l.fixes()
    l.intro()
    c1 = _maj(test_bit(a, 0), test_bit(b, 0), c)
    # (a + b + c) / 2 == a / 2 + b / 2 + (carry out of bit 0)
    l.have((a + b + _b2i(c)) / 2 == a / 2 + b / 2 + _b2i(c1), by=[test_bit.defn])
    l.have(
        carry(n + 1, of_int(a), of_int(b), c)
        == carry(n, of_int(a / 2), of_int(b / 2), c1),
        by=[
            carry_succ_shr(of_int(a), of_int(b), c, n),
            of_int_ediv_two(a),
            of_int_ediv_two(b),
            get_of_int(a, 0),
            get_of_int(b, 0),
        ],
    )
    l.specialize(ih, a / 2, b / 2, c1)
    l.auto(by=[test_bit_succ])


of_int_add = prove(
    ForAll([a, b], of_int(a + b) == of_int(a) + of_int(b)),
    by=[of_int.defn, get_of_int, add.defn, get_adc, test_bit_add],
)


@Theorem(ForAll([a], of_int(-a) == -of_int(a)))
def of_int_neg(l):
    """Inverses are unique: of_int(-a) = of_int(-a) + (of_int(a) + -of_int(a)) = -of_int(a)."""
    a = l.fix()
    u, v = of_int(a), of_int(-a)
    l.have(v + u == zero, by=[of_int_add(-a, a), of_int_zero])
    l.have(v == v + (u + -u), by=[add_neg_cancel, add_zero, wf_of_int])
    l.have(v + (u + -u) == (v + u) + -u, by=[add_assoc])
    l.have(zero + -u == -u, by=[add_comm, add_zero, neg.defn, wf_adc])
    l.auto()


@Theorem(ForAll([a, b], of_int(a - b) == of_int(a) - of_int(b)))
def of_int_sub(l):
    a, b = l.fixes()
    l.have(of_int(a - b) == of_int(a) + of_int(-b), by=[of_int_add(a, -b)])
    l.auto(by=[of_int_neg(b), sub_eq_add_neg])


@Theorem(ForAll([k], ForAll([a], k >= 0, Abs(a) <= k, of_int(a) == zero, a == 0)))
def eq_zero_of_of_int_eq_zero(l):
    """If every bit of a is 0, then a is even and every bit of a / 2 is 0."""
    k = l.fix()
    l.induct(k)
    l.auto()
    l.auto()
    k = l.fix()
    l.intro()
    ih = l.intro()
    a = l.fix()
    l.intros()
    l.have(a % 2 == 0, by=[get_of_int(a, 0), get_zero, test_bit.defn])
    l.have(of_int(a / 2) == zero, by=[of_int_ediv_two, shr.defn, zero_shl])
    l.specialize(ih, a / 2)
    l.auto()


@Theorem(ForAll([a, b], of_int(a) == of_int(b), a == b))
def of_int_injective(l):
    a, b = l.fixes()
    l.intro()
    l.have(of_int(a - b) == zero, by=[of_int_sub(a, b), sub_self])
    l.auto(by=[eq_zero_of_of_int_eq_zero(Abs(a - b), a - b)])
