"""
Bit streams `Int -> Bool`: arbitrary-width bitvectors as 2-adic integers.

A `BitStream` wraps an array `val : Int -> Bool`, and `x[i]` is bit `i`. In a
well-formed stream (`wf`) the bits at negative indices are False, as for Rocq's
`Z.testbit`. A negative number has all its high bits True, as in Python, so
`ones` (all bits True) is -1.

Every operation except the right shift is causal: bit `i` of the result reads
only bits `0..i` of the operands. A width-w bitvector is the low w bits of a
stream, `trunc(w, x)`, and a causal width-w operation is the stream operation
followed by `trunc(w, _)`. A width-w logical right shift truncates first:
`trunc(w, x) >> n`.

Every operation returns a well-formed stream, whatever its arguments, and reads
its arguments only at nonnegative indices. Only laws with a bare variable on one
side, like `x + zero == x`, need the hypothesis `wf(x)`.

Proofs go through the bit lemmas `get_*` (Lean's `BitVec.getElem_*`) and z3's
array extensionality rather than through the definitions.
"""

import kdrag as kd
from kdrag import Theorem, define, prove
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Bools,
    Consts,
    ForAll,
    Function,
    If,
    Int,
    IntSort,
    IntVal,
    Ints,
    Lambda,
    Not,
    Or,
    Xor,
)

BitStream = kd.NewType("BitStream", ArraySort(IntSort(), BoolSort()))
x, y, z = Consts("x y z", BitStream)
n, m, w = Ints("n m w")
c, d = Bools("c d")

kd.notation.getitem.register(BitStream, lambda x, k: x.val[k])

# Bound variable of every stream lambda. Definitions below never take an argument named i.
i = Int("i")


def mk(body) -> kd.smt.DatatypeRef:
    """The stream whose bit i is `body(i)` for i >= 0 and False below 0."""
    return BitStream(Lambda(i, And(i >= 0, body(i))))


wf = define("BitStream.wf", [x], ForAll([i], i < 0, Not(x[i])))


@Theorem(ForAll([x, y], wf(x), wf(y), ForAll([i], i >= 0, x[i] == y[i]), x == y))
def ext(l):
    """Well-formed streams with the same bits are equal."""
    x, y = l.fixes()
    l.unfold(wf)
    l.auto()


zero = kd.define_const("BitStream.zero", mk(lambda i: False))
ones = kd.define_const("BitStream.ones", mk(lambda i: True))
one = kd.define_const("BitStream.one", mk(lambda i: i == 0))

# Bitwise operations are pointwise.
invert = kd.notation.invert.define([x], mk(lambda i: Not(x[i])))
and_ = kd.notation.and_.define([x, y], mk(lambda i: And(x[i], y[i])))
or_ = kd.notation.or_.define([x, y], mk(lambda i: Or(x[i], y[i])))
xor = kd.notation.xor.define([x, y], mk(lambda i: Xor(x[i], y[i])))

# kdrag adds ExprRef.__getitem__ at runtime, which ty cannot see.
get_zero = prove(ForAll([n], Not(zero[n])), by=[zero.defn])  # type: ignore[ty:not-subscriptable]
get_ones = prove(ForAll([n], ones[n] == (n >= 0)), by=[ones.defn])  # type: ignore[ty:not-subscriptable]
get_one = prove(ForAll([n], one[n] == (n == 0)), by=[one.defn])  # type: ignore[ty:not-subscriptable]
get_not = prove(ForAll([x, n], (~x)[n] == And(n >= 0, Not(x[n]))), by=[invert.defn])
get_and = prove(
    ForAll([x, y, n], (x & y)[n] == And(n >= 0, x[n], y[n])), by=[and_.defn]
)
get_or = prove(
    ForAll([x, y, n], (x | y)[n] == And(n >= 0, Or(x[n], y[n]))), by=[or_.defn]
)
get_xor = prove(
    ForAll([x, y, n], (x ^ y)[n] == And(n >= 0, Xor(x[n], y[n]))), by=[xor.defn]
)

_bits = [get_zero, get_ones, get_not, get_and, get_or, get_xor, wf.defn]
and_comm = prove(ForAll([x, y], x & y == y & x), by=_bits)
and_assoc = prove(ForAll([x, y, z], (x & y) & z == x & (y & z)), by=_bits)
and_self = prove(ForAll([x], wf(x), x & x == x), by=_bits)
and_ones = prove(ForAll([x], wf(x), x & ones == x), by=_bits)
and_zero = prove(ForAll([x], x & zero == zero), by=_bits)
or_comm = prove(ForAll([x, y], x | y == y | x), by=_bits)
or_assoc = prove(ForAll([x, y, z], (x | y) | z == x | (y | z)), by=_bits)
or_self = prove(ForAll([x], wf(x), x | x == x), by=_bits)
or_zero = prove(ForAll([x], wf(x), x | zero == x), by=_bits)
or_ones = prove(ForAll([x], x | ones == ones), by=_bits)
xor_comm = prove(ForAll([x, y], x ^ y == y ^ x), by=_bits)
xor_assoc = prove(ForAll([x, y, z], (x ^ y) ^ z == x ^ (y ^ z)), by=_bits)
xor_self = prove(ForAll([x], x ^ x == zero), by=_bits)
xor_zero = prove(ForAll([x], wf(x), x ^ zero == x), by=_bits)
not_not = prove(ForAll([x], wf(x), ~~x == x), by=_bits)
and_not_self = prove(ForAll([x], x & ~x == zero), by=_bits)
or_not_self = prove(ForAll([x], x | ~x == ones), by=_bits)
not_and = prove(ForAll([x, y], ~(x & y) == ~x | ~y), by=_bits)
not_or = prove(ForAll([x, y], ~(x | y) == ~x & ~y), by=_bits)
and_or_distrib_left = prove(
    ForAll([x, y, z], x & (y | z) == (x & y) | (x & z)), by=_bits
)
or_and_distrib_left = prove(
    ForAll([x, y, z], x | (y & z) == (x | y) & (x | z)), by=_bits
)

# Shift left by n, which shifts right for negative n (Rocq's `Z.shiftl`).
shl = kd.notation.lshift.define([x, n], mk(lambda i: And(i - n >= 0, x[i - n])))
# Arithmetic shift right; streams have no top bit, so there is no logical shift.
shr = kd.notation.rshift.define([x, n], x << -n)

get_shl = prove(
    ForAll([x, m, n], (x << m)[n] == And(n >= 0, n - m >= 0, x[n - m])), by=[shl.defn]
)
shl_zero = prove(ForAll([x], wf(x), x << 0 == x), by=[get_shl, wf.defn])
zero_shl = prove(ForAll([n], zero << n == zero), by=[get_shl, get_zero])
shl_shl = prove(ForAll([x, m, n], m >= 0, (x << m) << n == x << (m + n)), by=[get_shl])
shl_shr = prove(
    ForAll([x, n], wf(x), n >= 0, (x << n) >> n == x), by=[shr.defn, shl_shl, shl_zero]
)
shl_and_distrib = prove(
    ForAll([x, y, n], (x & y) << n == (x << n) & (y << n)), by=[get_shl, get_and]
)
shl_or_distrib = prove(
    ForAll([x, y, n], (x | y) << n == (x << n) | (y << n)), by=[get_shl, get_or]
)
shl_xor_distrib = prove(
    ForAll([x, y, n], (x ^ y) << n == (x << n) ^ (y << n)), by=[get_shl, get_xor]
)


def _b2i(p):
    return If(p, IntVal(1), IntVal(0))


# Ripple-carry addition with carry-in c, as Lean's `BitVec.carry` and `BitVec.adc`.
# carry(n, x, y, c) is the carry into bit n. The recursion is on n with x and y fixed:
# carry is the state of a one-bit sequential circuit that reads the bit columns in order.
carry = Function(
    "BitStream.carry", IntSort(), BitStream, BitStream, BoolSort(), BoolSort()
)
carry = define(
    "BitStream.carry",
    [n, x, y, c],
    If(
        n <= 0,
        c,
        Or(
            And(x[n - 1], y[n - 1]),
            And(x[n - 1], carry(n - 1, x, y, c)),
            And(y[n - 1], carry(n - 1, x, y, c)),
        ),
    ),
)
adc = define(
    "BitStream.adc", [x, y, c], mk(lambda i: Xor(Xor(x[i], y[i]), carry(i, x, y, c)))
)
add = kd.notation.add.define([x, y], adc(x, y, False))
neg = kd.notation.neg.define([x], adc(~x, zero, True))
sub = kd.notation.sub.define([x, y], adc(x, ~y, True))

get_adc = prove(
    ForAll(
        [x, y, c, n],
        adc(x, y, c)[n] == And(n >= 0, Xor(Xor(x[n], y[n]), carry(n, x, y, c))),
    ),
    by=[adc.defn],
)
wf_adc = prove(ForAll([x, y, c], wf(adc(x, y, c))), by=[get_adc, wf.defn])


@Theorem(ForAll([n, x, y, c], carry(n, x, y, c) == carry(n, y, x, c)))
def carry_comm(l):
    n, x, y, c = l.fixes()
    l.induct(n)
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn])


adc_comm = prove(
    ForAll([x, y, c], adc(x, y, c) == adc(y, x, c)), by=[get_adc, carry_comm]
)
add_comm = prove(ForAll([x, y], x + y == y + x), by=[add.defn, adc_comm])


@Theorem(
    ForAll(
        [n, x, y, z, c, d],
        n >= 0,
        _b2i(carry(n, x, y, c)) + _b2i(carry(n, adc(x, y, c), z, d))
        == _b2i(carry(n, y, z, d)) + _b2i(carry(n, x, adc(y, z, d), c)),
    )
)
def carry_assoc(l):
    """Both ways of adding three streams hold the same number of carries at every bit."""
    n, x, y, z, c, d = l.fixes()
    l.induct(n)
    l.auto()
    l.auto(by=[carry.defn])
    # Column n adds x, y, z and the two carries; equal carry counts give equal
    # sum bits and equal carry counts out.
    l.fix()
    l.auto(by=[carry.defn, get_adc])


@Theorem(ForAll([x, y, z, c, d], adc(adc(x, y, c), z, d) == adc(x, adc(y, z, d), c)))
def adc_assoc(l):
    x, y, z, c, d = l.fixes()
    xy, yz = adc(x, y, c), adc(y, z, d)
    # Bit n: equal carry counts have equal parity, so the sum bits agree. Ground
    # instances at n; the quantified version timed out under some random seeds.
    bits = ForAll([n], adc(xy, z, d)[n] == adc(x, yz, c)[n]).fun(
        lambda n, goal: goal.by(
            get_adc(xy, z, d, n),
            get_adc(x, y, c, n),
            get_adc(x, yz, c, n),
            get_adc(y, z, d, n),
            carry_assoc(n, x, y, z, c, d),
        )
    )
    l.auto(by=[bits])


add_assoc = prove(
    ForAll([x, y, z], (x + y) + z == x + (y + z)), by=[add.defn, adc_assoc]
)


@Theorem(ForAll([n, x], Not(carry(n, x, zero, False))))
def carry_zero(l):
    n, x = l.fixes()
    l.induct(n)
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn, get_zero])


add_zero = prove(
    ForAll([x], wf(x), x + zero == x),
    by=[add.defn, get_adc, carry_zero, get_zero, wf.defn],
)


@Theorem(
    ForAll(
        [n, x, y, c],
        n >= 0,
        _b2i(carry(n, x, y, False)) + _b2i(carry(n, adc(x, y, False), zero, c))
        == _b2i(carry(n, x, y, c)),
    )
)
def carry_adc_zero(l):
    """Adding the carry-in c afterwards leaves the same carry count as adding it first."""
    n, x, y, c = l.fixes()
    l.induct(n)
    l.auto()
    l.auto(by=[carry.defn])
    l.fix()
    l.auto(by=[carry.defn, get_adc, get_zero])


adc_adc_zero = prove(
    ForAll([x, y, c], adc(adc(x, y, False), zero, c) == adc(x, y, c)),
    by=[get_adc, carry_adc_zero, get_zero],
)


@Theorem(ForAll([n, x], carry(n, x, ~x, True)))
def carry_not_self(l):
    n, x = l.fixes()
    l.induct(n)
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn, get_not])


sub_self = prove(
    ForAll([x], x - x == zero),
    by=[sub.defn, get_adc, carry_not_self, get_not, get_zero],
)
# x + -y = x + (~y + 0 + 1) = (x + ~y) + 0 + 1 = x + ~y + 1
sub_eq_add_neg = prove(
    ForAll([x, y], x - y == x + -y),
    by=[sub.defn, add.defn, neg.defn, adc_assoc, adc_adc_zero],
)
add_neg_cancel = prove(ForAll([x], x + -x == zero), by=[sub_eq_add_neg, sub_self])


@Theorem(ForAll([n, x], n >= 1, carry(n, x, zero, True) == carry(n, x, one, False)))
def carry_zero_true(l):
    """x + 0 + 1 and x + 1 have the same carries above bit 0."""
    n, x = l.fixes()
    l.induct(n)
    l.auto()
    l.auto()
    l.fix()
    l.auto(by=[carry.defn, get_zero, get_one])


neg_eq_not_add = prove(
    ForAll([x], -x == ~x + one),
    by=[neg.defn, add.defn, get_adc, carry_zero_true, carry.defn, get_zero, get_one],
)


@Theorem(ForAll([x], wf(x), ~x == -x - one))
def not_eq_neg_sub_one(l):
    """Python's `~x == -x - 1`."""
    x = l.fix()
    l.intro()
    l.have(-x - one == (~x + one) + -one, by=[sub_eq_add_neg, neg_eq_not_add])
    l.have((~x + one) + -one == ~x + zero, by=[add_assoc, add_neg_cancel])
    l.auto(by=[add_zero, get_not, wf.defn])


# Adding a stream to itself carries bit n - 1 into bit n.
carry_self = prove(
    ForAll([n, x], carry(n, x, x, False) == And(n >= 1, x[n - 1])), by=[carry.defn]
)
add_self = prove(
    ForAll([x], x + x == x << 1), by=[add.defn, get_adc, carry_self, get_shl]
)

# The low w bits: Isabelle's `take_bit`, Lean's `BitVec.setWidth`, ParaBit's `(x)_w`.
trunc = define("BitStream.trunc", [w, x], mk(lambda i: And(i < w, x[i])))
get_trunc = prove(
    ForAll([w, x, n], trunc(w, x)[n] == And(n >= 0, n < w, x[n])), by=[trunc.defn]
)


@Theorem(
    ForAll([n, w, x, y, c], n <= w, carry(n, x, trunc(w, y), c) == carry(n, x, y, c))
)
def carry_trunc(l):
    """The carry into bit n reads only bits below n."""
    n, w, x, y, c = l.fixes()
    l.induct(n)
    l.auto(by=[carry.defn])
    l.auto(by=[carry.defn])
    l.fix()
    l.auto(by=[carry.defn, get_trunc])


trunc_adc_trunc = prove(
    ForAll(
        [w, m, x, y, c],
        w <= m,
        trunc(w, adc(x, trunc(m, y), c)) == trunc(w, adc(x, y, c)),
    ),
    by=[get_trunc, get_adc, carry_trunc],
)
