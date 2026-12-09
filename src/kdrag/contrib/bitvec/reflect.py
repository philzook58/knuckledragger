"""
Reflection between bit streams and z3's fixed-width bitvectors.

`of_bv(v)` is the stream of a z3 bitvector `v`, zero-extended. `to_bv(N, s)` is
the z3 bitvector of the low N bits of a stream. `reflect(N)` proves, once per
width, that `to_bv(N, _)` commutes with the operations, so a stream identity
transfers to `BitVec(N)` and z3's bit-blasting can settle a fixed-width
question about streams.

>>> reflect(8).to_bv_add
|= ForAll([s, t],
       BitStream.to_bv8(BitStream.add(s, t)) ==
       BitStream.to_bv8(s) + BitStream.to_bv8(t))
"""

import functools
from types import SimpleNamespace

import kdrag as kd
from kdrag import define
from kdrag.smt import (
    And,
    BitVec,
    BitVecVal,
    BoolVal,
    Concat,
    Consts,
    Extract,
    ForAll,
    If,
    Or,
)

from kdrag.contrib.bitvec.bitstream import (
    BitStream,
    add,
    carry,
    get_adc,
    get_and,
    get_not,
    get_or,
    get_trunc,
    get_xor,
    mk,
    neg,
    sub,
    trunc,
    zero,
    get_zero,
)


@functools.cache
def _decls(N: int):
    assert N >= 1
    v = BitVec("v", N)
    s = kd.smt.Const("s", BitStream)
    of_bv = define(
        f"BitStream.of_bv{N}",
        [v],
        mk(lambda i: Or([And(i == k, Extract(k, k, v) == 1) for k in range(N)])),
    )
    bits = [If(s[k], BitVecVal(1, 1), BitVecVal(0, 1)) for k in reversed(range(N))]
    to_bv = define(f"BitStream.to_bv{N}", [s], bits[0] if N == 1 else Concat(bits))
    return of_bv, to_bv


def of_bv(v: kd.smt.BitVecRef) -> kd.smt.DatatypeRef:
    """The bit stream of a z3 bitvector, zero-extended."""
    return _decls(v.size())[0](v)


def to_bv(N: int, s: kd.smt.DatatypeRef) -> kd.smt.BitVecRef:
    """The low N bits of a bit stream as a z3 bitvector."""
    return _decls(N)[1](s)


@functools.cache
def reflect(N: int) -> SimpleNamespace:
    """Theorems that `to_bv(N, _)` commutes with the bit stream operations."""
    of_bv_N, to_bv_N = _decls(N)
    s, t = Consts("s t", BitStream)
    v = BitVec("v", N)
    R = SimpleNamespace(N=N, of_bv=of_bv_N, to_bv=to_bv_N)
    unfold = [of_bv_N.defn, to_bv_N.defn]
    R.to_bv_of_bv = kd.prove(ForAll([v], to_bv_N(of_bv_N(v)) == v), by=unfold)
    R.of_bv_to_bv = kd.prove(
        ForAll([s], of_bv_N(to_bv_N(s)) == trunc(N, s)), by=unfold + [get_trunc]
    )
    bitwise = unfold + [get_not, get_and, get_or, get_xor]
    R.to_bv_not = kd.prove(ForAll([s], to_bv_N(~s) == ~to_bv_N(s)), by=bitwise)
    R.to_bv_and = kd.prove(
        ForAll([s, t], to_bv_N(s & t) == to_bv_N(s) & to_bv_N(t)), by=bitwise
    )
    R.to_bv_or = kd.prove(
        ForAll([s, t], to_bv_N(s | t) == to_bv_N(s) | to_bv_N(t)), by=bitwise
    )
    R.to_bv_xor = kd.prove(
        ForAll([s, t], to_bv_N(s ^ t) == to_bv_N(s) ^ to_bv_N(t)), by=bitwise
    )

    def adc_lemmas(x, y, c):
        # The carry chain of the low N bits, as ground instances, so z3 bit-blasts it.
        return [get_adc(x, y, c, k) for k in range(N)] + [
            carry.defn(k, x, y, c) for k in range(N)
        ]

    @kd.Theorem(ForAll([s, t], to_bv_N(s + t) == to_bv_N(s) + to_bv_N(t)))
    def to_bv_add(l):
        s, t = l.fixes()
        l.auto(by=[to_bv_N.defn, add.defn] + adc_lemmas(s, t, BoolVal(False)))

    @kd.Theorem(ForAll([s, t], to_bv_N(s - t) == to_bv_N(s) - to_bv_N(t)))
    def to_bv_sub(l):
        s, t = l.fixes()
        l.auto(by=[to_bv_N.defn, sub.defn, get_not] + adc_lemmas(s, ~t, BoolVal(True)))

    @kd.Theorem(ForAll([s], to_bv_N(-s) == -to_bv_N(s)))
    def to_bv_neg(l):
        s = l.fix()
        l.auto(
            by=[to_bv_N.defn, neg.defn, get_not, get_zero]
            + adc_lemmas(~s, zero, BoolVal(True))
        )

    R.to_bv_add, R.to_bv_sub, R.to_bv_neg = to_bv_add, to_bv_sub, to_bv_neg
    return R
