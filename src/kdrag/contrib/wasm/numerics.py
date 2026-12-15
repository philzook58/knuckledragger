"""
Numeric operators: a port of the reference interpreter's `exec/ixx.ml`,
`exec/fxx.ml`, `exec/eval_num.ml` and `exec/convert.ml`.

Each operator family is one definition, an `If` chain over the operator, so
a concrete operator unfolds to its own case.
"""

from typing import Any

import kdrag.smt as smt

from ._semantics import definition
from .syntax import BinOp, CvtOp, Outcome, RelOp, TestOp, Trap, UnOp, Val

ExprRef = smt.ExprRef


def _cases(
    op: ExprRef, cases: dict[str, ExprRef], enum: smt.DatatypeSortRef
) -> ExprRef:
    """`If(op == enum.k, v, ...)` over the cases, one for each constructor of `enum`."""
    names = [enum.constructor(i).name() for i in range(enum.num_constructors())]
    assert sorted(names) == sorted(cases), set(names) ^ set(cases)
    *rest, (_, out) = cases.items()
    for name, value in reversed(rest):
        out = smt.If(op == getattr(enum, name), value, out)
    return out


def _bool(b: smt.BoolRef) -> ExprRef:
    return Val.I32(smt.If(b, smt.BitVecVal(1, 32), smt.BitVecVal(0, 32)))


def clz(x: smt.BitVecRef) -> smt.BitVecRef:
    """Count leading zeros."""
    n = x.size()
    out = smt.BitVecVal(n, n)
    for i in range(n):  # the highest set bit wins
        out = smt.If(smt.Extract(i, i, x) == 1, smt.BitVecVal(n - 1 - i, n), out)
    return out


def ctz(x: smt.BitVecRef) -> smt.BitVecRef:
    """Count trailing zeros."""
    n = x.size()
    out = smt.BitVecVal(n, n)
    for i in reversed(range(n)):  # the lowest set bit wins
        out = smt.If(smt.Extract(i, i, x) == 1, smt.BitVecVal(i, n), out)
    return out


def popcnt(x: smt.BitVecRef) -> smt.BitVecRef:
    """Count set bits."""
    n = x.size()
    return smt.Sum([smt.ZeroExt(n - 1, smt.Extract(i, i, x)) for i in range(n)])


def rotl(x: smt.BitVecRef, k: smt.BitVecRef) -> smt.BitVecRef:
    """Rotate left by `k` modulo the width."""
    n = x.size()
    k = k & (n - 1)
    return (x << k) | smt.LShR(x, n - k)


def rotr(x: smt.BitVecRef, k: smt.BitVecRef) -> smt.BitVecRef:
    """Rotate right by `k` modulo the width."""
    n = x.size()
    k = k & (n - 1)
    return smt.LShR(x, k) | (x << (n - k))


def extend_s(x: smt.BitVecRef, bits: int) -> smt.BitVecRef:
    """Sign-extend the low `bits` bits of `x`."""
    return smt.SignExt(x.size() - bits, smt.Extract(bits - 1, 0, x))


def _int_unary(x: smt.BitVecRef) -> dict[str, ExprRef]:
    n = x.size()
    t = "i32" if n == 32 else "i64"
    wrap = Val.I32 if n == 32 else Val.I64
    ops = {
        "clz": clz(x),
        "ctz": ctz(x),
        "popcnt": popcnt(x),
        "extend8_s": extend_s(x, 8),
        "extend16_s": extend_s(x, 16),
    }
    if n == 64:
        ops["extend32_s"] = extend_s(x, 32)
    return {f"{t}_{k}": Outcome.Value(wrap(v)) for k, v in ops.items()}


def _int_binary(x: smt.BitVecRef, y: smt.BitVecRef) -> dict[str, ExprRef]:
    n = x.size()
    t = "i32" if n == 32 else "i64"
    wrap = Val.I32 if n == 32 else Val.I64

    def value(v):
        return Outcome.Value(wrap(v))

    def nonzero(v):
        return smt.If(y == 0, Outcome.Trapped(Trap.integer_divide_by_zero), value(v))

    min_int = smt.BitVecVal(1 << (n - 1), n)
    k = y & (n - 1)
    return {
        f"{t}_add": value(x + y),
        f"{t}_sub": value(x - y),
        f"{t}_mul": value(x * y),
        f"{t}_div_s": smt.If(
            smt.And(x == min_int, y == -1),
            Outcome.Trapped(Trap.integer_overflow),
            nonzero(x / y),  # bvsdiv rounds toward zero
        ),
        f"{t}_div_u": nonzero(smt.UDiv(x, y)),
        f"{t}_rem_s": nonzero(smt.SRem(x, y)),  # the sign of the dividend
        f"{t}_rem_u": nonzero(smt.URem(x, y)),
        f"{t}_and": value(x & y),
        f"{t}_or": value(x | y),
        f"{t}_xor": value(x ^ y),
        f"{t}_shl": value(x << k),
        f"{t}_shr_s": value(x >> k),
        f"{t}_shr_u": value(smt.LShR(x, k)),
        f"{t}_rotl": value(rotl(x, y)),
        f"{t}_rotr": value(rotr(x, y)),
    }


def _int_compare(x: smt.BitVecRef, y: smt.BitVecRef) -> dict[str, ExprRef]:
    t = "i32" if x.size() == 32 else "i64"
    ops: dict[str, Any] = {  # z3py types BitVecRef's < <= > >= as returning bool
        "eq": smt.Eq(x, y),
        "ne": smt.Not(smt.Eq(x, y)),
        "lt_s": x < y,
        "lt_u": smt.ULT(x, y),
        "gt_s": x > y,
        "gt_u": smt.UGT(x, y),
        "le_s": x <= y,
        "le_u": smt.ULE(x, y),
        "ge_s": x >= y,
        "ge_u": smt.UGE(x, y),
    }
    return {f"{t}_{k}": _bool(v) for k, v in ops.items()}


# Floats are IEEE bits; a NaN result is chosen as `exec/fxx.ml` does.


def _fsort(n: int) -> smt.FPSortRef:
    return smt.Float32() if n == 32 else smt.Float64()


def _fp(x: smt.BitVecRef) -> smt.FPRef:
    return smt.fpBVToFP(x, _fsort(x.size()))


def _fconst(v: float, n: int) -> smt.FPRef:
    return smt.FPVal(v, _fsort(n))


def _pos_nan(n: int) -> smt.BitVecRef:
    """The canonical NaN, quiet with a zero payload."""
    return smt.BitVecVal(0x7FC0_0000 if n == 32 else 0x7FF8_0000_0000_0000, n)


def _sign_bit(n: int) -> smt.BitVecRef:
    return smt.BitVecVal(1 << (n - 1), n)


def _is_nan(x: smt.BitVecRef) -> smt.BoolRef:
    return smt.fpIsNaN(_fp(x))


def _unary_nan(x: smt.BitVecRef) -> smt.BitVecRef:
    """`determine_unary_nan`: the NaN input made quiet, else the canonical NaN."""
    n = x.size()
    return smt.If(_is_nan(x), x, _pos_nan(n)) | _pos_nan(n)


def _binary_nan(x: smt.BitVecRef, y: smt.BitVecRef) -> smt.BitVecRef:
    """`determine_binary_nan`: the first NaN input made quiet, else the canonical NaN."""
    n = x.size()
    return smt.If(_is_nan(x), x, smt.If(_is_nan(y), y, _pos_nan(n))) | _pos_nan(n)


def _bits(r: smt.FPRef, nan: smt.BitVecRef) -> smt.BitVecRef:
    """The bits of `r`, or `nan` if it is a NaN (whose bits IEEE leaves open)."""
    return smt.If(smt.fpIsNaN(r), nan, smt.fpToIEEEBV(r))


def _float_unary(x: smt.BitVecRef) -> dict[str, ExprRef]:
    n = x.size()
    t = "f32" if n == 32 else "f64"
    wrap = Val.F32 if n == 32 else Val.F64
    fx = _fp(x)

    def rounded(mode):
        return _bits(smt.fpRoundToIntegral(mode, fx), _unary_nan(x))

    ops = {
        "abs": x & ~_sign_bit(n),  # abs, neg and copysign are bitwise, even on NaN
        "neg": x ^ _sign_bit(n),
        "ceil": rounded(smt.RTP()),
        "floor": rounded(smt.RTN()),
        "trunc": rounded(smt.RTZ()),
        "nearest": rounded(smt.RNE()),
        "sqrt": _bits(smt.fpSqrt(smt.RNE(), fx), _unary_nan(x)),
    }
    return {f"{t}_{k}": Outcome.Value(wrap(v)) for k, v in ops.items()}


def _float_binary(x: smt.BitVecRef, y: smt.BitVecRef) -> dict[str, ExprRef]:
    n = x.size()
    t = "f32" if n == 32 else "f64"
    wrap = Val.F32 if n == 32 else Val.F64
    fx, fy = _fp(x), _fp(y)
    rne = smt.RNE()

    def arith(r):
        return _bits(r, _binary_nan(x, y))

    def pick(first, second, equal):  # min and max; -0 and 0 are equal but differ
        return smt.If(
            smt.fpEQ(fx, fy),
            equal,
            smt.If(first, x, smt.If(second, y, _binary_nan(x, y))),
        )

    ops = {
        "add": arith(smt.fpAdd(rne, fx, fy)),
        "sub": arith(smt.fpSub(rne, fx, fy)),
        "mul": arith(smt.fpMul(rne, fx, fy)),
        "div": arith(smt.fpDiv(rne, fx, fy)),
        "min": pick(smt.fpLT(fx, fy), smt.fpGT(fx, fy), x | y),
        "max": pick(smt.fpGT(fx, fy), smt.fpLT(fx, fy), x & y),
        "copysign": (x & ~_sign_bit(n)) | (y & _sign_bit(n)),
    }
    return {f"{t}_{k}": Outcome.Value(wrap(v)) for k, v in ops.items()}


def _float_compare(x: smt.BitVecRef, y: smt.BitVecRef) -> dict[str, ExprRef]:
    t = "f32" if x.size() == 32 else "f64"
    fx, fy = _fp(x), _fp(y)
    ops = {
        "eq": smt.fpEQ(fx, fy),
        "ne": smt.Not(smt.fpEQ(fx, fy)),
        "lt": smt.fpLT(fx, fy),
        "gt": smt.fpGT(fx, fy),
        "le": smt.fpLEQ(fx, fy),
        "ge": smt.fpGEQ(fx, fy),
    }
    return {f"{t}_{k}": _bool(v) for k, v in ops.items()}


def _trunc(x: smt.BitVecRef, n: int, signed: bool, saturate: bool) -> ExprRef:
    """`trunc` and `trunc_sat` of the float bits `x` to an `n`-bit integer."""
    m = x.size()
    wrap = Val.I32 if n == 32 else Val.I64
    fx = _fp(x)
    t = smt.fpRoundToIntegral(smt.RTZ(), fx)
    low = -(2 ** (n - 1)) if signed else 0
    high = 2 ** (n - 1) if signed else 2**n  # exclusive; both bounds are exact floats
    below = smt.fpLT(t, _fconst(low, m))
    above = smt.fpGEQ(t, _fconst(high, m))
    to_bv = smt.fpToSBV if signed else smt.fpToUBV
    inside = Outcome.Value(wrap(to_bv(smt.RTZ(), fx, smt.BitVecSort(n))))
    if saturate:
        lo, hi = (1 << (n - 1), (1 << (n - 1)) - 1) if signed else (0, (1 << n) - 1)
        return smt.If(
            smt.fpIsNaN(fx),
            Outcome.Value(wrap(smt.BitVecVal(0, n))),
            smt.If(
                below,
                Outcome.Value(wrap(smt.BitVecVal(lo, n))),
                smt.If(above, Outcome.Value(wrap(smt.BitVecVal(hi, n))), inside),
            ),
        )
    return smt.If(
        smt.fpIsNaN(fx),
        Outcome.Trapped(Trap.invalid_conversion_to_integer),
        smt.If(smt.Or(below, above), Outcome.Trapped(Trap.integer_overflow), inside),
    )


def _demote(x: smt.BitVecRef) -> smt.BitVecRef:
    """`demote_f64`: a NaN keeps its sign and the top of its payload."""
    nan = smt.Concat(
        smt.Extract(63, 63, x), smt.BitVecVal(0, 8), smt.Extract(51, 29, x)
    )
    nan = nan | _pos_nan(32)
    return _bits(smt.fpFPToFP(smt.RNE(), _fp(x), smt.Float32()), nan)


def _promote(x: smt.BitVecRef) -> smt.BitVecRef:
    """`promote_f32`: a NaN keeps its sign and its payload at the top."""
    nan = smt.Concat(
        smt.Extract(31, 31, x),
        smt.BitVecVal(0, 11),
        smt.Extract(22, 0, x),
        smt.BitVecVal(0, 29),
    )
    nan = nan | _pos_nan(64)
    return _bits(smt.fpFPToFP(smt.RNE(), _fp(x), smt.Float64()), nan)


@definition(Outcome, op=TestOp, a=Val)
def test(op, a):
    """`eval_testop`."""
    cases = {"i32_eqz": Val.i32(a) == 0, "i64_eqz": Val.i64(a) == 0}
    return _cases(op, {k: Outcome.Value(_bool(v)) for k, v in cases.items()}, TestOp)


@definition(Val, op=RelOp, a=Val, b=Val)
def compare(op, a, b):
    """`eval_relop`, with `a` the first operand."""
    cases = {
        **_int_compare(Val.i32(a), Val.i32(b)),
        **_int_compare(Val.i64(a), Val.i64(b)),
        **_float_compare(Val.f32(a), Val.f32(b)),
        **_float_compare(Val.f64(a), Val.f64(b)),
    }
    return _cases(op, cases, RelOp)


@definition(Outcome, op=UnOp, a=Val)
def unary(op, a):
    """`eval_unop`."""
    cases = {
        **_int_unary(Val.i32(a)),
        **_int_unary(Val.i64(a)),
        **_float_unary(Val.f32(a)),
        **_float_unary(Val.f64(a)),
    }
    return _cases(op, cases, UnOp)


@definition(Outcome, op=BinOp, a=Val, b=Val)
def binary(op, a, b):
    """`eval_binop`, with `a` the first operand."""
    cases = {
        **_int_binary(Val.i32(a), Val.i32(b)),
        **_int_binary(Val.i64(a), Val.i64(b)),
        **_float_binary(Val.f32(a), Val.f32(b)),
        **_float_binary(Val.f64(a), Val.f64(b)),
    }
    return _cases(op, cases, BinOp)


@definition(Outcome, op=CvtOp, a=Val)
def convert(op, a):
    """`eval_cvtop`."""
    x32, x64, f32, f64 = Val.i32(a), Val.i64(a), Val.f32(a), Val.f64(a)
    rne = smt.RNE()
    values = {
        "i32_wrap_i64": Val.I32(smt.Extract(31, 0, x64)),
        "i64_extend_i32_s": Val.I64(smt.SignExt(32, x32)),
        "i64_extend_i32_u": Val.I64(smt.ZeroExt(32, x32)),
        "i32_reinterpret_f32": Val.I32(f32),
        "i64_reinterpret_f64": Val.I64(f64),
        "f32_reinterpret_i32": Val.F32(x32),
        "f64_reinterpret_i64": Val.F64(x64),
        "f32_demote_f64": Val.F32(_demote(f64)),
        "f64_promote_f32": Val.F64(_promote(f32)),
    }
    for t, wrap in [
        ("f32", Val.F32),
        ("f64", Val.F64),
    ]:  # integer to float rounds to nearest
        sort = _fsort(int(t[1:]))
        for s, x in [("i32", x32), ("i64", x64)]:
            values[f"{t}_convert_{s}_s"] = wrap(
                smt.fpToIEEEBV(smt.fpSignedToFP(rne, x, sort))
            )
            values[f"{t}_convert_{s}_u"] = wrap(
                smt.fpToIEEEBV(smt.fpUnsignedToFP(rne, x, sort))
            )
    cases = {k: Outcome.Value(v) for k, v in values.items()}
    for n in [32, 64]:
        for t, x in [("f32", f32), ("f64", f64)]:
            for sign in "su":
                cases[f"i{n}_trunc_{t}_{sign}"] = _trunc(x, n, sign == "s", False)
                cases[f"i{n}_trunc_sat_{t}_{sign}"] = _trunc(x, n, sign == "s", True)
    return _cases(op, cases, CvtOp)
