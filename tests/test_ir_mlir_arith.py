"""
Print blocks as MLIR, prove that the text means the definitions, and run it with IREE.
The runs are compared with z3, or with the Python that reflect2 reflected.
"""

import itertools
from typing import Annotated

import pytest
from iree.compiler import ir

import kdrag as kd
from kdrag import smt
from kdrag.contrib.ir.mlir_arith import check, compile, contify, emit
from kdrag.contrib.reflect2 import reflect

BV8, BV64 = smt.BitVecSort(8), smt.BitVecSort(64)
i, j, k = smt.BitVecs("i j k", 64)


# The loop of https://www.philipzucker.com/smt_compiler_i/
loop, if_head, then, else_, done = [
    smt.Function(f"t_arith_{n}", BV64, BV64, BV64, BV64)
    for n in ["loop", "if_head", "then", "else", "done"]
]
myfun = kd.define("t_arith_myfun", [i], loop(1, 1, i))
loop = kd.define(
    "t_arith_loop", [i, j, k], smt.If(k < 100, if_head(i, j, k), done(i, j, k))
)
if_head = kd.define(
    "t_arith_if_head", [i, j, k], smt.If(j < 20, then(i, j, k), else_(i, j, k))
)
then = kd.define("t_arith_then", [i, j, k], loop(i + j, i, k + 1))
else_ = kd.define("t_arith_else", [i, j, k], loop(j, j - 7, k + 2))
done = kd.define("t_arith_done", [i, j, k], i ^ j)
POST = [myfun, loop, if_head, then, else_, done]


def post(k):
    i = j = 1
    while k < 100:
        if j < 20:
            i, j, k = i + j, i, k + 1
        else:
            i, j, k = j, j - 7, k + 2
    return i ^ j


# Nested branches, one to a block without parameters
sign, neg, zero = (
    smt.Function("t_arith_sign", BV64, BV64),
    smt.Function("t_arith_neg", BV64, BV64),
    smt.Function("t_arith_zero", BV64),
)
sign = kd.define(
    "t_arith_sign", [k], smt.If(k < 0, neg(k), smt.If(k == 0, zero(), k * 2))
)
neg = kd.define("t_arith_neg", [k], sign(-k))
zero = kd.define("t_arith_zero", [], smt.BitVecVal(7, 64))
NESTED = [sign, neg, zero]

# One block for each group of operations, compared with z3 on edge cases
x, y = smt.BitVecs("x y", 8)
b = smt.Bool("b")
OPS = [
    kd.define("t_arith_udiv", [x, y], smt.UDiv(x, y)),
    kd.define("t_arith_urem", [x, y], smt.URem(x, y)),
    kd.define("t_arith_sdiv", [x, y], x / y),
    kd.define("t_arith_srem", [x, y], smt.SRem(x, y)),
    kd.define("t_arith_shift", [x, y], (x << y) ^ smt.LShR(x, y) ^ (x >> y)),
    kd.define(
        "t_arith_bits",
        [x, y],
        smt.Extract(15, 8, smt.Concat(x, y, x) * smt.ZeroExt(16, y))
        + smt.Extract(7, 0, smt.SignExt(4, x) >> 2),
    ),
    kd.define(
        "t_arith_bool",
        [x, y],
        smt.And(
            smt.Or(x < y, smt.UGE(x, y + 1)),
            smt.Not(smt.Xor(x == y, smt.ULT(y, 9))),
            smt.Implies(x != 0, x <= y),
        ),
    ),
    kd.define("t_arith_select", [b, x, y], smt.If(b, ~x - y, -(x | y) & 0x5A)),
]
EDGES = [0, 1, 2, 7, 8, 9, 127, 128, 200, 255]


@reflect(BV64, BV64)
def t_arith_mask(n):
    # The loop changes one variable: with more it would return a tuple, which has no MLIR type
    acc: Annotated[int, BV64] = 1
    while acc < n:
        acc = acc * 2 + 1
    return acc + 3  # a call to the loop outside tail position


REFLECT = contify(t_arith_mask.decl)  # [[t_arith_mask], [t_arith_mask_loop0]]

CASES = {
    "post": [POST],
    "nested": [NESTED],
    "ops": [[f] for f in OPS],
    "reflect": REFLECT,
}


def mlir_print(text: str) -> str:
    """Parse and print with MLIR, which renames values and blocks."""
    with ir.Context():  # ty: ignore[missing-attribute]
        return str(ir.Module.parse(text))  # ty: ignore[missing-attribute]


@pytest.mark.parametrize("name", CASES)
def test_check(name):
    funcs = CASES[name]
    text = emit(funcs)
    assert len(check(text, funcs)) == sum(map(len, funcs))
    check(mlir_print(text), funcs)
    check(emit(funcs, regions=True), funcs)


def test_post_cfg():
    text = emit(POST)
    assert "^t_arith_loop(%i_1: i64, %j: i64, %k: i64):" in text
    assert (
        "cf.cond_br %2, ^t_arith_if_head(%i_1, %j, %k : i64, i64, i64), ^t_arith_done(%i_1, %j, %k : i64, i64, i64)"
        in text
    )
    assert "cf.br ^t_arith_loop(%j_3, %9, %11 : i64, i64, i64)" in text


def test_run_post():
    f = compile(POST)["t_arith_myfun"]
    for n in [-50, 0, 37, 99, 100]:
        assert f(n % 2**64) == post(n) % 2**64


def test_run_nested():
    f = compile(NESTED)["t_arith_sign"]
    assert [f(v % 2**64) for v in [-3, 0, 5]] == [6, 7, 10]


def test_run_ops():
    fs = compile([[f] for f in OPS])
    for f in OPS:
        for args in itertools.product(
            *[
                [False, True] if f.domain(n) == smt.BoolSort() else EDGES
                for n in range(f.arity())
            ]
        ):
            expected = smt.simplify(
                smt.substitute(
                    kd.kernel.defns[f].body,
                    *zip(
                        kd.kernel.defns[f].args,
                        [
                            smt.BoolVal(a)
                            if isinstance(a, bool)
                            else smt.BitVecVal(a, 8)
                            for a in args
                        ],
                    ),
                )
            )
            got = fs[f.name()](*args)
            assert got == (
                smt.is_true(expected)
                if f.range() == smt.BoolSort()
                else expected.as_long()
            ), (f, args)


def test_run_reflect():
    f = compile(REFLECT)["t_arith_mask"]
    for n in [0, 1, 5, 1000, 2**40]:
        assert f(n) == t_arith_mask(n) % 2**64


def test_check_rejects_unguarded_division():
    f = kd.define("t_arith_unguarded", [x, y], smt.UDiv(x, y))
    text = emit([f])
    assert "arith.divui %x, %3 : i8" in text  # %3 is 1 where %y is 0
    with pytest.raises(kd.kernel.LemmaError):
        check(text.replace("arith.divui %x, %3 : i8", "arith.divui %x, %y : i8"), [f])


def test_check_rejects_changed_comparison():
    text = emit(POST)
    assert "arith.cmpi slt, %k, %1" in text
    text = text.replace("arith.cmpi slt, %k, %1", "arith.cmpi sle, %k, %1")
    with pytest.raises(kd.kernel.LemmaError):
        check(text, POST)


# A call in an arm of a conditional: count(k) would take 2**64 - 5 steps from k < 5
count = smt.Function("t_arith_count", BV64, BV64)
count = kd.define(
    "t_arith_count", [k], smt.If(k == 5, smt.BitVecVal(0, 64), count(k - 1) + 1)
)
guarded = kd.define(
    "t_arith_guarded",
    [k, j],
    smt.If(smt.And(k >= 5, k < 1000), count(k) * j, j - k),
)
GUARDED = [[guarded], [count]]


def test_call_in_conditional():
    text = emit(GUARDED)
    # The call runs only in its arm
    assert "  %5 = scf.if %4 -> (i64) {\n    %6 = func.call @t_arith_count(%k)" in text
    check(text, GUARDED)
    check(mlir_print(text), GUARDED)
    with pytest.raises(ValueError, match="recursion outside tail position"):
        compile(GUARDED)  # count calls itself outside tail position
    loop = smt.Function("t_arith_count_loop", BV64, BV64, BV64)
    loop = kd.define(
        "t_arith_count_loop", [k, j], smt.If(k == 5, j, loop(k - 1, j + 1))
    )
    count2 = kd.define("t_arith_count2", [k], loop(k, 0))
    guarded2 = kd.define(
        "t_arith_guarded2",
        [k, j],
        smt.If(smt.And(k >= 5, k < 1000), count2(k) * j, j - k),
    )
    funcs = [[guarded2], [count2, loop]]
    check(emit(funcs), funcs)
    check(emit(funcs, regions=True), funcs)  # the text that compile inlines
    f = compile(funcs)["t_arith_guarded2"]
    assert [f(7, 10), f(3, 10), f(4, 10)] == [20, 7, 6]


def test_non_tail_jump():
    f = smt.Function("t_arith_nontail", BV64, BV64)
    f = kd.define("t_arith_nontail", [k], smt.If(k > 0, f(k - 1) + 1, 0))
    g = kd.define("t_arith_nontail_entry", [k], f(k))
    with pytest.raises(ValueError, match="outside tail position"):
        emit([[g, f]])
    # contify makes f a function, so the call is a func.call
    assert contify(g) == [[g], [f]]
    check(emit(g), g)


def test_contify():
    # From the entry alone, every other block of the loop is tail called from its group
    [blocks] = contify(myfun)
    assert blocks[0] == myfun and set(blocks) == set(POST)
    check(emit(myfun), myfun)
    assert compile(myfun)["t_arith_myfun"](7) == post(7)
    # step is tail called from both up and down, so it is a function of its own
    step = smt.Function("t_arith_step", BV64, BV64, BV64)
    step = kd.define("t_arith_step", [k, j], smt.If(k == 0, j, step(k - 1, j + 2)))
    up = kd.define("t_arith_up", [k], step(k, 1))
    down = kd.define("t_arith_down", [k], step(k + 1, 0))
    top = kd.define("t_arith_top", [k], up(k) * down(k))
    assert contify(top) == [[top], [up], [down], [step]]
    check(emit(top), top)
    assert compile(top)["t_arith_top"](3) == 7 * 8


@pytest.mark.parametrize("sort", [smt.IntSort(), smt.BitVecSort(1)])
def test_unsupported_sort(sort):
    v = smt.Const("v", sort)
    f = kd.define(f"t_arith_sort_{sort}".replace("(", "").replace(")", ""), [v], v)
    with pytest.raises(ValueError, match="MLIR"):
        emit([f])
