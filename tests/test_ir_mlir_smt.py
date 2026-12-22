"""
Print blocks as MLIR, read the text back, and prove each block equal to its definition.
With `mlir-opt` (on PATH or in $MLIR_OPT), also read back what `mlir-opt` prints.
"""

import os
import shutil
import subprocess

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib.ir.mlir_smt import check, emit
from kdrag.contrib.reflect2 import reflect

Int, BV8 = smt.IntSort(), smt.BitVecSort(8)
i, j, k = smt.Ints("i j k")


def blocks(*names, sorts):
    return [smt.Function(f"t_mlir_{n}", *sorts) for n in names]


# The loop of https://www.philipzucker.com/smt_compiler_i/
loop, if_head, then, else_, done = blocks(
    "loop", "if_head", "then", "else", "done", sorts=[Int] * 4
)
myfun = kd.define("t_mlir_myfun", [], loop(1, 1, 0))
loop = kd.define(
    "t_mlir_loop", [i, j, k], smt.If(k < 100, if_head(i, j, k), done(i, j, k))
)
if_head = kd.define(
    "t_mlir_if_head", [i, j, k], smt.If(j < 20, then(i, j, k), else_(i, j, k))
)
then = kd.define("t_mlir_then", [i, j, k], loop(i, i, k + 1))
else_ = kd.define("t_mlir_else", [i, j, k], loop(j, j, k + 2))
done = kd.define("t_mlir_done", [i, j, k], j)
POST = [myfun, loop, if_head, then, else_, done]

# Nested branches, one to a block without parameters
sign, neg, zero = (
    smt.Function("t_mlir_sign", Int, Int),
    smt.Function("t_mlir_neg", Int, Int),
    smt.Function("t_mlir_zero", Int),
)
sign = kd.define(
    "t_mlir_sign", [k], smt.If(k < 0, neg(k), smt.If(k == 0, zero(), k * 2))
)
neg = kd.define("t_mlir_neg", [k], sign(-k))
zero = kd.define("t_mlir_zero", [], smt.IntVal(7))
NESTED = [sign, neg, zero]

# One block for each group of operations
x, y = smt.BitVecs("x y", 8)
b = smt.Bool("b")
a = smt.Array("a", BV8, BV8)
z = smt.BitVec("t_mlir_z", 8)
g = smt.Function("t_mlir_g", BV8, BV8)
U = smt.DeclareSort("t_mlir_U")
u = smt.Const("u", U)
h = smt.Function("t_mlir_h", U, U)
OPS = [
    [
        kd.define(
            "t_mlir_bv",
            [x, y],
            smt.Concat(x - y - 1, smt.Extract(3, 0, x * y), smt.ZeroExt(4, x & ~y)),
        )
    ],
    [
        kd.define(
            "t_mlir_bvdiv",
            [x, y],
            smt.If(
                smt.ULT(x, y),
                smt.UDiv(x, y) + x / y,
                smt.URem(x, y) | (x % y) ^ smt.SRem(x, y),
            ),
        )
    ],
    [
        kd.define(
            "t_mlir_shift",
            [x, y],
            smt.LShR(x, y)
            + (x << y)
            + (x >> y)
            + smt.RepeatBitVec(2, smt.Extract(3, 0, y)),
        )
    ],
    [
        kd.define(
            "t_mlir_bool",
            [b, x, y],
            smt.And(
                b,
                smt.Or(x < y, smt.UGE(x, y)),
                smt.Not(smt.Xor(b, x == y)),
                smt.Implies(b, smt.Distinct(x, y, z)),
            ),
        )
    ],
    [
        kd.define(
            "t_mlir_int",
            [i, j],
            smt.If(i >= j, i * j * 3 - i - j, i / j + i % j + smt.Abs(-i)),
        )
    ],
    [kd.define("t_mlir_conv", [x, i], smt.Int2BV(smt.BV2Int(x) + i, 8))],
    [
        kd.define(
            "t_mlir_array", [a, x], smt.Store(a, x, g(a[x + z]))[y] + smt.K(BV8, x)[z]
        )
    ],
    [kd.define("t_mlir_sort", [u], h(h(u)))],
]


@reflect(Int, Int)
def t_mlir_sum_to(n):
    acc = 0
    for m in range(n + 1):
        acc += m
    return acc


plus_one = kd.define("t_mlir_plus_one", [k], t_mlir_sum_to.decl(k) + 1)
SUM = [[plus_one], [t_mlir_sum_to.decl, *t_mlir_sum_to.loops]]

CASES = {"post": [POST], "nested": [NESTED], "ops": OPS, "reflect": SUM}


@pytest.mark.parametrize("name", CASES)
def test_read_back(name):
    funcs = CASES[name]
    proofs = check(emit(funcs), funcs)
    assert len(proofs) == sum(map(len, funcs))


def test_post_cfg():
    text = emit(POST)
    assert "^t_mlir_loop(%i: !smt.int, %j: !smt.int, %k: !smt.int):" in text
    assert (
        "cf.cond_br %4, ^t_mlir_if_head(%i, %j, %k : !smt.int, !smt.int, !smt.int), ^t_mlir_done(%i, %j, %k : !smt.int, !smt.int, !smt.int)"
        in text
    )
    assert "cf.br ^t_mlir_loop(%i_2, %i_2, %9 : !smt.int, !smt.int, !smt.int)" in text


def test_nested_branches():
    text = emit(NESTED)
    # The inner branch and the jump to zero() get their own blocks
    assert "^bb" in text and "cf.br ^t_mlir_zero\n" in text


def test_reflect_call():
    text = emit(SUM)
    assert "func.call @t_mlir_sum_to(" in text
    assert (
        "^t_mlir_sum_to_loop0(%acc: !smt.int, %m_stop: !smt.int, %m: !smt.int):" in text
    )


def test_non_tail_jump():
    f = smt.Function("t_mlir_nontail", Int, Int)
    f = kd.define("t_mlir_nontail", [k], smt.If(k > 0, f(k - 1) + 1, 0))
    g = kd.define("t_mlir_nontail_entry", [k], f(k))
    with pytest.raises(ValueError, match="outside tail position"):
        emit([g, f])
    # As the entry of its own function, the call is a func.call
    check(emit([[f]]), [[f]])


def test_unsupported_sort():
    r = smt.Real("r")
    f = kd.define("t_mlir_real", [r], r + 1)
    with pytest.raises(ValueError, match="no type for the sort Real"):
        emit([f])


def mlir_opt():
    return os.environ.get("MLIR_OPT") or shutil.which("mlir-opt")


@pytest.mark.skipif(mlir_opt() is None, reason="needs mlir-opt")
@pytest.mark.parametrize("name", CASES)
@pytest.mark.parametrize("passes", [[], ["--cse"]])
def test_mlir_opt(name, passes):
    funcs = CASES[name]
    out = subprocess.run(
        [mlir_opt(), "--verify-roundtrip", *passes],
        input=emit(funcs),
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    ).stdout
    check(out, funcs)


def test_check_rejects_changed_text():
    text = emit(POST).replace("smt.int.cmp lt %k, %2", "smt.int.cmp le %k, %2")
    with pytest.raises(kd.kernel.LemmaError):
        check(text, POST)
