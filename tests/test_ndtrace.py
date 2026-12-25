import numpy as np
import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.ndtrace import (
    OPS,
    BoolSort,
    Int64,
    evaluate,
    fold,
    inline,
    ssa,
    to_numpy,
    var,
)

# Unmodified NumPy functions and the input shapes they are traced at.
INT_EXAMPLES = {
    "broadcast": (lambda x, y: x + 2 * y, [(3, 1), (4,)]),
    "matmul": (lambda a, b: a @ b, [(3, 4), (4, 5)]),
    "matvec": (lambda a, b: a @ b, [(3, 4), (4,)]),
    "vecmat": (lambda a, b: a @ b, [(4,), (4, 5)]),
    "dot": (np.dot, [(4,), (4,)]),
    "batch_matmul": (lambda a, b: a @ b, [(2, 3, 4), (4, 2)]),
    "sum_axis": (lambda x: x.sum(axis=0), [(3, 4)]),
    "sum_all": (np.sum, [(3, 4)]),
    "max_axis": (lambda x: x.max(axis=1), [(3, 4)]),
    "add_reduce": (np.add.reduce, [(3, 4)]),
    "min_axes": (lambda x: np.min(x, axis=(0, 2)), [(2, 3, 4)]),
    "transpose": (lambda x: np.transpose(x, (1, 2, 0)), [(2, 3, 4)]),
    "reshape": (lambda x: x.reshape(4, -1), [(2, 6)]),
    "reshape_scalar": (lambda x: x.reshape(()), [(1, 1)]),
    "empty": (lambda x: x + 1, [(0, 3)]),
    "sum_empty_axis": (lambda x: x.sum(axis=0), [(0, 3)]),
    "slice": (lambda x: x[1:, ::2], [(4, 5)]),
    "index_newaxis": (lambda x: x[None, :, -1], [(4, 5)]),
    "ellipsis_reverse": (lambda x: x[..., ::-2], [(2, 4, 5)]),
    "where": (lambda x: np.where(x > 0, x, -x), [(6,)]),
    "constant": (lambda x: x * np.arange(4), [(3, 4)]),
    "floor_divide": (lambda x, y: x // (np.abs(y) + 1) + x % -3, [(5,), (5,)]),
    "divide_by_zero": (lambda x, y: x // (y - y) + x % (0 * y), [(5,), (5,)]),
    "wraps": (lambda x: (x * 2**62).sum(axis=0) + ~x[0], [(3, 4)]),
    "compare": (lambda x, y: np.logical_or(x < y, x == 2 * y), [(6,), (6,)]),
    "count_any": (lambda x, y: np.any(x <= y, axis=1), [(3, 4), (4,)]),
    "relu_mlp": (
        lambda x, w1, b1, w2: np.maximum(x @ w1 + b1, 0) @ w2,
        [(4, 8), (8, 16), (16,), (16, 3)],
    ),
}

BOOL_EXAMPLES = {
    "logic": (
        lambda p, q: np.logical_xor(p, np.logical_and(p, np.logical_not(q))),
        [(5,), (5,)],
    ),
    "all": (lambda x: np.all(x, axis=0), [(3, 4)]),
    "any": (np.any, [(3, 4)]),
}


def check(fn, shapes, sort, sample):
    xs = [var(f"x{k}", s, sort) for k, s in enumerate(shapes)]
    vals = [sample(s) for s in shapes]
    out, env = fn(*xs), {x.f: v for x, v in zip(xs, vals)}
    with np.errstate(divide="ignore"):
        want = np.asarray(fn(*vals))
        # Run as NumPy operations, and computed by z3 from the definitions alone,
        # both as traced and as the one fused lambda that proofs see.
        for got in [to_numpy(out, env), evaluate(out, env), evaluate(inline(out), env)]:
            assert got.shape == want.shape and got.dtype == want.dtype
            assert (got == want).all()


@pytest.mark.parametrize("name", INT_EXAMPLES)
def test_int_matches_numpy(name):
    rng = np.random.default_rng(0)
    fn, shapes = INT_EXAMPLES[name]
    # Small entries, then any int64, so sums and products wrap around.
    check(fn, shapes, Int64, lambda s: rng.integers(-5, 6, s))
    big = np.iinfo(np.int64)
    check(fn, shapes, Int64, lambda s: rng.integers(big.min, big.max, s, endpoint=True))


@pytest.mark.parametrize("name", BOOL_EXAMPLES)
def test_bool_matches_numpy(name):
    rng = np.random.default_rng(0)
    fn, shapes = BOOL_EXAMPLES[name]
    check(fn, shapes, BoolSort, lambda s: rng.integers(0, 2, s).astype(bool))


def operations(t: smt.ExprRef) -> list[str]:
    """The operations applied in ``t``, outermost first."""
    found = [t.decl().name()] if smt.is_app(t) and t.decl() in OPS else []
    children = [t.body()] if isinstance(t, smt.QuantifierRef) else t.children()
    return found + [name for c in children for name in operations(c)]


def test_operations_are_named():
    x, w1, b1, w2 = (
        var("x", (4, 8)),
        var("w1", (8, 16)),
        var("b1", (16,)),
        var("w2", (16, 3)),
    )
    out = np.maximum(x @ w1 + b1, 0) @ w2
    assert operations(out.f) == ["matmul2", "maximum2", "add2", "matmul2"]
    # A view is a lambda around its input, not an operation.
    assert operations(out.T[1:, None].f) == operations(out.f)


def test_ssa_shares_operations():
    x = var("x", (2, 3))
    y = x @ x.T
    # y is computed once: read directly and through a broadcast view of its max.
    lines = ssa((y - y.max(axis=1)[:, None]).sum()).splitlines()
    assert [line.split(" = ")[1].split("(")[0] for line in lines[:-1]] == [
        "matmul2",
        "maximum.reduce2",
        "subtract2",
        "add.reduce2",
        "add.reduce1",
    ]
    assert lines[2].startswith("%2 = subtract2(%0, Lambda(")


def test_traces_prove():
    # At a fixed size, sum unfolds to three additions. Unfolding in the goal
    # lets z3's simplifier reorder them; behind the folds the adders are bit-blasted
    # and z3 times out, even given the instances of the definition.
    x, y = var("x", (3,)), var("y", (3,))
    l = kd.Lemma(smt.Eq(inline((x + y).sum()).f, inline(x.sum() + y.sum()).f))
    for _ in range(4):
        l.unfold(fold(np.add, Int64))
    l.auto()
    l.qed()
    # Lambdas that agree entrywise make equal sums without unfolding.
    a, b = var("a", (2, 3)), var("b", (3, 2))
    i, j = smt.Ints("i j")
    lhs, rhs = inline((a @ b).T), inline(b.T @ a.T)
    kd.prove(smt.ForAll([i, j], lhs.at(i, j) == rhs.at(i, j)))


def test_rejected_as_in_numpy():
    x = var("x", (2, 3))
    with pytest.raises(NotImplementedError):
        x[var("i", (2,))]  # fancy indexing
    with pytest.raises(NotImplementedError):
        x[True]  # a bool index is a mask in NumPy, not 1
    with pytest.raises(IndexError):
        x[..., ...]
    with pytest.raises(np.exceptions.AxisError):
        x.sum(axis=5)
    with pytest.raises(ValueError):
        x.sum(axis=(0, 0))
    with pytest.raises(ValueError):
        x.transpose(0, 0)


def test_bool_arithmetic_left_out():
    p, x = var("p", (2,), BoolSort), var("x", (2,))
    for bad in [lambda: p + p, lambda: x * (x > 0), lambda: p.sum()]:
        with pytest.raises(TypeError):
            bad()
