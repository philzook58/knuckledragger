"""Tensors of static rank: the shape is a tuple of ``Int`` terms, the data one z3 term.

A rank-``r`` tensor of ``T`` is ``Tensor(shape, data, T)`` with ``data`` of sort
``Array(Int, ..., Int, T)`` (``r`` indices), or ``T`` itself when ``r == 0``.
Dimensions may be symbolic; the rank may not. This is the shape discipline of
``torch.export``: the rank is fixed when a program is traced, sizes may be symbols.

Data is zero outside the box ``0 <= i_k < shape[k]``, so tensors of one shape
are equal when their ``data`` are. Each operation is a Python function building
a lambda, and reading an entry of a lambda beta-reduces it: a pipeline of
elementwise operations, reshapes and slices fuses into one lambda, and only
reductions keep an inner lambda.

Element sorts: ``Int`` models NumPy ``int64`` (compiled to wasm, it traps where
NumPy would wrap), ``BitVec(32)`` models ``int32`` exactly, ``Bool`` models
``bool``. Division and modulus follow NumPy (floor, the sign of the divisor),
not SMT-LIB (Euclidean).

Broadcasting is decided in Python: a dimension that is not the literal 1 is
assumed to equal the others when they are not both literals (NumPy raises if
they differ; ``torch.export`` records a guard).

>>> a = Tensor((smt.IntVal(2), smt.IntVal(3)), smt.Const("a", data_sort(2, IntSort)), IntSort)
>>> b = transpose(pointwise(lambda x: x + 1, IntSort, a), [1, 0])
>>> b.shape
(3, 2)
>>> smt.simplify(b.get((0, 1)))  # both operations fused into one term
1 + Select(a, 1, 0)
>>> smt.simplify(b.get((0, 2)))  # outside the box
0
"""

import functools
import math
from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt

IntSort = smt.IntSort()
BoolSort = smt.BoolSort()


@dataclass
class Tensor:
    """Entries of sort ``dtype`` at the indices in the box of ``shape``."""

    shape: tuple[smt.ArithRef, ...]
    data: smt.ExprRef
    dtype: smt.SortRef

    @property
    def ndim(self) -> int:
        return len(self.shape)

    def get(self, ix) -> smt.ExprRef:
        """The entry at ``ix`` (terms or Python ints), beta-reducing a lambda."""
        assert len(ix) == len(self.shape)
        ix = tuple(smt.IntVal(i) if isinstance(i, int) else i for i in ix)
        if not ix:
            return self.data
        if isinstance(self.data, smt.QuantifierRef) and self.data.is_lambda():
            return smt.substitute_body(self.data, *ix)
        return smt.Select(self.data, *ix)


def data_sort(rank: int, dtype: smt.SortRef) -> smt.SortRef:
    """The sort of the data of a rank-``rank`` tensor."""
    return smt.ArraySort(*[IntSort] * rank, dtype) if rank else dtype


def in_box(shape, ix) -> smt.BoolRef:
    return smt.And(*[smt.And(0 <= i, i < d) for i, d in zip(ix, shape)])


def tabulate(shape, dtype, f) -> Tensor:
    """The tensor with entry ``f(ix)`` in the box and zero outside."""
    shape = tuple(simp(d) for d in shape)
    if not shape:
        return Tensor((), f(()), dtype)
    ix = tuple(smt.FreshConst(IntSort, prefix="i") for _ in shape)
    return Tensor(
        shape,
        smt.Lambda(list(ix), smt.If(in_box(shape, ix), f(ix), zero(dtype))),
        dtype,
    )


# Scalars.


def key(sort: smt.SortRef) -> str:
    """A short name for ``sort`` in generated definition names."""
    if isinstance(sort, smt.BitVecSortRef):
        return f"bv{sort.size()}"
    return str(sort)


def zero(sort: smt.SortRef) -> smt.ExprRef:
    return cast(0, sort)


def cast(v, sort: smt.SortRef) -> smt.ExprRef:
    """A Python scalar or an element term as an element of ``sort``, as NumPy's ``astype``."""
    if not isinstance(v, smt.ExprRef):
        if sort == BoolSort:
            return smt.BoolVal(bool(v))
        if isinstance(sort, smt.BitVecSortRef):
            return smt.BitVecVal(int(v), sort.size())
        return smt.IntVal(int(v))
    source = v.sort()
    if source == sort:
        return v
    if source == BoolSort:
        return smt.If(v, cast(1, sort), cast(0, sort))
    if sort == BoolSort:
        return v != cast(0, source)
    if source == IntSort and isinstance(sort, smt.BitVecSortRef):
        return smt.Int2BV(v, sort.size())
    if isinstance(source, smt.BitVecSortRef) and sort == IntSort:
        return smt.BV2Int(v, is_signed=True)
    if isinstance(source, smt.BitVecSortRef) and isinstance(sort, smt.BitVecSortRef):
        if sort.size() >= source.size():
            return smt.SignExt(sort.size() - source.size(), v)
        return smt.Extract(sort.size() - 1, 0, v)
    raise TypeError(f"cannot cast {v} to {sort}")


def to_index(x: smt.ExprRef) -> smt.ExprRef:
    """An element used as an index (fancy indexing): a signed ``Int``."""
    if isinstance(x.sort(), smt.BitVecSortRef):
        return smt.BV2Int(x, is_signed=True)
    return x


def floordiv(a, b):
    """NumPy ``//``: rounds toward minus infinity."""
    if isinstance(a.sort(), smt.BitVecSortRef):
        q, r = a / b, smt.SRem(a, b)  # bvsdiv truncates
        return smt.If(smt.And(r != 0, (r < 0) != (b < 0)), q - 1, q)
    # SMT-LIB div is floor for b > 0 and ceiling for b < 0.
    return smt.If(b >= 0, a / b, (-a) / (-b))


def mod(a, b):
    """NumPy ``%``: the sign of the divisor."""
    if isinstance(a.sort(), smt.BitVecSortRef):
        return a % b  # bvsmod
    return a - b * floordiv(a, b)


def maximum(a, b):
    return smt.If(a >= b, a, b)


def minimum(a, b):
    return smt.If(a <= b, a, b)


@functools.cache
def folds(sort: smt.SortRef) -> dict[str, smt.FuncDeclRef]:
    """Recursive folds over the first ``n`` values of ``f : Int -> sort``.

    ``argmax``/``argmin`` return the first position of the extremum, as NumPy
    does. ``max``/``min``/``arg*`` of an empty range are unspecified (NumPy
    raises).
    """
    k = key(sort)
    f = smt.Const("f", smt.ArraySort(IntSort, sort))
    n = smt.Int("n")
    if sort == BoolSort:
        all_ = smt.Function(f"all_{k}", f.sort(), IntSort, BoolSort)
        any_ = smt.Function(f"any_{k}", f.sort(), IntSort, BoolSort)
        count = smt.Function("count", f.sort(), IntSort, IntSort)
        # kth(f, i, j, n): the position of the i-th True at or after j.
        i, j = smt.Ints("i j")
        kth = smt.Function("kth", f.sort(), IntSort, IntSort, IntSort, IntSort)
        return {
            "all": kd.define(
                f"all_{k}", [f, n], smt.Or(n <= 0, smt.And(all_(f, n - 1), f[n - 1]))
            ),
            "any": kd.define(
                f"any_{k}", [f, n], smt.And(n > 0, smt.Or(any_(f, n - 1), f[n - 1]))
            ),
            "count": kd.define(
                "count",
                [f, n],
                smt.If(n <= 0, 0, count(f, n - 1) + smt.If(f[n - 1], 1, 0)),
            ),
            "kth": kd.define(
                "kth",
                [f, i, j, n],
                smt.If(
                    j >= n,
                    n,
                    smt.If(
                        f[j],
                        smt.If(i == 0, j, kth(f, i - 1, j + 1, n)),
                        kth(f, i, j + 1, n),
                    ),
                ),
            ),
        }
    sum_ = smt.Function(f"sum_{k}", f.sort(), IntSort, sort)
    max_ = smt.Function(f"max_{k}", f.sort(), IntSort, sort)
    min_ = smt.Function(f"min_{k}", f.sort(), IntSort, sort)
    argmax = smt.Function(f"argmax_{k}", f.sort(), IntSort, IntSort)
    argmin = smt.Function(f"argmin_{k}", f.sort(), IntSort, IntSort)
    return {
        "sum": kd.define(
            f"sum_{k}", [f, n], smt.If(n <= 0, zero(sort), sum_(f, n - 1) + f[n - 1])
        ),
        "max": kd.define(
            f"max_{k}", [f, n], smt.If(n <= 1, f[0], maximum(max_(f, n - 1), f[n - 1]))
        ),
        "min": kd.define(
            f"min_{k}", [f, n], smt.If(n <= 1, f[0], minimum(min_(f, n - 1), f[n - 1]))
        ),
        "argmax": kd.define(
            f"argmax_{k}",
            [f, n],
            smt.If(
                n <= 1,
                0,
                smt.If(f[n - 1] > f[argmax(f, n - 1)], n - 1, argmax(f, n - 1)),
            ),
        ),
        "argmin": kd.define(
            f"argmin_{k}",
            [f, n],
            smt.If(
                n <= 1,
                0,
                smt.If(f[n - 1] < f[argmin(f, n - 1)], n - 1, argmin(f, n - 1)),
            ),
        ),
    }


def fold(kind: str, f: smt.ExprRef, n: smt.ArithRef) -> smt.ExprRef:
    """``kind`` over ``f[0], ..., f[n-1]``. ``sum`` of Bools counts."""
    sort = f.sort().range()
    if kind == "sum" and sort == BoolSort:
        kind = "count"
    return folds(sort)[kind](f, n)


# Shapes and indices.


def simp(x):
    """Fold constants, so concrete shapes stay literal."""
    return smt.simplify(x) if isinstance(x, smt.ExprRef) else x


def normalize_index(n, i):
    """A possibly negative index into an axis of length ``n``."""
    i = smt.IntVal(i) if isinstance(i, int) else i
    return simp(smt.If(i < 0, i + n, i))


def normalize_slice(n, s: slice) -> tuple[smt.ArithRef, int, smt.ArithRef]:
    """``(start, step, length)`` of ``s`` on an axis of length ``n`` (CPython's
    ``slice.indices``), as terms in ``n``."""
    step = 1 if s.step is None else s.step
    assert step != 0, "slice step cannot be zero"
    n = smt.IntVal(n) if isinstance(n, int) else n
    lower, upper = (smt.IntVal(0), n) if step > 0 else (smt.IntVal(-1), n - 1)

    def bound(x, default):
        if x is None:
            return default
        x = smt.IntVal(x) if isinstance(x, int) else x
        x = smt.If(x < 0, x + n, x)
        return smt.If(x < lower, lower, smt.If(x > upper, upper, x))

    start = bound(s.start, upper if step < 0 else lower)
    stop = bound(s.stop, lower if step < 0 else upper)
    if step > 0:
        length = smt.If(stop > start, (stop - start + step - 1) / step, 0)
    else:
        length = smt.If(start > stop, (start - stop - step - 1) / (-step), 0)
    return simp(start), step, simp(length)


def ravel(shape, ix):
    """Row-major flat index."""
    k = smt.IntVal(0)
    for i, d in zip(ix, shape):
        k = k * d + i
    return k


def unravel(shape, k):
    ix = []
    for d in reversed(shape):
        ix.append(k % d)
        k = k / d
    return tuple(reversed(ix))


def _is_one(d) -> bool:
    return smt.is_int_value(d) and d.as_long() == 1


def broadcast(*shapes):
    """The shape that ``shapes`` broadcast to, aligned at the last axis."""
    rank = max(len(s) for s in shapes)
    padded = [(smt.IntVal(1),) * (rank - len(s)) + tuple(s) for s in shapes]
    out = []
    for dims in zip(*padded):
        rest = [d for d in dims if not _is_one(d)]
        literals = {d.as_long() for d in rest if smt.is_int_value(d)}
        if len(literals) > 1:
            raise ValueError(f"shapes {shapes} do not broadcast")
        out.append(rest[0] if rest else smt.IntVal(1))
    return tuple(out)


def broadcast_index(shape, ix):
    """The entry of an operand of ``shape`` that output index ``ix`` reads."""
    ix = ix[len(ix) - len(shape) :]
    return tuple(smt.IntVal(0) if _is_one(d) else i for d, i in zip(shape, ix))


def size(a: Tensor) -> smt.ArithRef:
    return simp(math.prod(a.shape, start=smt.IntVal(1)))


# Operations.


def _seq_literal(elems: list[smt.ExprRef], sort: smt.SortRef) -> smt.SeqRef:
    """The sequence of ``elems`` as a balanced ``Concat`` tree, so its depth
    (and the wasm compiler's recursion) is logarithmic in its length."""
    if len(elems) <= 1:
        return smt.Unit(elems[0]) if elems else smt.Empty(smt.SeqSort(sort))
    mid = len(elems) // 2
    return smt.Concat(_seq_literal(elems[:mid], sort), _seq_literal(elems[mid:], sort))


@functools.cache
def _literal_fn(shape: tuple[int, ...], dtype: smt.SortRef) -> smt.FuncDeclRef:
    """``s |->`` the tensor of ``shape`` whose entries are ``s`` in row-major order."""
    s = smt.Const("s", smt.SeqSort(dtype))
    t = tabulate(tuple(map(smt.IntVal, shape)), dtype, lambda ix: s[ravel(shape, ix)])
    return kd.define(f"literal_{key(dtype)}_{'x'.join(map(str, shape))}", [s], t.data)


def literal(shape: tuple[int, ...], elems: list[smt.ExprRef], dtype) -> smt.ExprRef:
    """The data of the tensor of ``shape`` with entries ``elems`` in row-major order."""
    assert len(elems) == math.prod(shape)
    if not shape:
        return elems[0]
    return _literal_fn(tuple(shape), dtype)(_seq_literal(elems, dtype))


def full(shape, v, dtype) -> Tensor:
    return tabulate(shape, dtype, lambda ix: v)


def iota(n, dtype) -> Tensor:
    return tabulate((n,), dtype, lambda ix: cast(ix[0], dtype))


def eye(n, dtype) -> Tensor:
    return tabulate((n, n), dtype, lambda ix: cast(ix[0] == ix[1], dtype))


def pointwise(f, dtype, *args: Tensor) -> Tensor:
    """``f`` of the entries of ``args``, broadcast against each other."""
    shape = broadcast(*(a.shape for a in args))
    return tabulate(
        shape,
        dtype,
        lambda ix: f(*(a.get(broadcast_index(a.shape, ix)) for a in args)),
    )


def reduce(kind: str, a: Tensor, axis: int) -> Tensor:
    """A fold of ``kind`` (see ``folds``) along ``axis``."""
    shape = a.shape[:axis] + a.shape[axis + 1 :]
    out = IntSort if kind in ("argmax", "argmin") else a.dtype
    out = IntSort if kind == "sum" and a.dtype == BoolSort else out

    def entry(ix):
        j = smt.FreshConst(IntSort, prefix="j")
        row = smt.Lambda(j, a.get(ix[:axis] + (j,) + ix[axis:]))
        return fold(kind, row, a.shape[axis])

    return tabulate(shape, out, entry)


def cumsum(a: Tensor, axis: int) -> Tensor:
    def entry(ix):
        j = smt.FreshConst(IntSort, prefix="j")
        row = smt.Lambda(j, a.get(ix[:axis] + (j,) + ix[axis + 1 :]))
        return fold("sum", row, ix[axis] + 1)

    return tabulate(a.shape, a.dtype, entry)


def transpose(a: Tensor, perm: list[int]) -> Tensor:
    """Axis ``k`` of the result is axis ``perm[k]`` of ``a``."""
    inverse = [perm.index(k) for k in range(len(perm))]
    return tabulate(
        [a.shape[p] for p in perm],
        a.dtype,
        lambda ix: a.get(tuple(ix[q] for q in inverse)),
    )


def reshape(a: Tensor, shape) -> Tensor:
    """The row-major entries of ``a`` in ``shape``, of the same size."""
    # Leading dimensions shared by both shapes keep their indices; only the
    # rest is raveled, so symbolic batch sizes stay out of the div/mod.
    p = 0
    while p < min(len(shape), len(a.shape)) and shape[p].eq(a.shape[p]):
        p += 1
    return tabulate(
        shape,
        a.dtype,
        lambda ix: a.get(ix[:p] + unravel(a.shape[p:], ravel(shape[p:], ix[p:]))),
    )


def take(a: Tensor, axis: int, i) -> Tensor:
    """The slice at index ``i`` of ``axis``, which is dropped."""
    shape = a.shape[:axis] + a.shape[axis + 1 :]
    return tabulate(shape, a.dtype, lambda ix: a.get(ix[:axis] + (i,) + ix[axis:]))


def slice_axis(a: Tensor, axis: int, start, step: int, length) -> Tensor:
    shape = a.shape[:axis] + (length,) + a.shape[axis + 1 :]
    return tabulate(
        shape,
        a.dtype,
        lambda ix: a.get(ix[:axis] + (start + step * ix[axis],) + ix[axis + 1 :]),
    )


def expand_dims(a: Tensor, axis: int) -> Tensor:
    shape = a.shape[:axis] + (smt.IntVal(1),) + a.shape[axis:]
    return tabulate(shape, a.dtype, lambda ix: a.get(ix[:axis] + ix[axis + 1 :]))


def concat(a: Tensor, b: Tensor, axis: int) -> Tensor:
    n = a.shape[axis]
    shape = a.shape[:axis] + (n + b.shape[axis],) + a.shape[axis + 1 :]
    return tabulate(
        shape,
        a.dtype,
        lambda ix: smt.If(
            ix[axis] < n,
            a.get(ix),
            b.get(ix[:axis] + (ix[axis] - n,) + ix[axis + 1 :]),
        ),
    )


def gather(a: Tensor, index: Tensor) -> Tensor:
    """``a[index]``: rows of ``a`` at the (possibly negative) entries of ``index``."""
    r = len(index.shape)

    def entry(ix):
        i = normalize_index(a.shape[0], to_index(index.get(ix[:r])))
        return a.get((i,) + ix[r:])

    return tabulate(index.shape + a.shape[1:], a.dtype, entry)


def compress(a: Tensor, mask: Tensor) -> Tensor:
    """The entries of 1-D ``a`` where ``mask`` is true, in order."""
    k = smt.FreshConst(IntSort, prefix="k")
    m, n = smt.Lambda(k, mask.get((k,))), mask.shape[0]
    count = folds(BoolSort)["count"](m, n)
    kth = folds(BoolSort)["kth"]
    return tabulate((count,), a.dtype, lambda ix: a.get((kth(m, ix[0], 0, n),)))


def diagonal(a: Tensor) -> Tensor:
    return tabulate(
        (minimum(a.shape[0], a.shape[1]),),
        a.dtype,
        lambda ix: a.get((ix[0], ix[0])),
    )
