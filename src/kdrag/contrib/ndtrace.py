"""Trace NumPy code into z3 terms that mean what the code computes, and back.

An array of shape ``(n0, ..., nk)`` (Python ints, fixed by tracing) is a term
``f : Array(Int, ..., Int, T)`` with one index per axis, or a ``T`` term when the
shape is ``()``. Entries outside the shape are unspecified. ``Int64``, the
64-bit bitvectors, models ``int64`` and wraps around as NumPy does; ``Bool``
models ``bool``, for comparisons, logic and ``where`` (no arithmetic on bools).

NumPy code runs on ``Tensor`` through NumPy's dispatch protocols, and each NumPy
function it calls is one of two kinds:

- A view (broadcasting, transpose, slicing, reshape) is ``x ∘ phi`` for an index
  map ``phi``: ``reindex`` builds the lambda. Broadcasting is a binder the body
  ignores, and views of views fuse.
- A computation applies a defined function named after the NumPy function, with
  the rank appended. It takes its arrays, then its output shape, then the size
  of the axis it reduces over. ``ELEMENTWISE`` gives each elementwise NumPy
  function its meaning on entries; a reduction like ``np.sum`` is ``np.add.reduce``,
  the fold of ``add`` from ``np.add.identity``; ``matmul`` is ``add.reduce`` of
  ``multiply``.

>>> x, w, b = var("x", (2, 3)), var("w", (3, 4)), var("b", (4,))
>>> y = np.maximum(x @ w + b, 0).sum(axis=1)
>>> print(ssa(y))
%0 = matmul2(x, w, 2, 4, 3)
%1 = add2(%0, Lambda([i!..., i!...], b[i!...]), 2, 4)
%2 = maximum2(%1, Lambda([i!..., i!...], 0), 2, 4)
%3 = add.reduce2(%2, 2, 4)
return %3
>>> add2 = elementwise_op(np.add, (Int64, Int64), 2)
>>> add2.defn.thm
ForAll([a0, a1, n0, n1],
       add2(a0, a1, n0, n1) ==
       (Lambda([i0, i1], Select(a0, i0, i1) + Select(a1, i0, i1))))

``inline`` unfolds the definitions into one lambda, for proofs; the folds stay:

>>> inline(y).at(0)
add.reduce(Lambda(j, ...), 4)

``to_numpy`` runs each computation as its NumPy function, and evaluates each
view's lambda on an index grid:

>>> v = np.array([[1, -2, 3], [0, 1, 0]])
>>> inputs = {x.f: v, w.f: np.ones((3, 4), int), b.f: np.arange(4)}
>>> to_numpy(y, inputs)
array([14, 10])

``evaluate`` instead unfolds every definition, folds too, and lets z3 compute:

>>> evaluate(y, inputs)
array([14, 10])
"""

import functools
import math
import operator
from typing import Any, Callable

import numpy as np
import z3
from numpy.lib.array_utils import normalize_axis_tuple

import kdrag as kd
import kdrag.smt as smt
import kdrag.utils as utils

IntSort = smt.IntSort()  # indices and sizes
Int64 = smt.BitVecSort(64)
BoolSort = smt.BoolSort()

HANDLED = {}  # NumPy function -> implementation on Tensors
CONSTANTS = {}  # name -> (constant, value) for arrays met while tracing


class Tensor(np.lib.mixins.NDArrayOperatorsMixin):
    """An array of static ``shape``: ``f`` maps an index tuple to the entry."""

    def __init__(self, shape: tuple[int, ...], f: smt.ExprRef) -> None:
        self.shape = tuple(shape)
        self.f = f

    @property
    def ndim(self) -> int:
        return len(self.shape)

    @property
    def sort(self) -> smt.SortRef:
        """The sort of the entries."""
        return self.f.sort().range() if self.shape else self.f.sort()

    def at(self, *ix) -> smt.ExprRef:
        """The entry at ``ix`` (terms or Python ints), beta-reducing a lambda."""
        assert len(ix) == self.ndim
        ix = [smt.IntVal(i) if isinstance(i, int) else i for i in ix]
        if not ix:
            return self.f
        if isinstance(self.f, smt.QuantifierRef) and self.f.is_lambda():
            return smt.substitute_body(self.f, *ix)
        return smt.Select(self.f, *ix)

    def __repr__(self) -> str:
        return f"Tensor({self.shape}, {self.f})"

    def __array_ufunc__(self, ufunc, method, *inputs, **kwargs):
        if kwargs.keys() - {"axis"}:
            return NotImplemented
        if method == "__call__" and ufunc is np.matmul:
            return matmul(*inputs)
        if method == "__call__" and ufunc in ELEMENTWISE:
            return elementwise(ufunc, *inputs)
        if method == "reduce" and ufunc in ELEMENTWISE:
            return reduce(ufunc, inputs[0], kwargs.get("axis", 0))
        return NotImplemented

    def __array_function__(self, func, types, args, kwargs):
        if func not in HANDLED:
            return NotImplemented
        return HANDLED[func](*args, **kwargs)

    def __getitem__(self, key) -> "Tensor":
        return getitem(self, key)

    # Methods NumPy code calls directly.
    @property
    def T(self) -> "Tensor":
        return transpose(self)

    def transpose(self, *axes) -> "Tensor":
        return transpose(self, axes[0] if len(axes) == 1 else axes or None)

    def reshape(self, *shape) -> "Tensor":
        return reshape(self, shape[0] if len(shape) == 1 else shape)

    def sum(self, axis=None) -> "Tensor":
        return reduce(np.add, self, axis)

    def prod(self, axis=None) -> "Tensor":
        return reduce(np.multiply, self, axis)

    def max(self, axis=None) -> "Tensor":
        return reduce(np.maximum, self, axis)

    def min(self, axis=None) -> "Tensor":
        return reduce(np.minimum, self, axis)


def implements(*funcs):
    """Register the decorated function as the ``Tensor`` version of NumPy's ``funcs``."""

    def register(impl):
        for func in funcs:
            HANDLED[func] = impl
        return impl

    return register


def tabulate(shape, body) -> Tensor:
    """The tensor whose entry at ``ix`` is ``body(*ix)``."""
    shape = tuple(shape)
    if not shape:
        return Tensor((), body())
    ix = [smt.FreshConst(IntSort, prefix="i") for _ in shape]
    return Tensor(shape, smt.Lambda(ix, body(*ix)))


def array_sort(rank: int, sort: smt.SortRef) -> smt.SortRef:
    """The sort of rank-``rank`` arrays of ``sort``."""
    return smt.ArraySort(*[IntSort] * rank, sort) if rank else sort


def sizes(prefix: str, rank: int) -> list[smt.ArithRef]:
    """``prefix0, prefix1, ...``: index or size variables for a definition."""
    return [smt.Int(f"{prefix}{k}") for k in range(rank)]


def entry(a: smt.ExprRef, ix) -> smt.ExprRef:
    """``a[ix]`` for a term of ``array_sort``."""
    return smt.Select(a, *ix) if ix else a


def var(name: str, shape: tuple[int, ...], sort: smt.SortRef = Int64) -> Tensor:
    """An input tensor named ``name``."""
    return Tensor(tuple(shape), smt.Const(name, array_sort(len(shape), sort)))


def literal(v, sort: smt.SortRef) -> smt.ExprRef:
    return smt.BoolVal(bool(v)) if sort == BoolSort else smt.BitVecVal(int(v), 64)


def as_tensor(x) -> Tensor:
    """A tensor; a scalar becomes a literal, an array a constant kept in ``CONSTANTS``."""
    if isinstance(x, Tensor):
        return x
    x = np.asarray(x)
    if x.dtype == np.bool_:
        sort = BoolSort
    elif x.dtype == np.int64:
        sort = Int64
    else:
        raise NotImplementedError(f"no element sort for dtype {x.dtype}")
    if x.ndim == 0:
        return Tensor((), literal(x.item(), sort))
    c = smt.FreshConst(array_sort(x.ndim, sort), prefix="const")  # no clash with var
    CONSTANTS[str(c)] = (c, x)
    return Tensor(x.shape, c)


# Views.


def reindex(x: Tensor, shape, phi) -> Tensor:
    """The view ``x ∘ phi``: its entry at ``ix`` is ``x`` at ``phi(*ix)``."""
    return tabulate(shape, lambda *ix: x.at(*phi(*ix)))


@implements(np.broadcast_to)
def broadcast_to(x, shape) -> Tensor:
    """New leading axes and stretched size-1 axes are indices the entry ignores."""
    x, shape = as_tensor(x), tuple(shape)
    if np.broadcast_shapes(x.shape, shape) != shape:
        raise ValueError(f"cannot broadcast {x.shape} to {shape}")
    if x.shape == shape:
        return x
    lead = len(shape) - x.ndim
    return reindex(
        x, shape, lambda *ix: [0 if d == 1 else i for d, i in zip(x.shape, ix[lead:])]
    )


@implements(np.transpose)
def transpose(x, axes=None) -> Tensor:
    x = as_tensor(x)
    axes = range(x.ndim)[::-1] if axes is None else normalize_axis_tuple(axes, x.ndim)
    if sorted(axes) != list(range(x.ndim)):
        raise ValueError(f"axes {axes} are not a permutation of {x.ndim} axes")
    if list(axes) == list(range(x.ndim)):
        return x
    inverse = np.argsort(axes)
    return reindex(x, [x.shape[a] for a in axes], lambda *ix: [ix[k] for k in inverse])


def ravel(shape, ix) -> smt.ArithRef | int:
    """The row-major flat index of ``ix`` in ``shape``."""
    k = 0
    for d, i in zip(shape, ix):
        k = i if isinstance(k, int) and k == 0 else k * d + i
    return k


@implements(np.reshape)
def reshape(x, shape) -> Tensor:
    x = as_tensor(x)
    shape = (shape,) if isinstance(shape, int) else tuple(shape)
    if -1 in shape:
        known = math.prod(d for d in shape if d != -1)
        shape = tuple(math.prod(x.shape) // known if d == -1 else d for d in shape)
    if math.prod(shape) != math.prod(x.shape):
        raise ValueError(f"cannot reshape {x.shape} into {shape}")
    if shape == x.shape:
        return x

    def unravel(*ix):
        k, src = ravel(shape, ix), []
        for d in reversed(x.shape):
            src.append(k % d)
            k = k // d if isinstance(k, int) else k / d  # k is 0 only for shape ()
        return src[::-1]

    return reindex(x, shape, unravel)


def affine(start: int, step: int, i: smt.ArithRef) -> smt.ArithRef:
    """``start + step * i``, leaving out a zero ``start`` and a unit ``step``."""
    i = i if step == 1 else step * i
    return i if start == 0 else start + i


def getitem(x: Tensor, key) -> Tensor:
    """Basic indexing: ints, slices, ``None`` and ``...``."""
    key = key if isinstance(key, tuple) else (key,)
    for k in key:
        basic = isinstance(k, (int, slice)) and not isinstance(k, bool)
        if not (k is None or k is Ellipsis or basic):
            raise NotImplementedError(f"index {k!r}: only basic indexing is traced")
    real = sum(k is not None and k is not Ellipsis for k in key)
    dots = [n for n, k in enumerate(key) if k is Ellipsis]
    if len(dots) > 1:
        raise IndexError("an index can only have a single ellipsis ('...')")
    fill = (slice(None),) * (x.ndim - real)
    key = key[: dots[0]] + fill + key[dots[0] + 1 :] if dots else key + fill
    shape, plan = [], []  # plan: per axis of x, its index from the output index
    for k in key:
        if k is None:
            shape.append(1)
            continue
        d = x.shape[len(plan)]
        if isinstance(k, int):
            if not -d <= k < d:
                raise IndexError(f"index {k} is out of bounds for size {d}")
            plan.append(lambda ix, k=k % d: k)
        else:
            start, _, step = k.indices(d)
            plan.append(
                lambda ix, pos=len(shape), start=start, step=step: affine(
                    start, step, ix[pos]
                )
            )
            shape.append(len(range(*k.indices(d))))
    return reindex(x, shape, lambda *ix: [p(ix) for p in plan])


# The meaning of NumPy's elementwise functions on entries. On bitvectors z3's
# comparisons, ``/`` and ``%`` (sign of the divisor, as in NumPy) are signed.


def entries(sort: smt.SortRef, op):
    """``op`` on entries of ``sort`` only: NumPy's conversions between bool and
    int are left out."""

    def f(*xs):
        if any(x.sort() != sort for x in xs):
            raise TypeError(f"expected {sort} entries, got {[x.sort() for x in xs]}")
        return op(*xs)

    return f


def floor_divide(a, b):
    # z3's / truncates toward zero; NumPy floors, and gives 0 for a zero divisor.
    q = a / b
    q = smt.If(smt.And(smt.SRem(a, b) != 0, smt.Xor(a < 0, b < 0)), q - 1, q)
    return smt.If(b == 0, 0, q)


def where(c, x, y):
    if c.sort() != BoolSort or x.sort() != y.sort():
        raise TypeError(
            f"where: expected a Bool and two entries of one sort, got {c, x, y}"
        )
    return smt.If(c, x, y)


ELEMENTWISE: dict[Any, Callable[..., Any]] = {
    np.add: entries(Int64, operator.add),
    np.subtract: entries(Int64, operator.sub),
    np.multiply: entries(Int64, operator.mul),
    np.negative: entries(Int64, operator.neg),
    np.absolute: entries(Int64, lambda a: smt.If(a >= 0, a, -a)),
    np.square: entries(Int64, lambda a: a * a),
    np.floor_divide: entries(Int64, floor_divide),
    np.remainder: entries(Int64, lambda a, b: smt.If(b == 0, 0, a % b)),
    np.maximum: entries(Int64, lambda a, b: smt.If(a >= b, a, b)),
    np.minimum: entries(Int64, lambda a, b: smt.If(a <= b, a, b)),
    np.bitwise_and: entries(Int64, operator.and_),
    np.bitwise_or: entries(Int64, operator.or_),
    np.bitwise_xor: entries(Int64, operator.xor),
    np.invert: entries(Int64, operator.invert),
    np.equal: entries(Int64, operator.eq),
    np.not_equal: entries(Int64, operator.ne),
    np.less: entries(Int64, operator.lt),
    np.less_equal: entries(Int64, operator.le),
    np.greater: entries(Int64, operator.gt),
    np.greater_equal: entries(Int64, operator.ge),
    np.logical_and: entries(BoolSort, smt.And),
    np.logical_or: entries(BoolSort, smt.Or),
    np.logical_xor: entries(BoolSort, smt.Xor),
    np.logical_not: entries(BoolSort, smt.Not),
    np.where: where,
}

# NumPy's reductions, as the binary function they fold.
REDUCTIONS = {
    np.sum: np.add,
    np.prod: np.multiply,
    np.max: np.maximum,
    np.amax: np.maximum,
    np.min: np.minimum,
    np.amin: np.minimum,
    np.all: np.logical_and,
    np.any: np.logical_or,
}


# Operations: definitions generated per rank, with their NumPy functions.

# Each defined operation with its NumPy function, its number of array
# arguments, and their shapes as a function of its sizes.
OPS: dict[smt.FuncDeclRef, tuple] = {}
FOLDS: set[smt.FuncDeclRef] = set()  # the folds u.reduce(f, n)


def op(name: str, arrays: list, sizes: list, body, numpy, shapes) -> smt.FuncDeclRef:
    """Define ``name(*arrays, *sizes) = body``, computed in NumPy as ``numpy(*arrays)``.

    ``shapes(*sizes)`` are the shapes of the arrays.
    """
    f = kd.define(name, arrays + sizes, body)
    OPS[f] = (numpy, len(arrays), shapes)
    return f


@functools.cache
def elementwise_op(func, sorts: tuple[smt.SortRef, ...], rank: int) -> smt.FuncDeclRef:
    """``func{rank}(a0, a1, ..., n0, n1, ...)``: ``ELEMENTWISE[func]`` at every index."""
    args = [smt.Const(f"a{k}", array_sort(rank, s)) for k, s in enumerate(sorts)]
    ix, shape = sizes("i", rank), sizes("n", rank)
    body = ELEMENTWISE[func](*[entry(a, ix) for a in args])
    body = smt.Lambda(ix, body) if ix else body
    return op(
        f"{func.__name__}{rank}", args, shape, body, func, lambda *n: [n] * len(args)
    )


@functools.cache
def fold(u: np.ufunc, sort: smt.SortRef) -> smt.FuncDeclRef:
    """``u.reduce(f, n)``: ``f[0], ..., f[n - 1]`` combined by ``u``, by recursion on ``n``.

    The empty fold is ``u.identity``, or unspecified when ``u`` has none (NumPy raises).
    """
    f, n = smt.Const("f", smt.ArraySort(IntSort, sort)), smt.Int("n")
    rec = smt.Function(f"{u.__name__}.reduce", f.sort(), IntSort, sort)
    step = ELEMENTWISE[u](rec(f, n - 1), f[n - 1])
    if u.identity is None:
        body = smt.If(n <= 1, f[0], step)
    else:
        body = smt.If(n <= 0, literal(u.identity, sort), step)
    rec = kd.define(rec.name(), [f, n], body)
    FOLDS.add(rec)
    return rec


@functools.cache
def reduce_op(u: np.ufunc, sort: smt.SortRef, rank: int) -> smt.FuncDeclRef:
    """``u.reduce{rank}(a, n0, ..., n)``: ``a`` folded by ``u`` over its last axis, of size ``n``."""
    a, n, j = smt.Const("a", array_sort(rank, sort)), smt.Int("n"), smt.Int("j")
    ix, shape = sizes("i", rank - 1), sizes("n", rank - 1)
    body = fold(u, sort)(smt.Lambda([j], entry(a, [*ix, j])), n)
    body = smt.Lambda(ix, body) if ix else body
    numpy = functools.partial(u.reduce, axis=-1)
    return op(
        f"{u.__name__}.reduce{rank}", [a], [*shape, n], body, numpy, lambda *n: [n]
    )


@functools.cache
def matmul_op(sa: smt.SortRef, sb: smt.SortRef, rank: int) -> smt.FuncDeclRef:
    """``matmul{rank}(a, b, n0, ..., n, p, m)``: ``(..., n, m) @ (..., m, p)``,
    ``add.reduce`` of ``multiply`` over the shared axis."""
    a, b = smt.Const("a", array_sort(rank, sa)), smt.Const("b", array_sort(rank, sb))
    i, j, k, n, m, p = smt.Ints("i j k n m p")
    batch, shape = sizes("i", rank - 2), sizes("n", rank - 2)
    prod = ELEMENTWISE[np.multiply](entry(a, [*batch, i, j]), entry(b, [*batch, j, k]))
    body = smt.Lambda(
        [*batch, i, k], fold(np.add, prod.sort())(smt.Lambda([j], prod), m)
    )

    def shapes(*s):
        *batch, n, p, m = s
        return [(*batch, n, m), (*batch, m, p)]

    return op(f"matmul{rank}", [a, b], [*shape, n, p, m], body, np.matmul, shapes)


def elementwise(func, *xs) -> Tensor:
    """``func`` on ``xs`` broadcast to a common shape."""
    xs = [as_tensor(x) for x in xs]
    shape = np.broadcast_shapes(*[x.shape for x in xs])
    xs = [broadcast_to(x, shape) for x in xs]
    f = elementwise_op(func, tuple(x.sort for x in xs), len(shape))
    return Tensor(shape, f(*[x.f for x in xs], *shape))


implements(np.where)(functools.partial(elementwise, np.where))


def reduce(u: np.ufunc, x, axis=None) -> Tensor:
    """``u.reduce`` over ``axis`` (an int, a tuple, or every axis), one axis at a time."""
    x = as_tensor(x)
    axes = range(x.ndim) if axis is None else normalize_axis_tuple(axis, x.ndim)
    for k in sorted(axes, reverse=True):
        last = transpose(x, [*range(k), *range(k + 1, x.ndim), k])
        f = reduce_op(u, x.sort, x.ndim)(last.f, *last.shape)
        x = Tensor(x.shape[:k] + x.shape[k + 1 :], f)
    return x


for _func, _u in REDUCTIONS.items():
    implements(_func)(functools.partial(reduce, _u))


def matmul(a, b) -> Tensor:
    """``a @ b``: batch axes broadcast, 1-D operands as in NumPy."""
    a, b = as_tensor(a), as_tensor(b)
    vec_a, vec_b = a.ndim == 1, b.ndim == 1
    if vec_a:
        a = a[None]
    if vec_b:
        b = b[:, None]
    (n, m), (m1, p) = a.shape[-2:], b.shape[-2:]
    if m != m1:
        raise ValueError(f"matmul: shapes {a.shape} and {b.shape} do not align")
    batch = np.broadcast_shapes(a.shape[:-2], b.shape[:-2])
    a = broadcast_to(a, (*batch, n, m))
    b = broadcast_to(b, (*batch, m, p))
    f = matmul_op(a.sort, b.sort, len(batch) + 2)
    out = Tensor((*batch, n, p), f(a.f, b.f, *batch, n, p, m))
    if vec_b:
        out = out[..., 0]
    if vec_a:
        out = out[..., 0] if vec_b else out[..., 0, :]
    return out


@implements(np.dot)
def dot(a, b) -> Tensor:
    """``np.dot`` agrees with ``a @ b`` up to two dimensions."""
    if as_tensor(a).ndim > 2 or as_tensor(b).ndim > 2:
        raise NotImplementedError("np.dot of arrays above 2-D")
    return matmul(a, b)


def inline(x: Tensor) -> Tensor:
    """``x`` with its operations unfolded and beta-reduced: one fused lambda."""
    f = x.f
    while not (g := kd.rewrite.unfold(f, decls=list(OPS))).eq(f):
        f = g
    return Tensor(x.shape, kd.rewrite.beta(f))


# Printing.


def one_line(e: smt.ExprRef) -> str:
    """``e`` as z3 prints it, without its line breaks."""
    return " ".join(str(e).split())


def ssa(x: Tensor) -> str:
    """The trace as SSA: a line per operation, innermost first, views inline.

    An application of an operation is a closed term, so it gets a name even
    where it sits under a view's lambda. As in Appel's "SSA is functional
    programming", this is only printing: the term is the program.
    """
    subst, lines, seen = [], [], set()

    def walk(e: smt.ExprRef) -> None:
        if e.get_id() in seen:
            return
        seen.add(e.get_id())
        for c in [e.body()] if isinstance(e, smt.QuantifierRef) else e.children():
            walk(c)
        if smt.is_app(e) and e.decl() in OPS:
            v = smt.Const(f"%{len(subst)}", e.sort())
            lines.append(f"{v} = {one_line(smt.substitute(e, *subst))}")
            subst.append((e, v))

    walk(x.f)
    lines.append(f"return {one_line(smt.substitute(x.f, *subst))}")
    return "\n".join(lines)


# Interpreting.

# NumPy versions of the index arithmetic in views.
NUMPY: dict[int, Callable[..., Any]] = {
    z3.Z3_OP_ADD: np.add,
    z3.Z3_OP_SUB: np.subtract,
    z3.Z3_OP_MUL: np.multiply,
    z3.Z3_OP_UMINUS: np.negative,
    z3.Z3_OP_IDIV: np.floor_divide,  # divisors are sizes, so floor is z3's div
    z3.Z3_OP_MOD: np.mod,
}


def to_numpy(x: Tensor, inputs: dict) -> np.ndarray:
    """Interpret the trace ``x`` in NumPy, the input terms replaced by arrays.

    An operation runs as its NumPy function, once however often it is read. A
    view's lambda is evaluated on an index grid of the shape the operation
    reading it gives (``x.shape`` at the top), so ``Select`` is NumPy indexing.
    """
    # Keyed by AST id; the term is kept so z3 cannot reuse its id (#235).
    env: dict[int, tuple[smt.ExprRef, Any]] = {
        k.get_id(): (k, np.asarray(v)) for k, v in inputs.items()
    }

    def array(e: smt.ExprRef, shape: tuple[int, ...]):
        if not isinstance(e, smt.QuantifierRef):
            return value(e)
        grid = [smt.FreshConst(IntSort, prefix="i") for _ in shape]
        for k, (g, n) in enumerate(zip(grid, shape)):
            axes = [-1 if a == k else 1 for a in range(len(shape))]
            env[g.get_id()] = g, np.arange(n).reshape(axes)
        return np.broadcast_to(value(smt.substitute_body(e, *grid)), shape)

    def value(e: smt.ExprRef):
        if e.get_id() in env:
            return env[e.get_id()][1]
        if isinstance(e, smt.IntNumRef):
            v = e.as_long()
        elif isinstance(e, smt.BitVecNumRef):
            v = np.int64(e.as_signed_long())
        elif smt.is_true(e) or smt.is_false(e):
            v = smt.is_true(e)
        elif smt.is_const(e) and str(e) in CONSTANTS:
            v = CONSTANTS[str(e)][1]
        elif e.decl() in OPS:
            numpy, arity, shapes = OPS[e.decl()]
            args, sizes = (
                e.children()[:arity],
                [n.as_long() for n in e.children()[arity:]],
            )
            v = numpy(*[array(a, s) for a, s in zip(args, shapes(*sizes))])
        elif smt.is_select(e):
            base, *ix = e.children()
            v = value(base)[tuple(value(i) for i in ix)]
        elif e.decl().kind() in NUMPY:
            f, args = NUMPY[e.decl().kind()], [value(c) for c in e.children()]
            v = functools.reduce(f, args) if getattr(f, "nin", 0) == 2 else f(*args)
        else:
            raise ValueError(f"to_numpy: no input or NumPy meaning for {e}")
        env[e.get_id()] = e, v
        return v

    return np.array(array(x.f, x.shape))


def evaluate(x: Tensor, inputs: dict) -> np.ndarray:
    """The meaning of ``x`` as z3 computes it, the input terms replaced by arrays.

    Each input becomes stores into a constant array; then the definitions,
    folds included, are unfolded and simplified until nothing changes.
    """

    def store(v: np.ndarray, sort: smt.SortRef) -> smt.ExprRef:
        if v.ndim == 0:
            return literal(v.item(), sort)
        a = smt.Lambda(sizes("i", v.ndim), literal(0, sort))
        for ix, vi in np.ndenumerate(v):
            a = smt.Store(a, *[smt.IntVal(i) for i in ix], literal(vi, sort))
        return a

    def elem(t: smt.ExprRef) -> smt.SortRef:
        return t.sort().range() if smt.is_array(t) else t.sort()

    used = {str(c): CONSTANTS[str(c)] for c in utils.consts(x.f) if str(c) in CONSTANTS}
    data = [*inputs.items(), *used.values()]
    f = smt.substitute(x.f, *[(t, store(np.asarray(v), elem(t))) for t, v in data])
    while not (g := smt.simplify(kd.rewrite.unfold(f, decls=[*OPS, *FOLDS]))).eq(f):
        f = g

    def value(e: smt.ExprRef):
        if isinstance(e, smt.BitVecNumRef):
            return e.as_signed_long()
        if smt.is_true(e) or smt.is_false(e):
            return smt.is_true(e)
        raise ValueError(f"evaluate: no value for {e}")

    y = Tensor(x.shape, f)
    out = [value(smt.simplify(y.at(*ix))) for ix in np.ndindex(x.shape)]
    dtype = np.bool_ if x.sort == BoolSort else np.int64
    return np.array(out, dtype=dtype).reshape(x.shape)
