"""A NumPy-compatible front end over static-rank tensors.

``NumPy()`` is used like the ``numpy`` module and its arrays like
``numpy.ndarray``, so one program runs on NumPy and on z3 terms (see
``examples``). The NumPy conventions that need no data (dtypes, broadcasting,
negative axes, slices, ``Ellipsis`` and ``None``, 1-D promotion in ``matmul``)
are elaborated in Python into ``tensor`` operations.

``array`` makes each literal a fresh input constant, recorded in ``inputs``
with the data it stands for, so a program's terms are over its inputs.

>>> np = NumPy()
>>> a = np.arange(6).reshape(2, 3)
>>> (a.T @ a).shape
(3, 3)

Not modeled: views. Assigning to a slice of ``a`` changes ``a`` in NumPy, and
here only the array assigned to.
"""

import math

import kdrag.smt as smt
from kdrag.contrib.ndarray import tensor
from kdrag.contrib.ndarray.tensor import (
    BoolSort,
    IntSort,
    Tensor,
    cast,
    floordiv,
    maximum,
    minimum,
    mod,
    normalize_index,
    normalize_slice,
    simp,
)

_DTYPES = {
    "int64": IntSort,
    "int32": smt.BitVecSort(32),
    "bool": BoolSort,
    "bool_": BoolSort,
}


def _sort(dtype) -> smt.SortRef:
    """A z3 sort, or a NumPy dtype such as ``numpy.int32`` given by name or type."""
    if isinstance(dtype, smt.SortRef):
        return dtype
    name = getattr(dtype, "__name__", dtype)
    if name not in _DTYPES:
        raise TypeError(f"dtype {dtype} is not one of {', '.join(_DTYPES)}")
    return _DTYPES[name]


def _flatten(obj) -> tuple[tuple[int, ...], list]:
    """The shape and row-major entries of nested lists or tuples."""
    if not isinstance(obj, (list, tuple)):
        return (), [obj]
    parts = [_flatten(x) for x in obj]
    shapes = {shape for shape, _ in parts}
    if len(shapes) > 1:
        raise ValueError(f"ragged nested sequence {obj}")
    inner = shapes.pop() if shapes else ()
    return (len(obj),) + inner, [v for _, values in parts for v in values]


class ndarray:
    def __init__(self, np: "NumPy", v: Tensor):
        self.np, self.v = np, v

    @property
    def ndim(self) -> int:
        return self.v.ndim

    @property
    def shape(self) -> tuple[smt.ArithRef, ...]:
        return self.v.shape

    @property
    def dtype(self) -> smt.SortRef:
        return self.v.dtype

    def _new(self, v: Tensor) -> "ndarray":
        return ndarray(self.np, v)

    def _axis(self, axis: int) -> int:
        return axis % self.ndim

    # Elementwise, with broadcasting.

    def _zip(self, other, f, out=None, flip=False):
        other = self.np.asarray(other, self.dtype)
        a, b = (other, self) if flip else (self, other)
        a, b = a._promote(b), b._promote(a)
        out = a.dtype if out is None else out
        return self._new(tensor.pointwise(f, out, a.v, b.v))

    def _promote(self, other):
        """Bool arithmetic with an integer array happens in the integer sort."""
        if self.dtype == BoolSort and other.dtype != BoolSort:
            return self.astype(other.dtype)
        return self

    def map(self, f, out=None):
        out = self.dtype if out is None else out
        return self._new(tensor.pointwise(f, out, self.v))

    def astype(self, dtype):
        return self.map(lambda x: cast(x, _sort(dtype)), _sort(dtype))

    def __add__(self, o):
        return self._zip(o, lambda x, y: x + y)

    def __radd__(self, o):
        return self._zip(o, lambda x, y: x + y, flip=True)

    def __sub__(self, o):
        return self._zip(o, lambda x, y: x - y)

    def __rsub__(self, o):
        return self._zip(o, lambda x, y: x - y, flip=True)

    def __mul__(self, o):
        return self._zip(o, lambda x, y: x * y)

    def __rmul__(self, o):
        return self._zip(o, lambda x, y: x * y, flip=True)

    def __floordiv__(self, o):
        return self._zip(o, floordiv)

    def __mod__(self, o):
        return self._zip(o, mod)

    def __pow__(self, k: int):
        assert isinstance(k, int) and k >= 1
        return self.map(lambda x: math.prod([x] * k))

    def __neg__(self):
        return self.map(lambda x: -x)

    def __abs__(self):
        return self.map(lambda x: smt.If(x < 0, -x, x))

    def __lt__(self, o):
        return self._zip(o, lambda x, y: x < y, BoolSort)

    def __le__(self, o):
        return self._zip(o, lambda x, y: x <= y, BoolSort)

    def __gt__(self, o):
        return self._zip(o, lambda x, y: x > y, BoolSort)

    def __ge__(self, o):
        return self._zip(o, lambda x, y: x >= y, BoolSort)

    def __eq__(self, o):  # type: ignore[override]
        return self._zip(o, lambda x, y: x == y, BoolSort)

    def __ne__(self, o):  # type: ignore[override]
        return self._zip(o, lambda x, y: x != y, BoolSort)

    def __and__(self, o):
        return self._zip(o, lambda x, y: smt.And(x, y))

    def __or__(self, o):
        return self._zip(o, lambda x, y: smt.Or(x, y))

    def __invert__(self):
        return self.map(smt.Not)

    def __matmul__(self, o):
        return self.np.matmul(self, o)

    def dot(self, o):
        return self.np.matmul(self, o)

    # Reductions.

    def _reduce(self, kind, axis):
        a = self.ravel() if axis is None else self
        axis = 0 if axis is None else a._axis(axis)
        return self._new(tensor.reduce(kind, a.v, axis))

    def _accumulator(self):
        """NumPy sums integers narrower than the platform integer in ``int64``."""
        if isinstance(self.dtype, smt.BitVecSortRef) and self.dtype.size() < 64:
            return self.astype(smt.BitVecSort(64))
        return self

    def sum(self, axis=None):
        return self._accumulator()._reduce("sum", axis)

    def max(self, axis=None):
        return self._reduce("max", axis)

    def min(self, axis=None):
        return self._reduce("min", axis)

    def argmax(self, axis=None):
        return self._reduce("argmax", axis)

    def argmin(self, axis=None):
        return self._reduce("argmin", axis)

    def all(self, axis=None):
        return self._reduce("all", axis)

    def any(self, axis=None):
        return self._reduce("any", axis)

    def cumsum(self, axis=None):
        a = self._accumulator()
        a = a.ravel() if axis is None else a
        axis = 0 if axis is None else a._axis(axis)
        return self._new(tensor.cumsum(a.v, axis))

    # Shape.

    @property
    def T(self):
        return self.transpose()

    def transpose(self, *axes):
        perm = list(axes) if axes else list(reversed(range(self.ndim)))
        return self._new(tensor.transpose(self.v, perm))

    def reshape(self, *shape):
        if len(shape) == 1 and isinstance(shape[0], tuple):
            shape = shape[0]
        shape = [smt.IntVal(d) if isinstance(d, int) else d for d in shape]
        unknown = [
            k for k, d in enumerate(shape) if smt.is_int_value(d) and d.as_long() == -1
        ]
        if unknown:  # the size of the axis given as -1 follows from the others
            known = [d for k, d in enumerate(shape) if k != unknown[0]]
            shape[unknown[0]] = tensor.size(self.v) / math.prod(
                known, start=smt.IntVal(1)
            )
        return self._new(tensor.reshape(self.v, [simp(d) for d in shape]))

    def ravel(self):
        return self.reshape(-1)

    def _expand(self, axis):
        return self._new(tensor.expand_dims(self.v, axis))

    def _take(self, axis, i):
        i = normalize_index(self.shape[axis], i)
        return self._new(tensor.take(self.v, axis, i))

    def _slice(self, axis, s: slice):
        start, step, length = normalize_slice(self.shape[axis], s)
        return self._new(tensor.slice_axis(self.v, axis, start, step, length))

    def _item(self, item, pos, at_end):
        """Apply one index item at output position ``pos``; True if it keeps an axis."""
        if item is None:
            return self._expand(pos + 1 if at_end else pos), True
        if isinstance(item, int):
            return self._take(pos, item), False
        if isinstance(item, slice):
            return self._slice(pos, item), True
        raise NotImplementedError(f"index {item!r}")

    def __getitem__(self, key):
        if isinstance(key, (list, ndarray)):
            index = self.np.asarray(key, self.dtype)
            if index.dtype == BoolSort:  # boolean mask: a 1-D result
                return self._new(tensor.compress(self.ravel().v, index.ravel().v))
            return self._new(tensor.gather(self.v, index.v))
        key = key if isinstance(key, tuple) else (key,)
        if Ellipsis in key:
            cut = key.index(Ellipsis)
            prefix, suffix = key[:cut], key[cut + 1 :]
        else:
            prefix, suffix = key, ()
        a, pos = self, 0
        for item in prefix:  # left to right, counted from the first axis
            a, kept = a._item(item, pos, False)
            pos += kept
        kept_after = 0
        for item in reversed(suffix):  # right to left, counted from the last axis
            a, kept = a._item(item, a.ndim - kept_after - 1, True)
            kept_after += kept
        return a

    def __setitem__(self, key, value):
        """Functional update of this wrapper. Views of it are not updated (no aliasing)."""
        np = self.np
        if isinstance(key, ndarray) and key.dtype == BoolSort:
            self.v = np.where(key, value, self).v
            return
        if not isinstance(key, (int, slice)):
            raise NotImplementedError(f"assignment to {key!r}")
        # A mask along axis 0; on a.T it is the last axis, so it broadcasts.
        n = self.shape[0]
        i = ndarray(np, tensor.iota(n, IntSort))
        if isinstance(key, int):
            k = normalize_index(n, key)
            selected = i.map(lambda x: x == k, BoolSort)
        else:
            start, step, length = normalize_slice(n, key)

            def picked(x):
                d = x - start
                return smt.And(d % abs(step) == 0, 0 <= d / step, d / step < length)

            selected = i.map(picked, BoolSort)
        self.v = np.where(selected, value, self.T).T.v


class NumPy:
    """The ``numpy`` namespace over z3 terms."""

    newaxis = None
    int64, int32, bool_ = IntSort, smt.BitVecSort(32), BoolSort

    def __init__(self):
        self.inputs: list[tuple[smt.ExprRef, smt.ExprRef]] = []

    def array(self, obj, dtype=IntSort) -> ndarray:
        sort = _sort(dtype)
        shape, values = _flatten(obj)
        data = smt.Const(f"in{len(self.inputs)}", tensor.data_sort(len(shape), sort))
        elems = [cast(v, sort) for v in values]
        self.inputs.append((data, tensor.literal(shape, elems, sort)))
        return ndarray(self, Tensor(tuple(map(smt.IntVal, shape)), data, sort))

    def asarray(self, x, dtype) -> ndarray:
        if isinstance(x, ndarray):
            return x
        if isinstance(x, list):
            return self.array(x, dtype)
        return self.full((), x, dtype)

    def full(self, shape, v, dtype=IntSort) -> ndarray:
        shape = (shape,) if isinstance(shape, int) else shape
        sort = _sort(dtype)
        dims = [smt.IntVal(d) if isinstance(d, int) else d for d in shape]
        return ndarray(self, tensor.full(dims, cast(v, sort), sort))

    def zeros(self, shape, dtype=IntSort):
        return self.full(shape, 0, dtype)

    def ones(self, shape, dtype=IntSort):
        return self.full(shape, 1, dtype)

    def arange(self, start, stop=None, step=1, dtype=IntSort):
        start, stop = (0, start) if stop is None else (start, stop)
        n = len(range(start, stop, step))
        i = ndarray(self, tensor.iota(smt.IntVal(n), _sort(dtype)))
        return i * step + start if (start, step) != (0, 1) else i

    def eye(self, n, dtype=IntSort):
        return ndarray(self, tensor.eye(smt.IntVal(n), _sort(dtype)))

    def where(self, c, x, y):
        c = self.asarray(c, BoolSort)
        x = self.asarray(x, y.dtype if isinstance(y, ndarray) else IntSort)
        y = self.asarray(y, x.dtype)
        return ndarray(self, tensor.pointwise(smt.If, x.dtype, c.v, x.v, y.v))

    def maximum(self, a, b):
        return a._zip(b, maximum)

    def minimum(self, a, b):
        return a._zip(b, minimum)

    def clip(self, a, lo, hi):
        return self.minimum(self.maximum(a, lo), hi)

    def matmul(self, a, b):
        A = a._expand(0) if a.ndim == 1 else a
        B = b._expand(1) if b.ndim == 1 else b
        # (..., n, k, 1) * (..., 1, k, m) summed over k.
        out = (A._expand(A.ndim) * B._expand(B.ndim - 2)).sum(axis=-2)
        if a.ndim == 1:
            out = out._take(out.ndim - 2, 0)
        if b.ndim == 1:
            out = out._take(out.ndim - 1, 0)
        return out

    dot = matmul

    def concatenate(self, arrays, axis=0):
        out = arrays[0]
        for a in arrays[1:]:
            out = ndarray(self, tensor.concat(out.v, a.v, out._axis(axis)))
        return out

    def stack(self, arrays, axis=0):
        return self.concatenate([a._expand(axis % (a.ndim + 1)) for a in arrays], axis)

    def vstack(self, arrays):
        return self.concatenate([a._expand(0) if a.ndim == 1 else a for a in arrays])

    def hstack(self, arrays):
        return self.concatenate(arrays, 0 if arrays[0].ndim == 1 else 1)

    def column_stack(self, arrays):
        return self.concatenate([a._expand(1) if a.ndim == 1 else a for a in arrays], 1)

    def outer(self, a, b):
        return a.ravel()[:, None] * b.ravel()[None, :]

    def diag(self, a):
        return ndarray(self, tensor.diagonal(a.v))

    def trace(self, a):
        return self.diag(a).sum()

    def tile(self, a, reps):
        for k, r in enumerate(reps):
            a = self.concatenate([a] * r, axis=k - len(reps))
        return a

    def flip(self, a, axis):
        return a._slice(a._axis(axis), slice(None, None, -1))

    def transpose(self, a, axes=None):
        return a.transpose(*(axes or ()))

    def sum(self, a, axis=None):
        return a.sum(axis)

    def cumsum(self, a, axis=None):
        return a.cumsum(axis)
