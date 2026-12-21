"""
Run NumPy code on symbolic arrays to get its meaning as a z3 term.

`Sym` implements NumPy's override protocols (`__array_ufunc__` and
`__array_function__`), so an unmodified NumPy function runs on it. Sizes may be z3
`Int`s. Arrays follow `atl`'s convention: curried `Int -> ... -> Real`, zero outside
the shape.

>>> n = smt.Int("n")
>>> s, v = smt.Consts("s v", smt.ArraySort(smt.IntSort(), smt.RealSort()))
>>> def softmax_dot(s, v):
...     p = np.exp(s - s.max())
...     return (p @ v) / p.sum()
>>> softmax_dot(Sym.array(s, n), Sym.array(v, n)).item()
finsum(lam_...(s, max(lam_...(s))[n - 1], v), n)/
finsum(lam_...(s, max(lam_...(s))[n - 1]), n)

A `Sym` is a shape and an index function. Elementwise operations, broadcasting and
slicing compose index functions, so a traced program comes out fused. Reductions
build `finsum`, or `rseq.max` for a maximum, over a lambda. A slice `v[k:]` stays a
folded `atl.truncl`, so it is a view of `v` rather than a new index function.

Every lambda is lifted as it is built (`lam`): the subterms of its body that don't
mention the bound variable become parameters, and the rest becomes a `define`d
function, one per body up to binder names. So an expression built twice, or a lemma
instantiated at the subterms a program uses, gives the same first-order term. z3
can't identify lambdas that differ only in binder names, nor use an equality of
lambdas for congruence.
"""

import hashlib
from typing import Any

import numpy as np

import kdrag as kd
import kdrag.real as real
import kdrag.smt as smt
from kdrag.contrib.tensor import atl
import kdrag.real.rseq as rseq

Z, R = smt.IntSort(), smt.RealSort()


def _consts(t: smt.ExprRef) -> list[smt.ExprRef]:
    """The uninterpreted constants in `t`."""
    out, todo, seen = [], [t], set()
    while todo:
        e = todo.pop()
        if e.get_id() not in seen:
            seen.add(e.get_id())
            if smt.is_const(e) and smt.is_uninterp(e):
                out.append(e)
            elif smt.is_app(e):
                todo.extend(e.children())
    return out


def _free_subterms(body: smt.ExprRef, x: smt.ExprRef) -> list[smt.ExprRef]:
    """The maximal subterms of `body` without `x`, other than numerals, in order."""
    out, seen = [], set()

    def worker(e):
        if e.eq(x) or smt.is_int_value(e) or smt.is_rational_value(e):
            return
        if not any(c.eq(x) for c in _consts(e)):
            if e.get_id() not in seen:
                seen.add(e.get_id())
                out.append(e)
        else:
            for c in e.children():
                worker(c)

    worker(body)
    return out


_lifted: dict[str, smt.FuncDeclRef] = {}


def lam(f) -> smt.ExprRef:
    """
    `Lambda(x, f(x))`, lambda-lifted: `lam_h(t1, ..., tk)` where `t1 ... tk` are the
    maximal subterms of the body without `x`, and `lam_h` is defined once per body.

    >>> s = smt.Array("s", smt.IntSort(), smt.RealSort())
    >>> c, d = smt.Reals("c d")
    >>> lam(lambda i: s[i] - c).decl() == lam(lambda j: s[j] - d).decl()
    True
    """
    x = smt.FreshInt("x")
    body = f(x)
    ts = _free_subterms(body, x)
    ps = [smt.Const(f"p{j}", t.sort()) for j, t in enumerate(ts)]
    xc = smt.Int("x")
    canon = smt.substitute(body, *zip(ts + [x], ps + [xc]))
    key = canon.sexpr() + str([p.sort() for p in ps])
    if key not in _lifted:
        name = "lam_" + hashlib.sha256(key.encode()).hexdigest()[:8]
        _lifted[key] = kd.define(name, ps, smt.Lambda([xc], canon))
    return _lifted[key](*ts)


def _dim(d) -> smt.ArithRef:
    return smt.IntVal(d) if isinstance(d, int) else d


def _is_one(d) -> bool:
    return isinstance(d, int) and d == 1


class Sym:
    """A symbolic NumPy array: a shape and a function from index tuples to scalars."""

    __array_priority__ = 1000

    def __init__(self, shape, fn, base=None):
        self.shape = tuple(shape)
        self.fn = fn
        self.base = base  # the z3 array this is a view of, if any

    @staticmethod
    def array(a: smt.ExprRef, *shape) -> "Sym":
        """View the curried z3 array `a` as an array of the given shape."""

        def fn(idx):
            t: Any = a
            for i in idx:
                t = t[i]
            return t

        return Sym(shape, fn, base=a)

    @property
    def ndim(self) -> int:
        return len(self.shape)

    def item(self) -> smt.ExprRef:
        """The scalar term of a 0-dimensional array."""
        assert self.ndim == 0
        return self.fn(())

    def lam(self) -> smt.ExprRef:
        """The lifted `i ↦ self[i]` of a 1-dimensional array, without the shape guard."""
        assert self.ndim == 1
        return lam(lambda i: self.fn((i,)))

    def term(self) -> smt.ExprRef:
        """The curried z3 array, zero outside the shape."""

        def worker(idx):
            k = len(idx)
            if k == self.ndim:
                return self.fn(tuple(idx))
            n = _dim(self.shape[k])
            zero = atl.zero(atl.Ten(self.ndim - k - 1))
            return lam(
                lambda i: smt.If(smt.And(0 <= i, i < n), worker(idx + [i]), zero)
            )

        return worker([])

    def __getitem__(self, key) -> "Sym":
        """Integer indices and step-1 slices. `v[k:]` is `atl.truncl` along axis 0."""
        if not isinstance(key, tuple):
            key = (key,)
        key = key + (slice(None),) * (self.ndim - len(key))
        if (
            isinstance(key[0], slice)
            and key[0].start is not None
            and not (isinstance(key[0].start, int) and key[0].start == 0)
        ):
            assert key[0].step is None
            k, n = key[0].start, self.shape[0]
            a = self.term() if self.base is None else self.base
            dropped = Sym.array(atl.truncl(_dim(k), a, _dim(n)), n - k)
            rest = slice(None, None if key[0].stop is None else key[0].stop - k)
            return dropped[(rest,) + key[1:]]
        shape, plan = [], []
        for d, k in zip(self.shape, key):
            if isinstance(k, slice):
                assert k.step is None and k.start in (None, 0)
                shape.append(d if k.stop is None else k.stop)
                plan.append(None)
            else:
                plan.append(_dim(k))

        def fn(idx):
            it = iter(idx)
            return self.fn(tuple(next(it) if k is None else k for k in plan))

        # Prefixes `v[:k]` read the same array, so they are still views of it.
        base = self.base if all(k is None for k in plan) else None
        return Sym(shape, fn, base=base)

    def __array_ufunc__(self, ufunc, method, *inputs, **kwargs):
        if method == "__call__" and ufunc.__name__ == "matmul":
            return _matmul(*map(_lift, inputs))
        if method == "__call__" and ufunc.__name__ in _UFUNCS:
            return _elementwise(_UFUNCS[ufunc.__name__], *inputs)
        if method == "reduce" and ufunc.__name__ in ("add", "maximum"):
            return _reduce(ufunc.__name__, inputs[0], **kwargs)
        return NotImplemented

    def __array_function__(self, func, types, args, kwargs):
        if func in _FUNCS:
            return _FUNCS[func](*args, **kwargs)
        return NotImplemented

    # Operators and methods go through the ufuncs above.
    def __add__(self, other):
        return np.add(self, other)

    def __radd__(self, other):
        return np.add(other, self)

    def __sub__(self, other):
        return np.subtract(self, other)

    def __rsub__(self, other):
        return np.subtract(other, self)

    def __mul__(self, other):
        return np.multiply(self, other)

    def __rmul__(self, other):
        return np.multiply(other, self)

    def __truediv__(self, other):
        return np.true_divide(self, other)

    def __rtruediv__(self, other):
        return np.true_divide(other, self)

    def __neg__(self):
        return np.negative(self)

    def __matmul__(self, other):
        return np.matmul(self, other)

    def __rmatmul__(self, other):
        return np.matmul(other, self)

    def sum(self, axis=None, keepdims=False):
        return np.add.reduce(self, axis=axis, keepdims=keepdims)

    def max(self, axis=None, keepdims=False):
        return np.maximum.reduce(self, axis=axis, keepdims=keepdims)

    @property
    def T(self):
        return np.transpose(self)


def _lift(x) -> Sym:
    """Python numbers and z3 terms are 0-dimensional arrays."""
    if isinstance(x, Sym):
        return x
    t = x if isinstance(x, smt.ExprRef) else smt.RealVal(x)
    return Sym((), lambda idx: t)


_UFUNCS = {
    "add": lambda a, b: a + b,
    "subtract": lambda a, b: a - b,
    "multiply": lambda a, b: a * b,
    "divide": lambda a, b: a / b,
    "negative": lambda a: -a,
    "exp": real.exp,
    "maximum": lambda a, b: smt.If(a >= b, a, b),
}


def _elementwise(op, *xs) -> Sym:
    """NumPy broadcasting: align shapes on the right; only a literal 1 stretches."""
    xs = [_lift(x) for x in xs]
    nd = max(x.ndim for x in xs)
    shape = []
    for k in range(nd):
        ds = [x.shape[k - nd + x.ndim] for x in xs if k - nd + x.ndim >= 0]
        shape.append(next((d for d in ds if not _is_one(d)), 1))

    def fn(idx):
        args = []
        for x in xs:
            sub = idx[nd - x.ndim :]
            args.append(
                x.fn(
                    tuple(
                        smt.IntVal(0) if _is_one(d) else i for d, i in zip(x.shape, sub)
                    )
                )
            )
        return op(*args)

    return Sym(shape, fn)


def _reduce(name, x, axis=None, keepdims=False, **kwargs) -> Sym:
    assert not kwargs, f"unsupported reduce arguments {kwargs}"
    if axis is None:
        assert x.ndim == 1, "reduce all axes: only for 1-dimensional arrays"
        axis = 0
    axis %= x.ndim
    n = _dim(x.shape[axis])
    shape = x.shape[:axis] + ((1,) if keepdims else ()) + x.shape[axis + 1 :]

    def fn(idx):
        idx = list(idx)
        if keepdims:
            idx.pop(axis)
        f = lam(lambda k: x.fn(tuple(idx[:axis] + [k] + idx[axis:])))
        return rseq.finsum(f, n) if name == "add" else rseq.max(f)[n - 1]

    return Sym(shape, fn)


def _matmul(a: Sym, b: Sym) -> Sym:
    """`a @ b` for 1- and 2-dimensional arrays."""
    assert a.ndim in (1, 2) and b.ndim in (1, 2)
    n = _dim(a.shape[-1])
    rows = a.shape[:-1]
    cols = b.shape[1:]

    def fn(idx):
        i, j = idx[: len(rows)], idx[len(rows) :]
        return rseq.finsum(lam(lambda k: a.fn(i + (k,)) * b.fn((k,) + j)), n)

    return Sym(rows + cols, fn)


def _transpose(a: Sym, axes=None) -> Sym:
    assert axes is None
    return Sym(a.shape[::-1], lambda idx: a.fn(tuple(idx[::-1])))


_FUNCS = {
    np.dot: _matmul,
    np.transpose: _transpose,
    np.sum: lambda a, axis=None, keepdims=False: _reduce("add", a, axis, keepdims),
    np.max: lambda a, axis=None, keepdims=False: _reduce("maximum", a, axis, keepdims),
}
