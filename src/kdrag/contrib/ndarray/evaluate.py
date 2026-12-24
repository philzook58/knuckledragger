"""Evaluate arrays by compiling their terms to wasm (``kdrag.contrib.wasm``).

>>> from kdrag.contrib.ndarray.frontend import NumPy
>>> np = NumPy()
>>> a = np.array([[1, 2], [3, 4]])
>>> evaluate((a @ a.T).sum(axis=0))
((2,), [16, 36])
"""

import itertools
import threading

import wasmtime

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.ndarray.frontend import NumPy, ndarray
from kdrag.contrib.wasm import new_engine
from kdrag.contrib.wasm._compile import compile_module

_count = itertools.count()


class Module:
    """Several entries compiled into one wasm module. Bitvectors read back signed."""

    def __init__(self, entries, timeout=30.0):
        self.sorts = {name: body.sort() for name, (_, body) in entries.items()}
        self.wat, _ = compile_module(entries)
        self.engine = new_engine()
        self.store = wasmtime.Store(self.engine)
        self.store.set_epoch_deadline(1)
        module = wasmtime.Module(self.engine, self.wat)
        self.exports = wasmtime.Instance(self.store, module, []).exports(self.store)
        self.timer = threading.Timer(timeout, self.engine.increment_epoch)
        self.timer.start()

    def __call__(self, name, *args):
        f = self.exports[name]
        assert isinstance(f, wasmtime.Func)
        result = f(self.store, *args)
        sort = self.sorts[name]
        if sort == smt.BoolSort():
            return bool(result)
        if isinstance(sort, smt.BitVecSortRef):
            w = sort.size()
            result %= 1 << w
            return result - (1 << w) if result >> (w - 1) else result
        return result

    def close(self):
        self.timer.cancel()


def closed(np: NumPy, params, term) -> tuple[list[smt.ExprRef], smt.ExprRef]:
    """An entry computing ``term`` with the program's inputs bound to their data."""
    if not np.inputs:
        return (params, term)
    consts, literals = zip(*np.inputs)
    f = kd.define(f"prog{next(_count)}", list(consts) + params, term)
    return (params, f(*literals, *params))


def evaluate(a: ndarray) -> tuple[tuple[int, ...], list]:
    """The shape and row-major entries of ``a``, computed in wasm."""
    entries = {
        f"dim{k}": closed(a.np, [], d)
        for k, d in enumerate(a.shape)
        if not smt.is_int_value(d)
    }
    ix = [smt.Int(f"ix{k}") for k in range(a.ndim)]
    entries["elem"] = closed(a.np, ix, a.v.get(tuple(ix)))
    m = Module(entries)
    try:
        dims = tuple(
            d.as_long() if isinstance(d, smt.IntNumRef) else m(f"dim{k}")
            for k, d in enumerate(a.shape)
        )
        return dims, [m("elem", *idx) for idx in itertools.product(*map(range, dims))]
    finally:
        m.close()
