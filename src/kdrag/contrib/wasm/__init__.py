"""Compile Knuckledragger terms to WebAssembly and run them with wasmtime.

Terms over ``Bool``, ``BitVec(w <= 64)``, ``Int``, ``Char``, ``Float32`` and
``Float64`` compile, along with algebraic datatypes, sequences (including
``String``), function values (``Array``), and calls to functions introduced with
``kd.define``. Arguments and results must be scalars.

>>> import kdrag as kd
>>> from kdrag import smt
>>> from kdrag.contrib.wasm import WasmFunction, native_decide
>>> x, y = smt.BitVecs("x y", 32)
>>> mix = WasmFunction([x, y], smt.RotateLeft(x, 8) ^ smt.LShR(y, 3))
>>> hex(mix(0x12345678, 0xFF))
'0x3456780d'

A tail-recursive definition runs as a loop:

>>> n, acc = smt.Ints("n acc")
>>> sum_to = smt.Function("sum_to", smt.IntSort(), smt.IntSort(), smt.IntSort())
>>> sum_to = kd.define("sum_to", [n, acc], smt.If(n <= 0, acc, sum_to(n - 1, acc + n)))
>>> WasmFunction([n], sum_to(n, 0))(1_000_000)
500000500000

``Int`` arithmetic that overflows ``i64`` traps instead of wrapping:

>>> WasmFunction([n], n * n)(2**40)
Traceback (most recent call last):
...
kdrag.contrib.wasm.WasmTrap: ...

A ``Char`` is a one-character ``str`` in Python:

>>> c = smt.Const("c", smt.CharSort())
>>> WasmFunction([c], smt.Length(smt.StringVal("na\u00efve") + smt.Unit(c)))("!")
6

Floats are IEEE ``f32``/``f64``. Wasm rounds to nearest, ties to even (``RNE``),
which is also z3py's default rounding mode:

>>> a, b = smt.FPs("a b", smt.Float32())
>>> WasmFunction([a, b], a + b)(1.0, 2.0**-24)  # halfway to the next f32
1.0
>>> WasmFunction([a, b], smt.fpAdd(smt.RTP(), a, b))
Traceback (most recent call last):
...
NotImplementedError: cannot compile fpAdd(RTP(), a, b): wasm float arithmetic rounds to nearest, ties to even (RNE), never RTP

``native_decide`` proves a closed goal by running it:

>>> native_decide(sum_to(100_000, 0) == 5000050000).reason[0]
'native_decide'

Function equality in Wasm returns true for the same closure reference and
traps for distinct references. This also applies when a lookup compares its
key against a stored function key. Here Z3 can determine that the keys differ
and returns the default value, while Wasm traps during the comparison.

>>> x = smt.Int("x")
>>> f = smt.Lambda(x, x + 1)
>>> g = smt.Lambda(x, x + 2)
>>> table = smt.Store(smt.K(f.sort(), smt.IntVal(0)), f, 42)
>>> WasmFunction([], table[f])()
42
>>> smt.simplify(table[g])
0
>>> WasmFunction([], table[g])()
Traceback (most recent call last):
...
kdrag.contrib.wasm.WasmTrap: ...

``Contains`` compares elements in the same way. If they are functions, or
contain functions, it traps when it compares two distinct references, even if a
later element would match.

>>> zero, one = smt.K(x.sort(), smt.IntVal(0)), smt.K(x.sort(), smt.IntVal(1))
>>> found = smt.Contains(smt.Unit(zero) + smt.Unit(one), smt.Unit(one))
>>> smt.simplify(found)
True
>>> WasmFunction([], found)()
Traceback (most recent call last):
...
kdrag.contrib.wasm.WasmTrap: ...
"""

import atexit
import hashlib
import importlib.metadata
import struct
import threading
import weakref
from collections.abc import Iterable, Mapping

import wasmtime

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm._compile import (
    MAX_CHAR,
    _is_heap,
    bit_width,
    compile_module,
    wasm_type,
)

__all__ = ["WasmFunction", "WasmTrap", "native_decide"]


def new_engine() -> wasmtime.Engine:
    """A wasmtime engine with tail calls and GC on, interruptible by epoch.

    Each function gets its own (a few microseconds), because the epoch that
    times out a call belongs to the engine.
    """
    config = wasmtime.Config()
    config.wasm_tail_call = True
    config.wasm_function_references = True
    config.wasm_gc = True
    config.epoch_interruption = True
    engine = wasmtime.Engine(config)
    _engines.add(engine)
    return engine


def _new_store(engine: wasmtime.Engine) -> wasmtime.Store:
    store = wasmtime.Store(engine)
    _stores.add(store)
    return store


_engines: weakref.WeakSet[wasmtime.Engine] = weakref.WeakSet()
_modules: weakref.WeakSet[wasmtime.Module] = weakref.WeakSet()
_stores: weakref.WeakSet[wasmtime.Store] = weakref.WeakSet()


@atexit.register
def _close_all() -> None:
    """Close what is still open, like a function cached at module level.

    wasmtime-py frees in ``__del__``, which fails with "Exception ignored" once
    interpreter teardown has removed its ffi functions. Closing twice is harmless.
    """
    for store in list(_stores):
        store.close()
    for module in list(_modules):
        module.close()
    for engine in list(_engines):
        engine.close()


class WasmTrap(Exception):
    """Compiled code trapped: a case z3 leaves unspecified (``Int`` division by
    zero, extracting the bits of NaN), ``Int`` overflow, stack exhaustion,
    or timeout."""


class WasmFunction:
    """``params |-> body`` compiled to WebAssembly and callable from Python.

    Arrays of the sorts in ``mutable`` are written in place. The answers are the
    same, but reading or writing a version more than 256 writes old traps. Keys and
    elements have a fixed size: scalars, or datatypes of them that are not recursive.
    Keys can't have floats in them. A key that is not a scalar of up to 24 bits needs a
    hash table. It has ``2**16`` slots, or ``2**20`` with ``mutable={sort: 20}``, and
    traps when it is full.

    Writing to an old version is slow, since it copies the whole array. This can happen
    without two writes in the source: an ``if`` that sets two variables is two terms, so
    in reflect2 ``if b: d, n = push(d, 3)`` runs ``push`` twice. Unpack after it instead,
    as in ``t = (d, 0)``, ``if b: t = push(d, 3)`` and then ``d, n = t``.

    >>> BV16 = smt.BitVecSort(16)
    >>> i, n = smt.BitVecs("i n", 16)
    >>> a = smt.K(BV16, smt.BitVecVal(7, 16))
    >>> f = WasmFunction([i, n], smt.Store(a, i, n)[i] + a[i], mutable=[a.sort()])
    >>> f(3, 10)
    17
    """

    def __init__(
        self,
        params: list[smt.ExprRef],
        body: smt.ExprRef,
        mutable: Iterable[smt.SortRef] | Mapping[smt.SortRef, int] = (),
    ) -> None:
        self.params = list(params)
        self.body = body
        for sort in [param.sort() for param in self.params] + [body.sort()]:
            if _is_heap(sort):
                # wasmtime-py 47 cannot pass a GC reference: anyref fails, externref arrives as None.
                raise NotImplementedError(
                    f"{sort} values cannot cross the wasm boundary, only Bool, BitVec, Int, Char and floats"
                )
        self.wat, self.definitions = compile_module(
            {"main": (self.params, body)}, mutable
        )
        self._engine = new_engine()
        self._module = wasmtime.Module(self._engine, self.wat)
        _modules.add(self._module)
        self._uses_memory = "(memory " in self.wat
        self._instantiate()

    def _instantiate(self) -> None:
        """Make the instance to run. Mutable arrays need zeroed memory, so a new one for each call."""
        self._store = _new_store(self._engine)
        instance = wasmtime.Instance(self._store, self._module, [])
        main = instance.exports(self._store)["main"]
        assert isinstance(main, wasmtime.Func)
        self._main = main

    def __call__(
        self, *args: int | bool | float | str, timeout: float = 60.0
    ) -> int | bool | float | str:
        """Run on Python values. Bitvectors are signed ints, and `% 2**w` gives the unsigned value.

        A Char is a one-character ``str``.

        Float parameters require exactly representable inputs. Float results
        are returned as Python ``float``.
        """
        assert len(args) == len(self.params), "wrong number of arguments"
        wasm_args = [
            _to_wasm(arg, param.sort()) for arg, param in zip(args, self.params)
        ]
        self._store.set_epoch_deadline(1)
        timer = threading.Timer(timeout, self._engine.increment_epoch)
        timer.start()
        try:
            result = self._main(self._store, *wasm_args)
        except (wasmtime.Trap, wasmtime.WasmtimeError) as error:
            raise WasmTrap(str(error).splitlines()[0]) from error
        finally:
            timer.cancel()
            if self._uses_memory:
                self._store.close()
                self._instantiate()
        assert isinstance(result, (int, float))
        return _of_wasm(result, self.body.sort())


def _to_wasm(value: int | bool | float | str, sort: smt.SortRef) -> int | float:
    """The wasm argument for a Python value of ``sort``."""
    typ = wasm_type(sort)
    if isinstance(sort, smt.CharSortRef):
        assert isinstance(value, str)
        if ord(value) > MAX_CHAR:
            raise ValueError(f"{value!r} is above z3's largest Char, {MAX_CHAR:#x}")
        return ord(value)
    if isinstance(sort, smt.BitVecSortRef) and not isinstance(value, int):
        raise TypeError(f"{sort} requires an int, got {type(value).__name__}")
    assert not isinstance(value, str)
    if isinstance(sort, smt.FPSortRef):
        format_name = "Float32" if typ == "f32" else "Float64"
        try:
            converted = float(value)
        except OverflowError as error:
            raise ValueError(f"integer is out of range for {format_name}") from error
        if isinstance(value, int) and converted != value:
            raise ValueError(f"{value} is not a {format_name}")
        if typ == "f32" and not _is_f32(converted):
            raise ValueError(f"{value} is not a Float32")
        return converted
    if sort == smt.BoolSort(sort.ctx):
        return int(bool(value))
    if sort == smt.IntSort(sort.ctx):
        if not -(1 << 63) <= value < (1 << 63):
            raise WasmTrap(f"{value} does not fit in i64")
        return int(value)
    size = bit_width(sort)
    top = 1 << (size - 1)
    if not -top <= value < top:
        raise OverflowError(f"{value} does not fit in {sort}, from {-top} to {top - 1}")
    # A narrower one is kept in the low bits, with zeros above
    return int(value) if size in (32, 64) else int(value) % (2 * top)


def _is_f32(value: float) -> bool:
    """Is ``value`` exactly an ``f32`` (or NaN)?"""
    try:
        return value != value or struct.unpack("f", struct.pack("f", value))[0] == value
    except OverflowError:
        return False


def _of_wasm(result: int | float, sort: smt.SortRef) -> int | bool | float | str:
    """The Python value of a wasm result of ``sort``."""
    if isinstance(result, float):
        return result
    if sort == smt.BoolSort(sort.ctx):
        return result != 0
    if sort == smt.IntSort(sort.ctx):
        return result
    if isinstance(sort, smt.CharSortRef):
        return chr(result)
    top = 1 << (bit_width(sort) - 1)
    return (result + top) % (2 * top) - top


def _native_axiom(thm: smt.BoolRef, function: WasmFunction) -> kd.Proof:
    """``thm`` as an axiom, naming the wasmtime version, the module that ran and
    the definitions it compiled."""
    digest = hashlib.sha256(function.wat.encode()).hexdigest()
    version = importlib.metadata.version("wasmtime")
    defns = [definition.ax for definition in function.definitions]
    return kd.axiom(thm, by=["native_decide", f"wasmtime {version}", digest, *defns])


def native_decide(
    goal: smt.BoolRef,
    timeout: float = 60.0,
    mutable: Iterable[smt.SortRef] | Mapping[smt.SortRef, int] = (),
) -> kd.Proof:
    """Prove a closed goal by compiling it to WebAssembly and running it.

    Like Lean's ``native_decide``, this trusts the compiler in ``_compile`` and
    wasmtime, not just the kernel. The proof is an axiom whose reason names
    the wasmtime version, the hash of the module that ran, and the definitional
    axioms, or code definitions, of the functions it compiled. ``mutable`` is as
    in ``WasmFunction``.
    """
    if not isinstance(goal, smt.BoolRef):
        raise TypeError(f"native_decide: {goal} is not a Bool")
    function = WasmFunction([], goal, mutable)
    if not function(timeout=timeout):
        raise ValueError(f"native_decide: {goal} evaluates to False")
    return _native_axiom(goal, function)
