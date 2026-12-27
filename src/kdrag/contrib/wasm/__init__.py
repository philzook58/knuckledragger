"""Compile Knuckledragger terms to WebAssembly and run them with wasmtime.

Terms over ``Bool``, ``BitVec(w <= 64)``, ``Int``, ``Char``, ``Float32`` and
``Float64`` compile, along with algebraic datatypes, sequences (including
``String``), function values (``Array``), and calls to functions introduced with
``kd.define``. Arguments and results are Python values, of the types that
``smt.sort_of`` knows, except functions.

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

Lists, strings, dicts, tuples, dataclasses and ``T | None`` can be passed and returned:

>>> xs = smt.Const("xs", list[int])
>>> WasmFunction([xs], xs + smt.Unit(smt.Length(xs)))([5, 6])
[5, 6, 2]
>>> d = smt.Const("d", dict[int, int])
>>> WasmFunction([d], smt.Store(d, 1, d[2]))({2: 7})
{2: 7, 1: 7}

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
from typing import Any

import wasmtime

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import _values
from kdrag.contrib.wasm._compile import compile_module
from kdrag.contrib.wasm._values import WasmTrap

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
_stores: weakref.WeakSet[wasmtime.Store] = weakref.WeakSet()


@atexit.register
def _close_all() -> None:
    """Close what is still open, like a function cached at module level.

    wasmtime-py frees in ``__del__``, which fails with "Exception ignored" once
    interpreter teardown has removed its ffi functions. Closing twice is harmless.
    """
    for store in list(_stores):
        store.close()
    for engine in list(_engines):
        engine.close()


class WasmFunction:
    """``params |-> body`` compiled to WebAssembly and callable from Python."""

    def __init__(
        self,
        params: list[smt.ExprRef],
        body: smt.ExprRef,
    ) -> None:
        self.params = list(params)
        self.body = body
        codecs: _values.Codecs = {}
        sorts = [param.sort() for param in self.params]
        self._dumps = [_values.codec(sort, codecs)[0] for sort in sorts]
        self._load = _values.codec(body.sort(), codecs)[1]
        self.wat, self.definitions = compile_module(
            {"main": (self.params, body)}, _values.wat(codecs, sorts, body.sort())
        )
        self._engine = new_engine()
        self._store = _new_store(self._engine)
        module = wasmtime.Module(self._engine, self.wat)
        exports = wasmtime.Instance(self._store, module, []).exports(self._store)
        call, memory = exports["call"], exports["memory"]
        assert isinstance(call, wasmtime.Func) and isinstance(memory, wasmtime.Memory)
        self._call, self._memory = call, memory

    def __call__(self, *args: Any, timeout: float = 60.0) -> Any:
        """Run on Python values. Bitvectors are signed ints, and `% 2**w` gives the unsigned value.

        A Char is a one-character ``str``.

        Float parameters require exactly representable inputs. Float results
        are returned as Python ``float``.
        """
        assert len(args) == len(self.params), "wrong number of arguments"
        words: list[int] = []
        for dump, arg in zip(self._dumps, args):
            dump(arg, words)
        data = struct.pack(f"{len(words)}q", *words)
        store, memory = self._store, self._memory
        if (missing := len(data) - memory.data_len(store)) > 0:
            memory.grow(store, (missing + 0xFFFF) >> 16)
        memory.write(store, data)
        store.set_epoch_deadline(1)
        timer = threading.Timer(timeout, self._engine.increment_epoch)
        timer.start()
        try:
            end = self._call(store)
        except (wasmtime.Trap, wasmtime.WasmtimeError) as error:
            raise WasmTrap(str(error).splitlines()[0]) from error
        finally:
            timer.cancel()
        words = memoryview(memory.read(store, 0, end)).cast("B").cast("q").tolist()
        return self._load(iter(words).__next__)


def _native_axiom(thm: smt.BoolRef, function: WasmFunction) -> kd.Proof:
    """``thm`` as an axiom, naming the wasmtime version, the module that ran and
    the definitions it compiled."""
    digest = hashlib.sha256(function.wat.encode()).hexdigest()
    version = importlib.metadata.version("wasmtime")
    defns = [definition.ax for definition in function.definitions]
    return kd.axiom(thm, by=["native_decide", f"wasmtime {version}", digest, *defns])


def native_decide(goal: smt.BoolRef, timeout: float = 60.0) -> kd.Proof:
    """Prove a closed goal by compiling it to WebAssembly and running it.

    Like Lean's ``native_decide``, this trusts the compiler in ``_compile`` and
    wasmtime, not just the kernel. The proof is an axiom whose reason names
    the wasmtime version, the hash of the module that ran, and the definitional
    axioms, or code definitions, of the functions it compiled.
    """
    if not isinstance(goal, smt.BoolRef):
        raise TypeError(f"native_decide: {goal} is not a Bool")
    function = WasmFunction([], goal)
    if not function(timeout=timeout):
        raise ValueError(f"native_decide: {goal} evaluates to False")
    return _native_axiom(goal, function)
