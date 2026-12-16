"""Compile Knuckledragger terms to WebAssembly and run them with wasmtime.

Terms over ``Bool``, ``BitVec(w <= 64)``, ``Int``, algebraic datatypes and
sequences compile, as do calls to functions introduced with ``kd.define``
(recursive ones included; see ``_compile`` for the representation). Datatype and
sequence results are read back into z3 terms; arguments must be scalars.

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

``native_decide`` proves a closed goal by running it:

>>> native_decide(sum_to(100_000, 0) == 5000050000).reason[0]
'native_decide'
"""

import hashlib
import importlib.metadata
import threading

import wasmtime

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm._compile import _is_heap, bit_width, compile_module, wasm_type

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
    return wasmtime.Engine(config)


class WasmTrap(Exception):
    """Compiled code trapped: Int overflow or division by zero, stack exhaustion, or timeout."""


class WasmFunction:
    """``params |-> body`` compiled to WebAssembly and callable from Python."""

    def __init__(
        self,
        params: list[smt.ExprRef],
        body: smt.ExprRef,
    ) -> None:
        self.params = list(params)
        self.body = body
        for param in self.params:
            if _is_heap(param.sort()):
                # wasmtime-py 47 cannot pass a GC reference: anyref fails, externref arrives as None.
                raise NotImplementedError(
                    f"{param} : {param.sort()} cannot be passed into wasm, only Bool, BitVec and Int"
                )
        self.wat, self.definitions = compile_module({"main": (self.params, body)})
        self._engine = new_engine()
        self._store = wasmtime.Store(self._engine)
        module = wasmtime.Module(self._engine, self.wat)
        instance = wasmtime.Instance(self._store, module, [])
        self._exports = instance.exports(self._store)
        main = self._exports["main"]
        assert isinstance(main, wasmtime.Func)
        self._main = main

    def __call__(
        self, *args: int | bool, timeout: float = 60.0
    ) -> int | bool | smt.ExprRef:
        """Run on Python values; bitvectors are unsigned ints, datatypes and sequences z3 terms."""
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
        assert isinstance(result, int)
        if _is_heap(self.body.sort()):
            return self._read(result, self.body.sort())
        return _of_wasm(result, self.body.sort())

    def _call(self, name: str, *args: int) -> int:
        """Call a readback export."""
        export = self._exports[name]
        assert isinstance(export, wasmtime.Func)
        result = export(self._store, *args)
        assert isinstance(result, int)
        return result

    def _read(self, handle: int, sort: smt.SortRef) -> smt.ExprRef:
        """Rebuild the value behind ``handle`` with the readback exports.

        First walk down, reading each node's constructor (or length) and parts,
        then build terms children first: no Python recursion on long lists.
        """
        nodes = []
        todo = [(handle, sort)]
        while todo:
            h, s = todo.pop()
            if isinstance(s, smt.SeqSortRef):
                constructor = None
                n = self._call(f"len {s}", h)
                parts = [(self._call(f"get {s}", h, i), s.basis()) for i in range(n)]
            else:
                assert isinstance(s, smt.DatatypeSortRef)
                i = self._call(f"tag {s}", h)
                constructor = s.constructor(i)
                parts = [
                    (self._call(f"field {s} {i} {j}", h), constructor.domain(j))
                    for j in range(constructor.arity())
                ]
            todo.extend(part for part in parts if _is_heap(part[1]))
            nodes.append((h, s, constructor, parts))
        terms: dict[int, smt.ExprRef] = {}
        for h, s, constructor, parts in reversed(nodes):
            args = [
                terms[v] if _is_heap(part) else _literal(_of_wasm(v, part), part)
                for v, part in parts
            ]
            if constructor is not None:
                terms[h] = constructor(*args)
            elif len(args) == 0:
                terms[h] = smt.Empty(s)
            elif len(args) == 1:
                terms[h] = smt.Unit(args[0])
            else:
                terms[h] = smt.Concat(*(smt.Unit(arg) for arg in args))
        return terms[handle]


def _to_wasm(value: int | bool, sort: smt.SortRef) -> int:
    """The wasm argument for a Python value of ``sort``."""
    typ = wasm_type(sort)
    if sort == smt.BoolSort():
        return int(bool(value))
    if sort == smt.IntSort():
        if not -(1 << 63) <= value < (1 << 63):
            raise WasmTrap(f"{value} does not fit in i64")
        return int(value)
    bits = 32 if typ == "i32" else 64
    value = int(value) % (1 << bit_width(sort))
    return value - (1 << bits) if value >> (bits - 1) else value


def _of_wasm(result: int, sort: smt.SortRef) -> int | bool:
    """The Python value of a wasm result of ``sort``."""
    if sort == smt.BoolSort():
        return result != 0
    if sort == smt.IntSort():
        return result
    return result % (1 << bit_width(sort))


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
    axioms of the functions it compiled.
    """
    if not isinstance(goal, smt.BoolRef):
        raise TypeError(f"native_decide: {goal} is not a Bool")
    function = WasmFunction([], goal)
    if not function(timeout=timeout):
        raise ValueError(f"native_decide: {goal} evaluates to False")
    return _native_axiom(goal, function)


def _literal(value: int | bool, sort: smt.SortRef) -> smt.ExprRef:
    """The z3 literal of sort ``sort`` for a Python result."""
    if sort == smt.BoolSort():
        return smt.BoolVal(bool(value))
    if sort == smt.IntSort():
        return smt.IntVal(value)
    return smt.BitVecVal(value, bit_width(sort))
