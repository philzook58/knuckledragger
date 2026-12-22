"""Compile Knuckledragger terms to WebAssembly and run them with wasmtime.

Terms over ``Bool``, ``BitVec(w <= 64)``, ``Int``, algebraic datatypes,
sequences and function values (``Array``) compile, as do calls to functions
introduced with ``kd.define`` (recursive ones included; see ``_compile`` for
the representation). Arguments and results must be scalars.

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
"""

import atexit
import hashlib
import importlib.metadata
import threading
import weakref

import wasmtime

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm._compile import (
    _is_heap,
    _Module,
    bit_width,
    compile_module,
    wasm_type,
)

__all__ = ["WasmFunction", "WasmMachine", "WasmTrap", "native_decide"]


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
        _check_scalars(self.params + [body])
        self.wat, self.definitions = compile_module({"main": (self.params, body)})
        self._engine = new_engine()
        self._store = _new_store(self._engine)
        module = wasmtime.Module(self._engine, self.wat)
        instance = wasmtime.Instance(self._store, module, [])
        main = instance.exports(self._store)["main"]
        assert isinstance(main, wasmtime.Func)
        self._main = main

    def __call__(self, *args: int | bool, timeout: float = 60.0) -> int | bool:
        """Run on Python values; bitvectors are unsigned ints."""
        assert len(args) == len(self.params), "wrong number of arguments"
        wasm_args = [
            _to_wasm(arg, param.sort()) for arg, param in zip(args, self.params)
        ]
        result = _call(self._engine, self._store, self._main, wasm_args, timeout)
        assert isinstance(result, int)
        return _of_wasm(result, self.body.sort())


class WasmMachine:
    """A wasm module holding one value of the sort of ``state``, which may be a datatype.

    ``init`` sets it from arguments, each of ``updates`` replaces it by a term in
    ``state`` and the update's arguments, and each of ``reads`` gives a term in
    ``state``. So a value that cannot cross the wasm boundary can stay inside,
    while Python drives it with scalars.

    >>> n = smt.Int("n")
    >>> s = smt.Const("s", smt.SeqSort(smt.IntSort()))
    >>> push = ([n], smt.Concat(s, smt.Unit(n)))
    >>> m = WasmMachine(s, ([], smt.Empty(s.sort())), {"push": push}, {"len": smt.Length(s)})
    >>> m.init()
    >>> m.update("push", 3); m.update("push", 4)
    >>> m.read("len")
    2
    """

    def __init__(
        self,
        state: smt.ExprRef,
        init: tuple[list[smt.ExprRef], smt.ExprRef],
        updates: dict[str, tuple[list[smt.ExprRef], smt.ExprRef]],
        reads: dict[str, smt.ExprRef],
    ) -> None:
        sort = state.sort()
        entries = {"init": init} | {f"update.{k}": v for k, v in updates.items()}
        for name, (params, body) in entries.items():
            _check_scalars(params)
            if not body.sort().eq(sort):
                raise TypeError(f"{name}: {body} is not of sort {sort}")
        _check_scalars(list(reads.values()))
        self.params = {name: params for name, (params, _) in entries.items()}
        self.reads = reads
        module = _Module()
        typ = wasm_type(sort)
        if _is_heap(sort):
            # Null until `init`, and reading it before then traps
            null = typ.replace("(ref ", "(ref null ", 1)
            module.functions.append(
                f"  (global $state (mut {null}) (ref.null {typ[5:-1]}))"
            )
            get = "(ref.as_non_null (global.get $state))"
        else:
            module.functions.append(f"  (global $state (mut {typ}) ({typ}.const 0))")
            get = "(global.get $state)"

        def export(name: str, params: list[smt.ExprRef], body: smt.ExprRef) -> None:
            # The inner function takes the state first, unless it is `init`
            inner = module.fresh_name(name)
            given = [] if name == "init" else [state]
            module.add_function(inner, given + params, body)
            args = " ".join(
                [get] * len(given) + [f"(local.get {i})" for i in range(len(params))]
            )
            if name.startswith("read."):
                head = f"(result {wasm_type(body.sort())})"
                code = f"(call {inner} {args})"
            else:
                head = " ".join(f"(param {wasm_type(p.sort())})" for p in params)
                code = f"(global.set $state (call {inner} {args}))"
            module.functions.append(f'  (func (export "{name}") {head}\n    {code})')

        for name, (params, body) in entries.items():
            export(name, params, body)
        for name, body in reads.items():
            export(f"read.{name}", [], body)
        self.wat = module.finish()
        self.definitions = module.definitions
        self._engine = new_engine()
        self._store = _new_store(self._engine)
        # Initializing the global already checks the epoch deadline
        self._store.set_epoch_deadline(1)
        instance = wasmtime.Instance(
            self._store, wasmtime.Module(self._engine, self.wat), []
        )
        self._exports = instance.exports(self._store)

    def _run(self, name: str, args, timeout: float):
        func = self._exports[name]
        assert isinstance(func, wasmtime.Func)
        params = self.params.get(name, [])
        if len(args) != len(params):
            raise TypeError(f"{name} takes {len(params)} arguments, got {len(args)}")
        wasm_args = [_to_wasm(a, p.sort()) for a, p in zip(args, params)]
        return _call(self._engine, self._store, func, wasm_args, timeout)

    def init(self, *args: int | bool, timeout: float = 60.0) -> None:
        """Set the state from ``args``."""
        self._run("init", args, timeout)

    def update(self, name: str, *args: int | bool, timeout: float = 60.0) -> None:
        """Replace the state by update ``name`` of it and ``args``."""
        self._run(f"update.{name}", args, timeout)

    def read(self, name: str, timeout: float = 60.0) -> int | bool:
        """The value of read ``name`` on the state."""
        result = self._run(f"read.{name}", (), timeout)
        assert isinstance(result, int)
        return _of_wasm(result, self.reads[name].sort())


def _check_scalars(terms: list[smt.ExprRef]) -> None:
    for sort in [t.sort() for t in terms]:
        if _is_heap(sort):
            # wasmtime-py 47 cannot pass a GC reference: anyref fails, externref arrives as None.
            raise NotImplementedError(
                f"{sort} values cannot cross the wasm boundary, only Bool, BitVec and Int"
            )


def _call(engine, store, func: wasmtime.Func, args: list[int], timeout: float):
    """Call ``func``, trapping after ``timeout`` seconds."""
    store.set_epoch_deadline(1)
    timer = threading.Timer(timeout, engine.increment_epoch)
    timer.start()
    try:
        return func(store, *args)
    except (wasmtime.Trap, wasmtime.WasmtimeError) as error:
        raise WasmTrap(str(error).splitlines()[0]) from error
    finally:
        timer.cancel()


def _to_wasm(value: int | bool, sort: smt.SortRef) -> int:
    """The wasm argument for a Python value of ``sort``."""
    typ = wasm_type(sort)
    if sort == smt.BoolSort(sort.ctx):
        return int(bool(value))
    if sort == smt.IntSort(sort.ctx):
        if not -(1 << 63) <= value < (1 << 63):
            raise WasmTrap(f"{value} does not fit in i64")
        return int(value)
    bits = 32 if typ == "i32" else 64
    value = int(value) % (1 << bit_width(sort))
    return value - (1 << bits) if value >> (bits - 1) else value


def _of_wasm(result: int, sort: smt.SortRef) -> int | bool:
    """The Python value of a wasm result of ``sort``."""
    if sort == smt.BoolSort(sort.ctx):
        return result != 0
    if sort == smt.IntSort(sort.ctx):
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
