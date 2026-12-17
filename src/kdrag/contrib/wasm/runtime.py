"""
Instantiation and concrete execution.

`Machine` holds a store, as a z3 term, and instantiates decoded modules into
it in the order of `eval.ml`'s `init`. Constant expressions, active segments
and start functions run on the interpreter itself. Executions run the
evaluation copy of `eval.run` in chunks and service host calls in Python.

Function types are canonicalized iso-recursively: a recursion group is keyed
by its definitions, with references inside the group kept relative and
references outside it replaced by canonical ids.
"""

from dataclasses import dataclass
from typing import Callable

import kdrag.smt as smt

from . import eval as ev
from ._semantics import call
from .decode import Module, SubType, ValType, decode, default_value
from .syntax import (
    BV64,
    Admin,
    Admins,
    ArrayInst,
    Code,
    Config,
    ElemSegment,
    Frame,
    FuncInst,
    Int,
    MemInst,
    ModuleInst,
    Segment,
    StructInst,
    TableInst,
    Val,
    WasmStore,
    admins,
    instrs,
    stack,
)

PAGE = 0x10000


class WasmTrap(Exception):
    """A trap, with the reference interpreter's message."""


class WasmException(Exception):
    """An uncaught Wasm exception: the tag address and the payload."""


class Unfinished(Exception):
    """Execution did not finish within its step budget."""


Extern = tuple[str, int]  # ("func" | "table" | "memory" | "global" | "tag", address)


@dataclass
class Instance:
    address: int
    exports: dict[str, Extern]


def _key(t: ValType, group: tuple[int, int], ids: list[int], group_of) -> object:
    """A value type with type indices canonicalized relative to a recursion group."""
    if isinstance(t, tuple):
        _, nullable, heap = t
        if isinstance(heap, int):
            g, k = group_of[heap]
            heap = ("rec", k) if g == group[0] else ("id", ids[heap])
        return ("ref", nullable, heap)
    return t


class Machine:
    """A store of module instances, like the reference interpreter's script runner."""

    def __init__(self) -> None:
        self.type_keys: dict[object, int] = {}
        self.supertypes: dict[int, set[int]] = {}
        self.func_arity: dict[
            int, tuple[int, int]
        ] = {}  # canonical id: params, results
        self.counts = dict(
            modules=0, funcs=0, tables=0, mems=0, globals=0, tags=0, elems=0, datas=0
        )
        self.host_funcs: list[Callable[[list[smt.ExprRef]], list[smt.ExprRef]]] = []
        self.registered: dict[str, dict[str, Extern]] = {}
        self.store = WasmStore(
            smt.K(Int, ModuleInst(*[smt.K(Int, smt.IntVal(-1))] * 8)),
            smt.K(Int, FuncInst.HostFunc(-1, 0, 0, -1)),
            smt.K(
                Int,
                TableInst(smt.K(BV64, Val.NullRef), _bv(0), _bv(0), smt.BoolVal(False)),
            ),
            smt.K(
                Int,
                MemInst(
                    smt.K(BV64, smt.BitVecVal(0, 8)), _bv(0), _bv(0), smt.BoolVal(False)
                ),
            ),
            smt.K(Int, Val.NullRef),
            smt.K(Int, smt.IntVal(-1)),
            smt.K(Int, ElemSegment(smt.K(BV64, Val.NullRef), _bv(0))),
            smt.K(Int, Segment(smt.K(BV64, smt.BitVecVal(0, 8)), _bv(0))),
            smt.K(Int, StructInst(-1, smt.K(Int, Val.NullRef))),
            smt.K(
                Int,
                ArrayInst(
                    -1, smt.BitVecVal(0, 32), smt.K(smt.BitVecSort(32), Val.NullRef)
                ),
            ),
            0,
            0,
            smt.simplify(smt.Lambda(smt.Ints("a b"), smt.BoolVal(False))),
        )

    # Types

    def canonical_types(self, module: Module) -> list[int]:
        """Canonical ids of the module's types, registering new recursion groups."""
        ids: list[int] = []
        for g, group in enumerate(module.rec_groups):
            here = (g, 0)

            def key(t: SubType) -> object:
                def vt(v: ValType) -> object:
                    return _key(v, here, ids, module.group_of)

                supers = tuple(
                    ("rec", module.group_of[s][1])
                    if module.group_of[s][0] == g
                    else ("id", ids[s])
                    for s in t.supers
                )
                return (
                    t.final,
                    supers,
                    t.kind,
                    tuple(map(vt, t.params)),
                    tuple(map(vt, t.results)),
                    tuple((vt(f), m) for f, m in t.fields),
                )

            group_key = tuple(key(t) for t in group)
            first = len(ids)
            for k, t in enumerate(group):
                ident = self.type_keys.setdefault((group_key, k), len(self.type_keys))
                ids.append(ident)
                self.func_arity[ident] = (len(t.params), len(t.results))
            for k, t in enumerate(group):  # declared supertypes, transitively
                ident = ids[first + k]
                if ident not in self.supertypes:
                    closure = {ident}
                    for s in t.supers:
                        closure |= self.supertypes[ids[s]]
                    self.supertypes[ident] = closure
        self._update_subtype()
        return ids

    def _update_subtype(self) -> None:
        relation = smt.simplify(smt.Lambda(smt.Ints("a b"), smt.BoolVal(False)))
        for t, supers in self.supertypes.items():
            for s in supers:
                relation = smt.Store(relation, t, s, True)
        self.store = ev._replace(self.store, subtype=relation)

    def func_type_id(self, params: list[ValType], results: list[ValType]) -> int:
        """The canonical id of a final function type without supertypes."""
        m = Module()
        t = SubType(True, [], "func", params, results)
        m.rec_groups, m.types, m.group_of = [[t]], [t], [(0, 0)]
        return self.canonical_types(m)[0]

    # Allocation

    def _alloc(self, kind: str, value: smt.ExprRef) -> int:
        addr = self.counts[kind]
        self.counts[kind] += 1
        field = getattr(WasmStore, kind)(self.store)
        self.store = ev._replace(self.store, **{kind: smt.Store(field, addr, value)})
        return addr

    def add_host_func(
        self,
        params: list[ValType],
        results: list[ValType],
        f: Callable[[list[smt.ExprRef]], list[smt.ExprRef]],
    ) -> int:
        """A host function; `f` maps arguments to results, both in order."""
        self.host_funcs.append(f)
        ident = self.func_type_id(params, results)
        return self._alloc(
            "funcs",
            FuncInst.HostFunc(
                ident, len(params), len(results), len(self.host_funcs) - 1
            ),
        )

    def add_global(self, value: smt.ExprRef) -> int:
        return self._alloc("globals", value)

    def add_table(self, size: int, max: int | None, wide: bool = False) -> int:
        limit = max if max is not None else (1 << 64) - 1 if wide else 0xFFFF_FFFF
        return self._alloc(
            "tables",
            TableInst(
                smt.K(BV64, Val.NullRef), _bv(size), _bv(limit), smt.BoolVal(wide)
            ),
        )

    def add_memory(self, pages: int, max: int | None, wide: bool = False) -> int:
        limit = max if max is not None else (1 << 48 if wide else 0x10000)
        return self._alloc(
            "mems",
            MemInst(
                smt.K(BV64, smt.BitVecVal(0, 8)),
                _bv(pages),
                _bv(limit),
                smt.BoolVal(wide),
            ),
        )

    # Instantiation

    def instantiate(
        self, binary: bytes | Module, imports: list[Extern] | None = None
    ) -> Instance:
        """`Eval.init`: allocate the module, run its segments and start function."""
        module = binary if isinstance(binary, Module) else decode(binary)
        imports = imports if imports is not None else self.resolve(module)
        if len(imports) != len(module.imports):
            raise ValueError("wrong number of imports")
        type_ids = self.canonical_types(module)
        address = self.counts["modules"]
        self.counts["modules"] += 1
        spaces: dict[str, list[int]] = {
            k: []
            for k in ("funcs", "tables", "mems", "globals", "tags", "elems", "datas")
        }
        kinds = {
            "func": "funcs",
            "table": "tables",
            "memory": "mems",
            "global": "globals",
            "tag": "tags",
        }
        for (_, _, kind, _), (ext_kind, addr) in zip(module.imports, imports):
            if ext_kind != kind:
                raise ValueError(
                    f"incompatible import: expected {kind}, got {ext_kind}"
                )
            spaces[kinds[kind]].append(addr)

        def publish() -> None:
            inst = ModuleInst(
                _int_array(type_ids),
                *[
                    _int_array(spaces[k])
                    for k in (
                        "funcs",
                        "tables",
                        "mems",
                        "globals",
                        "tags",
                        "elems",
                        "datas",
                    )
                ],
            )
            modules = WasmStore.modules(self.store)
            self.store = ev._replace(
                self.store, modules=smt.Store(modules, address, inst)
            )

        for t in module.tags:
            spaces["tags"].append(self._alloc("tags", smt.IntVal(type_ids[t])))
        for t, (locals, body) in zip(module.funcs, module.codes):
            sub = module.types[t]
            func = FuncInst.Func(
                type_ids[t],
                len(sub.params),
                len(sub.results),
                address,
                stack(*[default_value(v) for v in locals]),
                body,
            )
            spaces["funcs"].append(self._alloc("funcs", func))
        publish()
        for _, _, init in module.globals:
            value = self.eval_const(address, [init])[0]
            spaces["globals"].append(self._alloc("globals", value))
            publish()
        for limits, _, init in module.tables:
            ref = self.eval_const(address, [init])[0]
            limit = (
                limits.max
                if limits.max is not None
                else (1 << 64) - 1
                if limits.wide
                else 0xFFFF_FFFF
            )
            table = TableInst(
                smt.K(BV64, ref), _bv(limits.min), _bv(limit), smt.BoolVal(limits.wide)
            )
            spaces["tables"].append(self._alloc("tables", table))
        for limits in module.mems:
            limit = (
                limits.max
                if limits.max is not None
                else (1 << 48 if limits.wide else 0x10000)
            )
            mem = MemInst(
                smt.K(BV64, smt.BitVecVal(0, 8)),
                _bv(limits.min),
                _bv(limit),
                smt.BoolVal(limits.wide),
            )
            spaces["mems"].append(self._alloc("mems", mem))
        for data, _ in module.datas:
            content = smt.K(BV64, smt.BitVecVal(0, 8))
            for k, b in enumerate(data):
                content = smt.Store(content, _bv(k), smt.BitVecVal(b, 8))
            spaces["datas"].append(
                self._alloc("datas", Segment(content, _bv(len(data))))
            )
        publish()
        for _, inits, _ in module.elems:
            refs = self.eval_const(address, inits) if inits else []
            content = smt.K(BV64, Val.NullRef)
            for k, r in enumerate(refs):
                content = smt.Store(content, _bv(k), r)
            spaces["elems"].append(
                self._alloc("elems", ElemSegment(content, _bv(len(refs))))
            )
        publish()
        exports = {}
        for name, kind, index in module.exports:
            exports[name] = (kind, spaces[kinds[kind]][index])
        # Active and declarative segments, then the start function.
        I = ev.Instr
        code = []
        for x, (_, inits, mode) in enumerate(module.elems):
            if mode[0] == "active":
                code += _plain_list(mode[2])
                code += [
                    I.Const(_i32(0)),
                    I.Const(_i32(len(inits))),
                    I.TableInit(mode[1], x),
                    I.ElemDrop(x),
                ]
            elif mode[0] == "declarative":
                code.append(I.ElemDrop(x))
        for x, (data, mode) in enumerate(module.datas):
            if mode[0] == "active":
                code += _plain_list(mode[2])
                code += [
                    I.Const(_i32(0)),
                    I.Const(_i32(len(data))),
                    I.MemoryInit(mode[1], x),
                    I.DataDrop(x),
                ]
        if module.start is not None:
            code.append(I.Call(module.start))
        if code:
            self.execute(self.config(address, instrs(*code)))
        return Instance(address, exports)

    def resolve(self, module: Module) -> list[Extern]:
        """Imports looked up among the registered instances."""
        out = []
        for mod, name, kind, _ in module.imports:
            try:
                out.append(self.registered[mod][name])
            except KeyError:
                raise ValueError(f"unknown import {mod}.{name}") from None
        return out

    def register(self, name: str, instance: Instance) -> None:
        self.registered[name] = instance.exports

    # Execution

    def config(
        self, module: int, code: smt.ExprRef, values: smt.ExprRef = stack()
    ) -> smt.ExprRef:
        """A configuration that runs `code` in a frame of the instance at `module`."""
        frame = Frame(module, smt.K(Int, Val.NullRef))
        return Config(
            self.store,
            frame,
            Code.Code(values, admins(*[Admin.Plain(i) for i in _list(code)])),
        )

    def eval_const(self, module: int, exprs: list[smt.ExprRef]) -> list[smt.ExprRef]:
        """The values of constant expressions, in order."""
        flat = []
        for e in exprs:
            flat += _plain_list(e)
        values = self.execute(
            self.config(module, instrs(*flat))
        )  # keeps what they allocate
        assert len(values) == len(exprs), "wrong number of results on stack"
        return values

    def invoke(
        self, func: int, args: list[smt.ExprRef], max_steps: int = 10**6
    ) -> list[smt.ExprRef]:
        """Call the function at address `func`; the results in order."""
        c = Config(
            self.store,
            Frame(-1, smt.K(Int, Val.NullRef)),
            Code.Code(stack(*reversed(args)), admins(Admin.Invoke(func))),
        )
        return self.execute(c, max_steps)

    def execute(
        self, c: smt.ExprRef, max_steps: int = 10**6, commit: bool = True
    ) -> list[smt.ExprRef]:
        """Run `c` to completion and return the values left, first pushed first."""
        chunk, steps = 2000, 0
        while True:
            out = call(ev.run, smt.IntVal(chunk), c)
            if out is None:  # z3 gave up part way
                chunk //= 2
                if chunk == 0:
                    raise RuntimeError("evaluation does not make progress")
                continue
            c, steps = out, steps + chunk
            if commit:
                self.store = Config.store(c)
            code = Config.code(c)
            es = smt.simplify(Code.admins(code))
            if smt.is_true(smt.simplify(Admins.is_End(es))):
                return list(reversed(_list(smt.simplify(Code.values(code)))))
            head = smt.simplify(Admins.head(es))
            if smt.is_true(smt.simplify(Admin.is_Trapping(head))):
                raise WasmTrap(str(smt.simplify(Admin.trap(head))).replace("_", " "))
            if smt.is_true(smt.simplify(Admin.is_Throwing(head))):
                raise WasmException(head)
            pending = _find_host_call(c)
            if pending is not None:
                c = self._service(c, pending)
                continue
            if steps >= max_steps:
                raise Unfinished(f"no result after {steps} steps")

    def _service(self, c: smt.ExprRef, then: smt.ExprRef) -> smt.ExprRef:
        """Replace a pending host call with its results."""
        call, rest = then.arg(0), then.arg(1)
        func = smt.simplify(WasmStore.funcs(Config.store(c))[call.arg(0)])
        f = self.host_funcs[smt.simplify(FuncInst.host_index(func)).as_long()]
        results = f(list(reversed(_list(call.arg(1)))))
        replacement = rest
        for r in reversed(results):
            replacement = Admins.Then(Admin.Plain(ev.Instr.Const(r)), replacement)
        return smt.substitute(c, (then, replacement))


def _bv(n: int) -> smt.BitVecNumRef:
    return smt.BitVecVal(n, 64)


def _i32(n: int) -> smt.ExprRef:
    return Val.I32(smt.BitVecVal(n, 32))


def _int_array(xs: list[int]) -> smt.ExprRef:
    out = smt.K(Int, smt.IntVal(-1))
    for k, x in enumerate(xs):
        out = smt.Store(out, k, x)
    return out


def _list(s: smt.ExprRef) -> list[smt.ExprRef]:
    """The elements of a concrete `Stack` or `Instrs`, top first."""
    out = []
    while s.num_args() == 2:
        out.append(s.arg(0))
        s = s.arg(1)
    return out


def _plain_list(xs: smt.ExprRef) -> list[smt.ExprRef]:
    return _list(xs)


def _find_host_call(t: smt.ExprRef) -> smt.ExprRef | None:
    """The `Then(CallingHost(...), rest)` node in `t`, if any."""
    todo, seen = [t], set()
    while todo:
        e = todo.pop()
        if e.get_id() in seen or not smt.is_app(e):
            continue
        seen.add(e.get_id())
        if e.decl() == Admins.Then and e.arg(0).decl() == Admin.CallingHost:
            return e
        todo.extend(e.children())
    return None
