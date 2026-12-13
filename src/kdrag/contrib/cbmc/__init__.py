"""Reflect typed CBMC GOTO into ordinary Knuckledragger definitions.

Install the optional ``cbmcpy`` bindings (distribution ``kdrag-cbmc``).
Prepare and instrument the model with CBMC before calling :func:`reflect`.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
from itertools import count
import os
import re
from types import ModuleType
from typing import TYPE_CHECKING

import kdrag as kd
from kdrag import smt

if TYPE_CHECKING:
    import cbmcpy as cp

RETURNED_PC = -1
"""PC of a frame whose function has executed ``END_FUNCTION``."""
STOPPED_PC = -2
"""PC of a frame stopped by exhausted object IDs (event ``-1``)."""

# Terms of the reflected sorts. These are plain z3 terms; the names only say
# which sort to expect.
type StateRef = smt.ExprRef  # Program.State: (frame, call_stack, world)
type FrameRef = smt.ExprRef  # Program.Frame: one function's locals and PC
type WorldRef = smt.ExprRef  # Program.World: memory and globals


@dataclass(frozen=True)
class Instruction:
    """A reflected GOTO instruction (``goto_programt::instructiont``)."""

    location_number: int
    type: str
    text: str
    file: str
    line: int | None
    comment: str


class UnsupportedGoto(NotImplementedError):
    """The model uses an operation outside the reflected GOTO fragment."""


@dataclass(frozen=True)
class Block:
    """A basic block and its definition ``step(before, event, after)``.

    ``pc`` is the location number of the first instruction. ``successors``
    are intraprocedural CFG edges; a call's successor is its return site.
    """

    pc: int
    name: str
    instructions: tuple[Instruction, ...]
    step: smt.FuncDeclRef
    successors: tuple[int, ...]
    callee: str | None = None


@dataclass
class Function:
    """A reflected ``goto_functiont`` and its frame constructor."""

    name: str
    parameters: tuple[str, ...]
    entry_pc: int
    loop_heads: tuple[int, ...]
    blocks: dict[int, Block] = field(default_factory=dict)
    properties: dict[int, Instruction] = field(default_factory=dict)
    locals: dict[str, smt.FuncDeclRef] = field(default_factory=dict)
    addresses: dict[str, smt.FuncDeclRef] = field(default_factory=dict)
    pc: smt.FuncDeclRef = field(init=False, repr=False)
    return_value: smt.FuncDeclRef | None = None
    constructor: smt.FuncDeclRef = field(init=False, repr=False)
    recognizer: smt.FuncDeclRef = field(init=False, repr=False)

    def pretty(
        self,
        *,
        width: int = 80,
        show_goto: bool = False,
        show_equations: bool = True,
        pc: int | None = None,
    ) -> str:
        """Show every block (or the block at ``pc``) with C source and equations."""
        from ._pretty import pretty_function

        return pretty_function(
            self, width=width, show_goto=show_goto, show_equations=show_equations, pc=pc
        )

    def block_at(self, location_number: int) -> Block:
        """The block containing the instruction at ``location_number``."""
        for block in self.blocks.values():
            if any(i.location_number == location_number for i in block.instructions):
                return block
        raise KeyError(location_number)

    def _entry_frame(self, arguments: Sequence[smt.ExprRef]) -> FrameRef:
        """The frame at the entry PC: parameters from ``arguments``, other slots zero."""
        args = dict(zip(self.parameters, arguments))
        values = [
            args.get(name, _zero(slot.range())) for name, slot in self.locals.items()
        ]
        values.extend(
            _zero(self.constructor.domain(i))
            for i in range(len(values) + 1, self.constructor.arity())
        )
        return self.constructor(self.entry_pc, *values)


@dataclass(frozen=True)
class Program:
    """Reflected functions and the transition system they define.

    ``step(before, event, after)`` is the disjunction of every block's step.
    Event 0 is ordinary execution, a positive event indexes ``properties``
    and marks a failed assertion, and ``-1`` marks exhausted object IDs.
    """

    functions: dict[str, Function]
    properties: dict[int, Instruction]
    State: smt.DatatypeSortRef
    Frame: smt.DatatypeSortRef
    World: smt.DatatypeSortRef
    zero_world: smt.ExprRef
    globals: dict[str, smt.FuncDeclRef]
    pointer_bits: int
    object_bits: int
    step: smt.FuncDeclRef
    trace: smt.FuncDeclRef
    reach: smt.FuncDeclRef
    no_fail: smt.FuncDeclRef
    memory_ops: dict[str, smt.FuncDeclRef] = field(default_factory=dict)

    def pointer_object(self, pointer: smt.ExprRef) -> smt.ExprRef:
        """``__CPROVER_POINTER_OBJECT``: the high ``object_bits`` of a pointer."""
        width = self.pointer_bits
        return smt.Extract(width - 1, width - self.object_bits, pointer)

    def pointer_offset(self, pointer: smt.ExprRef) -> smt.ExprRef:
        """``__CPROVER_POINTER_OFFSET``: the remaining low bits of a pointer."""
        return smt.Extract(self.pointer_bits - self.object_bits - 1, 0, pointer)

    def in_bounds(
        self, world: WorldRef, pointer: smt.ExprRef, size: smt.ExprRef
    ) -> smt.BoolRef:
        """The bytes lie in a live object, within its ``object_size``."""
        obj, offset = self.pointer_object(pointer), self.pointer_offset(pointer)
        w = self.pointer_bits + 1
        return smt.And(
            smt.UGT(obj, 1),
            self.World.live(world)[obj],
            offset >= 0,
            smt.ULE(
                _resize(offset, w) + _resize(size, w),
                _resize(self.World.object_size(world)[obj], w),
            ),
        )

    def entry(
        self, function: str, *arguments: smt.ExprRef, world: WorldRef | None = None
    ) -> StateRef:
        """Construct a direct entry. Pass the initialized world for a C call.

        ``zero_world`` is the input to ``__CPROVER__start`` or
        ``__CPROVER_initialize``. Direct calls with a supplied world share it.
        """
        f = self.functions[function]
        if len(arguments) != len(f.parameters):
            raise TypeError(f"{function} expects {len(f.parameters)} arguments")
        if world is None:
            world = self.zero_world
        return self.State.mk(
            f._entry_frame(arguments), smt.Empty(smt.SeqSort(self.Frame)), world
        )

    def returned(self, function: str, state: StateRef) -> smt.BoolRef:
        """The active frame of ``function`` has executed ``END_FUNCTION``."""
        f = self.functions[function]
        frame = self.State.frame(state)
        return smt.And(f.recognizer(frame), f.pc(frame) == RETURNED_PC)

    def valid_no_fail(
        self,
        function: str,
        *arguments: smt.ExprRef,
        world: WorldRef | None = None,
        requires: smt.BoolRef | bool = True,
        ensures: Callable[[smt.ExprRef | None, WorldRef], smt.BoolRef | bool] = (
            lambda return_value, world: True
        ),
    ) -> smt.BoolRef:
        """Partial correctness without failure for a direct call (AutoCorres ``validNF``).

        Under ``requires``, no reachable step fails a property, and every
        top-level return satisfies ``ensures(return_value, final_world)``
        (``None`` for void). Running out of object IDs stops execution
        without failing, as in CBMC, where it is a tool limit. Quantify
        symbolic inputs outside this call.

        For a function checked with CBMC's ``code_contractst`` the C
        contract is already in the program as assumptions and assertions,
        so ``valid_no_fail(name, *args, world=world)`` states it.
        """
        initial = self.entry(function, *arguments, world=world)
        final = smt.FreshConst(self.State, prefix="final")
        return_value = self.functions[function].return_value
        value = None if return_value is None else return_value(self.State.frame(final))
        returns = smt.And(
            self.reach(initial, final),
            self.returned(function, final),
            smt.Length(self.State.call_stack(final)) == 0,
        )
        return smt.Implies(
            requires,
            smt.And(
                self.no_fail(initial),
                smt.ForAll(
                    [final],
                    smt.Implies(returns, ensures(value, self.State.world(final))),
                ),
            ),
        )


def _first_failure(
    checks: Sequence[tuple[smt.BoolRef, int]], otherwise: smt.ArithRef
) -> smt.ArithRef:
    """The event of the first failing check, or ``otherwise`` if all hold.

    ``checks`` lists ``(guard, event)`` in execution order. The result is a
    linear ``If`` chain, so its size grows with the number of checks.
    """
    event = otherwise
    for guard, label in reversed(checks):
        event = smt.If(guard, event, label)
    return event


def _zero(sort: smt.SortRef) -> smt.ExprRef:
    """The zero (or false) value of ``sort``, as CBMC zero-initializes."""
    if sort == smt.BoolSort():
        return smt.BoolVal(False)
    if sort == smt.IntSort():
        return smt.IntVal(0)
    if isinstance(sort, smt.BitVecSortRef):
        return smt.BitVecVal(0, sort.size())
    if isinstance(sort, smt.ArraySortRef):
        return smt.K(sort.domain(), _zero(sort.range()))
    raise UnsupportedGoto(f"no initial term for {sort}")


def _resize(value: smt.ExprRef, width: int, signed: bool = False) -> smt.ExprRef:
    """Truncate or extend the bitvector ``value`` to ``width`` bits."""
    assert isinstance(value, smt.BitVecRef)
    extra = width - value.size()
    if extra < 0:
        return smt.Extract(width - 1, 0, value)
    if extra:
        return (smt.SignExt if signed else smt.ZeroExt)(extra, value)
    return value


def _name(text: str) -> str:
    """``text`` with every character not allowed in an identifier replaced by ``_``."""
    return re.sub(r"[^a-zA-Z0-9_]", "_", text)


def _update_fields(
    original: smt.ExprRef, fields: Iterable[tuple[smt.FuncDeclRef, smt.ExprRef]]
) -> smt.ExprRef:
    """``original`` with each field that differs from it updated."""
    assert isinstance(original, smt.DatatypeRef)
    result = original
    for accessor, value in fields:
        if not value.eq(accessor(original)):
            result = result.update_field(accessor, value)
    return result


_namespaces = count()


def reflect(
    model: cp.goto_modelt,
    *,
    entries: tuple[str, ...] | None = None,
    namespace: str = "goto",
    object_bits: int = 8,
) -> Program:
    """Reflect available bodies, or the call graph of ``entries`` and initialization.

    Use the same ``object_bits`` as CBMC. Only little-endian targets are
    supported. Runs CBMC's ``rewrite_rw_ok`` and recomputes the model's
    location numbers, which become PCs.
    """
    import cbmcpy as cp

    if not hasattr(cp, "rewrite_rw_ok"):
        raise ImportError("kdrag.contrib.cbmc needs a newer cbmcpy (rewrite_rw_ok)")
    # As cbmc does before symex: give r_ok/w_ok CBMC's meaning.
    cp.rewrite_rw_ok(model)
    model.goto_functions.compute_location_numbers()
    return _Reflector(
        cp, model, entries, f"{namespace}.{next(_namespaces)}", object_bits
    ).build()


@dataclass
class _FunctionInfo:
    """Reflection bookkeeping for one function, next to its public ``Function``."""

    fn: Function
    body: cp.goto_programt
    basic_blocks: list[list[cp.instructiont]]
    variables: dict[str, cp.typet]
    # Address-taken locals: the frame slot holding each one's address.
    address_taken: dict[str, smt.FuncDeclRef]
    return_type: cp.typet | None


class _Reflector:
    """Collects a model's functions, then defines their sorts and block steps."""

    def __init__(
        self,
        cp: ModuleType,
        model: cp.goto_modelt,
        entries: tuple[str, ...] | None,
        prefix: str,
        object_bits: int,
    ) -> None:
        from ._lower import Lowering

        self.cp, self.prefix = cp, prefix
        self.symbols = model.symbol_table
        self.ns = cp.namespacet(self.symbols)
        self.low = Lowering(self)
        self.functions: dict[str, _FunctionInfo] = {}
        self.properties: dict[int, Instruction] = {}
        self.call_sites: dict[str, list[tuple[_FunctionInfo, cp.instructiont]]] = {}
        self.address_taken: set[str] = set()
        self.global_types: dict[str, cp.typet] = {}
        self.memory_ops: dict[str, smt.FuncDeclRef] = {}
        self.pointer_bits = self.arch("pointer_width")
        if self.arch("endianness") != 1:
            raise UnsupportedGoto("expected a little-endian CBMC target")
        if not 2 <= object_bits < self.pointer_bits:
            raise ValueError(
                "object_bits must leave room for an offset and two reserved IDs"
            )
        self.object_bits = object_bits
        self.offset_bits = self.pointer_bits - object_bits
        self.ptr = smt.BitVecSort(self.pointer_bits)
        self.obj = smt.BitVecSort(object_bits)
        bodies = model.goto_functions.function_map
        roots = (
            list(entries)
            if entries is not None
            else [n for n, f in bodies.items() if f.body_available()]
        )
        if "__CPROVER_initialize" in bodies and "__CPROVER_initialize" not in roots:
            roots.append("__CPROVER_initialize")
        for name in roots:
            self.collect(name, bodies)

    def arch(self, field: str) -> int:
        """The model's constant ``__CPROVER_architecture_<field>``."""
        symbol = self.symbols.lookup(f"__CPROVER_architecture_{field}")
        if symbol is None:
            raise UnsupportedGoto(f"GOTO model lacks architecture field {field}")
        expression = symbol.value
        while expression.id() == self.cp.ID_typecast:
            expression = expression.operands()[0]
        result = self.cp.numeric_cast(expression)
        if result is None:
            raise UnsupportedGoto(f"nonconstant architecture field {field}")
        return result

    def instruction(self, ins: cp.instructiont) -> Instruction:
        """The reflected record of a GOTO instruction, with its source location."""
        s = ins.source_location()
        line = s.get_line()
        file = s.get_file()
        if file and not file.startswith("<"):
            file = os.path.join(s.get(self.cp.ID_working_directory), file)
        return Instruction(
            ins.location_number,
            ins.to_string(),
            str(ins).strip(),
            file,
            int(line) if line.isdecimal() else None,
            s.get_comment(),
        )

    def error(
        self, function: str, ins: cp.instructiont, error: Exception | str
    ) -> UnsupportedGoto:
        """``error``, located at an instruction of ``function``."""
        i = self.instruction(ins)
        return UnsupportedGoto(
            f"{function}, GOTO {i.location_number} ({i.file}:{i.line}): {error}"
        )

    def collect(self, name: str, bodies: dict[str, cp.goto_functiont]) -> None:
        """Split ``name`` into basic blocks and collect its callees, recursively."""
        if name in self.functions:
            return
        cp = self.cp
        f = bodies.get(name)
        if f is None or not f.body_available():
            raise UnsupportedGoto(f"missing GOTO body for {name}")
        params = tuple(f.parameter_identifiers)
        instrs = f.body.instructions
        if not instrs:
            raise UnsupportedGoto(f"empty body for {name}")
        # A basic block ends at a jump target or around any instruction with
        # its own edges (branch, call, assumption, return). Assertions stay
        # inside a block; its event is the first one that fails.
        terminators = {cp.ASSUME, cp.GOTO, cp.FUNCTION_CALL, cp.END_FUNCTION}
        basic_blocks = []
        previous = None
        for ins in instrs:
            if (
                previous is None
                or ins.is_target()
                or ins.type() in terminators
                or previous.type() in terminators
            ):
                basic_blocks.append([])
            basic_blocks[-1].append(ins)
            previous = ins
        variables = {p: self.symbols[p].type for p in params}
        fn = Function(
            name,
            params,
            instrs[0].location_number,
            tuple(i.location_number for i in cp.natural_loops(f.body)),
        )
        ret = cp.to_code_type(self.symbols[name].type).return_type()
        return_type = None if ret.id() == cp.ID_empty else ret
        info = _FunctionInfo(fn, f.body, basic_blocks, variables, {}, return_type)
        try:
            for typ in variables.values():
                self.low.sort(typ)
            if info.return_type is not None:
                self.low.sort(info.return_type)
        except UnsupportedGoto as exc:
            raise self.error(name, instrs[0], exc) from exc
        self.functions[name] = info
        for ins in instrs:
            try:
                self.collect_expr(ins.code(), variables)
                if ins.has_condition():
                    self.collect_expr(ins.condition(), variables)
                if ins.is_function_call():
                    expr = ins.call_function()
                    if expr.id() != cp.ID_symbol:
                        raise UnsupportedGoto("indirect call")
                    callee = cp.to_symbol_expr(expr).identifier()
                    if callee != "__CPROVER_deallocate":
                        self.collect(callee, bodies)
                        self.call_sites.setdefault(callee, []).append((info, ins))
            except UnsupportedGoto as exc:
                raise self.error(name, ins, exc) from exc

    def collect_expr(self, expr: cp.exprt, variables: dict[str, cp.typet]) -> None:
        """Record the locals, globals and address-taken symbols in ``expr``."""
        cp = self.cp
        op = expr.id()
        # INPUT/OUTPUT and their format arguments are trace annotations.
        if op == cp.ID_code and expr.get(cp.ID_statement) in (
            cp.ID_input,
            cp.ID_output,
        ):
            return
        if op == cp.ID_symbol and expr.type().id() != cp.ID_code:
            name = cp.to_symbol_expr(expr).identifier()
            self.low.sort(expr.type())
            symbol = self.symbols.lookup(name)
            if symbol is not None and symbol.is_static_lifetime:
                if (
                    symbol.is_extern
                    and symbol.value.is_nil()
                    and not name.startswith("__CPROVER_")
                ):
                    raise UnsupportedGoto(f"unresolved external object {name}")
                self.global_types[name] = expr.type()
            else:
                variables[name] = expr.type()
        if op == cp.ID_address_of:
            root = expr.operands()[0]
            while root.id() in (cp.ID_index, cp.ID_member):
                root = root.operands()[0]
            if root.id() == cp.ID_symbol and root.type().id() != cp.ID_code:
                self.address_taken.add(cp.to_symbol_expr(root).identifier())
        for sub in expr.operands():
            self.collect_expr(sub, variables)

    def define(
        self, name: str, args: list[smt.ExprRef], body: smt.ExprRef
    ) -> smt.FuncDeclRef:
        """A definition named within this program's namespace."""
        return kd.kernel.define_simple(f"{self.prefix}.{name}", args, body)

    def setup_sorts(self) -> None:
        """Declare Frame (one constructor per function), World, and State."""
        low = self.low
        frame = smt.Datatype(f"{self.prefix}.Frame")
        for idx, info in enumerate(self.functions.values()):
            fn = info.fn
            tag = f"{self.prefix}.f{idx}.{_name(fn.name)}"
            fields = [(f"{tag}.pc", smt.IntSort())]
            # An address-taken local lives in memory; its slot holds the address.
            # An address-taken parameter keeps its value slot and gets an extra
            # address slot, filled by the entry-setup block.
            for n, typ in info.variables.items():
                sort = (
                    self.ptr
                    if n in self.address_taken and n not in fn.parameters
                    else low.sort(typ)
                )
                local = _name(n.rsplit("::", 1)[-1])
                fields.append((f"{tag}.v{len(fields)}.{local}", sort))
            for n in fn.parameters:
                if n in self.address_taken:
                    fields.append((f"{tag}.v{len(fields)}.address", self.ptr))
            if info.return_type is not None:
                fields.append((f"{tag}.return_value", low.sort(info.return_type)))
            frame.declare(tag, *fields)
        self.Frame = frame.create()
        for idx, info in enumerate(self.functions.values()):
            fn = info.fn
            fn.constructor = self.Frame.constructor(idx)
            fn.recognizer = self.Frame.recognizer(idx)
            fn.pc = self.Frame.accessor(idx, 0)
            for j, n in enumerate(info.variables, 1):
                fn.locals[n] = self.Frame.accessor(idx, j)
            j = 1 + len(info.variables)
            for n in info.variables:
                if n not in self.address_taken:
                    continue
                if n in fn.parameters:
                    info.address_taken[n] = self.Frame.accessor(idx, j)
                    j += 1
                else:
                    info.address_taken[n] = fn.locals[n]
            fn.addresses.update(info.address_taken)
            if info.return_type is not None:
                fn.return_value = self.Frame.accessor(idx, j)
            if fn.return_value is not None or any(
                n in info.address_taken for n in fn.parameters
            ):
                # A synthetic entry-setup block runs before the first instruction.
                fn.entry_pc = -3 - idx
        # Address-taken globals get fixed objects, from ID 2.
        self.static: dict[str, smt.ExprRef] = {}
        for n in sorted(self.address_taken & self.global_types.keys()):
            obj = len(self.static) + 2
            if obj >= 1 << self.object_bits:
                raise UnsupportedGoto("static objects exceed object ID capacity")
            self.static[n] = smt.BitVecVal(obj << self.offset_bits, self.pointer_bits)
        fields = [
            ("heap", smt.ArraySort(self.ptr, smt.BitVecSort(8))),
            ("object_size", smt.ArraySort(self.obj, self.ptr)),
            ("live", smt.ArraySort(self.obj, smt.BoolSort())),
            ("dynamic", smt.ArraySort(self.obj, smt.BoolSort())),
            ("next_object", self.obj),
        ]
        global_names = [n for n in self.global_types if n not in self.static]
        fields.extend(
            (
                f"{self.prefix}.g{i}.{_name(n.rsplit('::', 1)[-1])}",
                low.sort(self.global_types[n]),
            )
            for i, n in enumerate(global_names)
        )
        self.World = kd.Struct(f"{self.prefix}.World", *fields)
        self.memory_fields = {
            k: self.World.accessor(0, i) for i, (k, _) in enumerate(fields[:5])
        }
        self.global_fields = {
            n: self.World.accessor(0, i + 5) for i, n in enumerate(global_names)
        }
        values = {n: _zero(acc.range()) for n, acc in self.memory_fields.items()}
        values["next_object"] = smt.BitVecVal(len(self.static) + 2, self.object_bits)
        for n, p in self.static.items():
            obj = low.pointer_object(p)
            values["live"] = smt.Store(values["live"], obj, True)
            values["object_size"] = smt.Store(
                values["object_size"], obj, low.nbytes(self.global_types[n])
            )
        self.zero_world = self.World.mk(
            *values.values(), *(_zero(a.range()) for a in self.global_fields.values())
        )
        self.State = kd.Struct(
            f"{self.prefix}.State",
            ("frame", self.Frame),
            ("call_stack", smt.SeqSort(self.Frame)),
            ("world", self.World),
        )

    def build(self) -> Program:
        """Define every block's step and the transition system over them."""
        self.setup_sorts()
        s, t = smt.Consts("before after", self.State)
        e = smt.Int("event")
        steps = []
        for info in self.functions.values():
            fn = info.fn
            body_pc = info.basic_blocks[0][0].location_number
            if body_pc != fn.entry_pc:
                st = _SymexState(self, info, s)
                for n in fn.parameters:
                    if n in info.address_taken:
                        st.decl(n, st.values[n])
                if fn.return_value is not None:
                    st.return_value = st.nondet(
                        fn.return_value.range(), "initial_return_value"
                    )
                steps.append(
                    self.block(
                        info, fn.entry_pc, (), s, e, t, st, [st.edge(t, e, body_pc)]
                    )
                )
            for bb in info.basic_blocks:
                st = _SymexState(self, info, s)
                for ins in bb:
                    try:
                        edges = self.lower_instruction(st, ins, e, t)
                    except UnsupportedGoto as exc:
                        raise self.error(fn.name, ins, exc) from exc
                if edges is None:
                    edges = [st.edge(t, e, self.successor(info, bb[-1]))]
                steps.append(
                    self.block(info, bb[0].location_number, bb, s, e, t, st, edges)
                )
        step = self.define("step", [s, e, t], smt.Or(*(r(s, e, t) for r in steps)))
        tr, i = smt.Const("states", smt.SeqSort(self.State)), smt.Int("i")
        length = smt.Length(tr)
        trace = self.define(
            "trace",
            [tr],
            smt.And(
                length > 0,
                smt.ForAll(
                    [i],
                    smt.Implies(
                        smt.And(i >= 0, i + 1 < length),
                        smt.Exists([e], step(tr[i], e, tr[i + 1])),
                    ),
                ),
            ),
        )
        reach = self.define(
            "reach",
            [s, t],
            smt.Exists([tr], smt.And(trace(tr), tr[0] == s, tr[length - 1] == t)),
        )
        u = smt.Const("successor", self.State)
        no_fail = self.define(
            "no_fail",
            [s],
            smt.Not(smt.Exists([t, e, u], smt.And(reach(s, t), e > 0, step(t, e, u)))),
        )
        functions = {n: info.fn for n, info in self.functions.items()}
        return Program(
            functions,
            self.properties,
            self.State,
            self.Frame,
            self.World,
            self.zero_world,
            self.global_fields,
            self.pointer_bits,
            self.object_bits,
            step,
            trace,
            reach,
            no_fail,
            self.memory_ops,
        )

    def block(
        self,
        info: _FunctionInfo,
        pc: int,
        bb: Sequence[cp.instructiont],
        s: StateRef,
        e: smt.ArithRef,
        t: StateRef,
        st: _SymexState,
        edges: list[smt.BoolRef],
    ) -> smt.FuncDeclRef:
        """Define the step of the block at ``pc`` from its lowered state and edges."""
        guards = [g for g, _ in st.capacity_guards]
        body = edges[0] if len(edges) == 1 else smt.Or(*edges)
        if guards:
            body = smt.And(*guards, body)
        if guards:
            # Out of object IDs at the j-th allocation: stop at a terminal PC
            # with event -1, unless an assertion before it already failed.
            stopped = st.state_term(st.frame_at(STOPPED_PC), world=self.State.world(s))
            body = smt.Or(
                body,
                *(
                    smt.And(
                        *guards[:j],
                        smt.Not(g),
                        e == _first_failure(checks, smt.IntVal(-1)),
                        t == stopped,
                    )
                    for j, (g, checks) in enumerate(st.capacity_guards)
                ),
            )
        body = smt.Exists(st.nondets, body) if st.nondets else body
        fn = info.fn
        instructions = tuple(self.instruction(ins) for ins in bb)
        successors = (info.basic_blocks[0][0].location_number,)
        label = "entry_setup"
        callee = None
        if bb:
            first, last = bb[0], bb[-1]
            successors = tuple(
                ins.location_number for ins in info.body.get_successors(last)
            )
            if last.is_function_call():
                callee = self.cp.to_symbol_expr(last.call_function()).identifier()
            source_labels = [n for n in first.labels if not n.startswith("__CPROVER")]
            if source_labels:
                label = _name(source_labels[0])
            elif pc in fn.loop_heads:
                label = "loop_head"
            elif first.is_goto() and first.is_backwards_goto():
                label = "loop_back"
            elif first.is_end_function():
                label = "return"
            else:
                label = instructions[0].type.lower()
            line = instructions[0].line
            label += f"_l{line}" if line is not None else f"_goto{pc}"
        name = f"{_name(fn.name)}.{label}"
        if any(b.name == name for b in fn.blocks.values()):
            name += f"_goto{pc}"
        frame = self.State.frame(s)
        step = self.define(
            name, [s, e, t], smt.And(fn.recognizer(frame), fn.pc(frame) == pc, body)
        )
        fn.blocks[pc] = Block(pc, name, instructions, step, successors, callee)
        return step

    def successor(self, info: _FunctionInfo, ins: cp.instructiont) -> int:
        """The PC after ``ins``, which must have exactly one successor."""
        successors = info.body.get_successors(ins)
        if len(successors) != 1:
            raise UnsupportedGoto(
                f"expected one successor at GOTO {ins.location_number}"
            )
        return successors[0].location_number

    def lower_instruction(
        self,
        st: _SymexState,
        ins: cp.instructiont,
        event: smt.ArithRef,
        after: StateRef,
    ) -> list[smt.BoolRef] | None:
        """Add one instruction's effect to ``st``; return edges if it ends the block."""
        cp, low, info = self.cp, self.low, st.info
        match ins.type():
            case cp.SKIP | cp.LOCATION:
                pass
            case cp.OTHER:
                other = ins.get_other()
                statement = other.get(cp.ID_statement)
                if statement == cp.ID_expression:
                    (expression,) = other.operands()
                    if (
                        expression.id() == cp.ID_typecast
                        and expression.type().id() == cp.ID_empty
                    ):
                        (expression,) = expression.operands()
                    low.convert(st, expression)
                elif statement not in (cp.ID_input, cp.ID_output):
                    raise UnsupportedGoto(f"OTHER {statement}")
            case cp.DECL:
                st.decl(ins.decl_symbol().identifier())
            case cp.DEAD:
                st.dead(ins.dead_symbol().identifier())
            case cp.ASSIGN:
                rhs = low.convert_rhs(st, ins.assign_rhs())
                low.assign(st, ins.assign_lhs(), rhs)
            case cp.SET_RETURN_VALUE:
                st.return_value = low.convert(st, ins.return_value())
            case cp.ASSERT:
                event_id = len(self.properties) + 1
                property = self.instruction(ins)
                self.properties[event_id] = info.fn.properties[event_id] = property
                guard = low.convert(st, ins.condition())
                st.checks.append((smt.simplify(guard), event_id))
            case cp.ASSUME:
                guard = low.convert(st, ins.condition())
                return [
                    st.edge(after, event, succ.location_number, guard)
                    for succ in info.body.get_successors(ins)
                ]
            case cp.GOTO:
                guard = low.convert(st, ins.condition())
                if len(ins.targets) != 1:
                    raise UnsupportedGoto("GOTO must have one taken target")
                taken = st.edge(after, event, ins.targets[0].location_number, guard)
                return [
                    taken,
                    *(
                        st.edge(after, event, succ.location_number, smt.Not(guard))
                        for succ in info.body.get_successors(ins)[1:]
                    ),
                ]
            case cp.FUNCTION_CALL:
                return self.call(st, ins, event, after)
            case cp.END_FUNCTION:
                return self.end_function(st, event, after)
            case _:
                raise UnsupportedGoto(f"instruction {ins.type()}")
        return None

    def call(
        self,
        st: _SymexState,
        ins: cp.instructiont,
        event: smt.ArithRef,
        after: StateRef,
    ) -> list[smt.BoolRef]:
        """Push the caller and enter the callee; ``__CPROVER_deallocate`` frees."""
        low = self.low
        name = self.cp.to_symbol_expr(ins.call_function()).identifier()
        args = [low.convert(st, arg) for arg in ins.call_arguments()]
        if name == "__CPROVER_deallocate":
            # As in goto-symex: mark the object dead and nondeterministically
            # record it in __CPROVER_deallocated for goto_check_c's checks.
            obj = low.pointer_object(args[0])
            st.memory["live"] = smt.Store(st.memory["live"], obj, False)
            n = "__CPROVER_deallocated"
            if n in st.globals:
                st.globals[n] = smt.If(
                    st.nondet(smt.BoolSort(), "record_free"), args[0], st.globals[n]
                )
            return [st.edge(after, event, self.successor(st.info, ins))]
        callee = self.functions[name].fn
        if len(args) != len(callee.parameters):
            raise UnsupportedGoto("variadic or mismatched call arguments")
        # The caller is saved at the call block's PC; END_FUNCTION resumes it.
        saved = st.frame_at(self.call_block_pc(st.info, ins))
        stack = smt.Concat(st.call_stack, smt.Unit(saved))
        return [
            smt.And(
                event == st.event(),
                after == st.state_term(callee._entry_frame(args), call_stack=stack),
            )
        ]

    def end_function(
        self, st: _SymexState, event: smt.ArithRef, after: StateRef
    ) -> list[smt.BoolRef]:
        """Return to the top-level caller, or pop and resume a saved call site."""
        for n in st.info.address_taken:
            st.dead(n)
        depth = smt.Length(st.call_stack)
        edges = [st.edge(after, event, RETURNED_PC, depth == 0)]
        saved = st.call_stack[depth - 1]
        for caller, ins in self.call_sites.get(st.info.fn.name, ()):
            f = caller.fn
            call_pc = self.call_block_pc(caller, ins)
            resume = _SymexState(self, caller, st.before, frame=saved)
            resume.world_base = st.world_base
            resume.memory = st.memory.copy()
            resume.globals = st.globals.copy()
            resume.call_stack = smt.SubSeq(st.call_stack, 0, depth - 1)
            resume.nondets = st.nondets
            resume.checks = st.checks
            if ins.call_lhs().is_not_nil():
                if st.return_value is None:
                    raise UnsupportedGoto("void call with a result destination")
                self.low.assign(resume, ins.call_lhs(), st.return_value)
            guard = smt.And(depth > 0, f.recognizer(saved), f.pc(saved) == call_pc)
            edges.append(resume.edge(after, event, self.successor(caller, ins), guard))
        return edges

    @staticmethod
    def call_block_pc(info: _FunctionInfo, ins: cp.instructiont) -> int:
        """The PC of the block that ends with the call ``ins``."""
        n = ins.location_number
        return next(
            bb[0].location_number
            for bb in info.basic_blocks
            if bb[-1].location_number == n
        )


class _SymexState:
    """Symbolic state while lowering one basic block (cf. ``goto_symex_statet``).

    ``values`` holds register locals, ``addresses`` the memory addresses of
    address-taken locals, ``memory`` and ``globals`` the world fields.
    ``nondets`` are existentially bound in the block definition.
    """

    def __init__(
        self,
        ctx: _Reflector,
        info: _FunctionInfo,
        before: StateRef,
        *,
        frame: FrameRef | None = None,
    ) -> None:
        self.ctx, self.info, self.before = ctx, info, before
        self.original = ctx.State.frame(before) if frame is None else frame
        self.call_stack = ctx.State.call_stack(before)
        fn = info.fn
        self.values = {n: acc(self.original) for n, acc in fn.locals.items()}
        self.addresses = {
            n: acc(self.original) for n, acc in info.address_taken.items()
        }
        self.return_value = (
            fn.return_value(self.original) if fn.return_value is not None else None
        )
        self.rebase(ctx.State.world(before))
        self.nondets: list[smt.ExprRef] = []
        # (guard, assertions so far) for each allocation
        self.capacity_guards: list[
            tuple[smt.BoolRef, list[tuple[smt.BoolRef, int]]]
        ] = []
        self.checks: list[tuple[smt.BoolRef, int]] = []  # (guard, event) per assertion

    def event(self) -> smt.ArithRef:
        """0, or the event of the first assertion so far that fails."""
        return _first_failure(self.checks, smt.IntVal(0))

    def nondet(self, sort: smt.SortRef, name: str) -> smt.ExprRef:
        """A fresh value, existentially bound in the block definition."""
        v = smt.FreshConst(sort, prefix=name)
        self.nondets.append(v)
        return v

    def decl(self, n: str, value: smt.ExprRef | None = None) -> None:
        """Start local ``n``: allocate it if address-taken, else bind ``value`` or a nondet."""
        low, typ = self.ctx.low, self.info.variables[n]
        if n in self.addresses:
            self.addresses[n] = low.allocate(self, low.nbytes(typ), dynamic=False)
            if value is not None:
                low.store(self, self.addresses[n], value, typ)
        else:
            self.values[n] = (
                self.nondet(low.sort(typ), _name(n)) if value is None else value
            )

    def dead(self, n: str) -> None:
        """End local ``n``'s lifetime, killing its object if it has one."""
        if n in self.addresses:
            p = self.addresses[n]
            obj = self.ctx.low.pointer_object(p)
            live = self.memory["live"]
            self.memory["live"] = smt.If(p == 0, live, smt.Store(live, obj, False))
            self.addresses[n] = smt.BitVecVal(0, self.ctx.pointer_bits)

    def frame_at(self, pc: int) -> FrameRef:
        """The current frame, at ``pc``."""
        fn = self.info.fn
        fields = [(fn.pc, smt.IntVal(pc))]
        fields.extend(
            (
                accessor,
                self.addresses[n]
                if n in self.addresses and n not in fn.parameters
                else self.values[n],
            )
            for n, accessor in fn.locals.items()
        )
        fields.extend(
            (fn.addresses[n], self.addresses[n])
            for n in fn.parameters
            if n in self.addresses
        )
        if fn.return_value is not None:
            assert self.return_value is not None
            fields.append((fn.return_value, self.return_value))
        # The block or return edge guards the original frame's constructor.
        return _update_fields(self.original, fields)

    def rebase(self, world: WorldRef) -> None:
        """Continue from ``world``, with no field changed yet."""
        ctx = self.ctx
        self.world_base = world
        self.memory = {n: acc(world) for n, acc in ctx.memory_fields.items()}
        self.globals = {n: acc(world) for n, acc in ctx.global_fields.items()}

    def world(self) -> WorldRef:
        """The current world: the base with the changed fields updated."""
        ctx = self.ctx
        return _update_fields(
            self.world_base,
            (
                *((acc, self.memory[n]) for n, acc in ctx.memory_fields.items()),
                *((acc, self.globals[n]) for n, acc in ctx.global_fields.items()),
            ),
        )

    def state_term(
        self,
        frame: FrameRef,
        *,
        call_stack: smt.SeqRef | None = None,
        world: WorldRef | None = None,
    ) -> StateRef:
        """The state with ``frame``, and the current call stack and world by default."""
        state = self.ctx.State
        if world is None:
            world = self.world()
        fields = [
            (state.frame, frame),
            (state.call_stack, self.call_stack if call_stack is None else call_stack),
            (state.world, world),
        ]
        return _update_fields(self.before, fields)

    def edge(
        self,
        after: StateRef,
        event: smt.ArithRef,
        pc: int,
        guard: smt.ExprRef | bool = True,
    ) -> smt.BoolRef:
        """Under ``guard``, step to ``pc`` with the current event and state."""
        moves = [event == self.event(), after == self.state_term(self.frame_at(pc))]
        if guard is True or smt.is_true(guard):
            return smt.And(*moves)
        return smt.And(guard, *moves)
