"""Reflect typed CBMC GOTO into ordinary Knuckledragger definitions.

Install the optional ``cbmcpy`` bindings (distribution ``kdrag-cbmc``).
Prepare and instrument the model with CBMC before calling :func:`reflect`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from itertools import count
import re
from typing import TYPE_CHECKING

import kdrag as kd
from kdrag import smt

if TYPE_CHECKING:
    import cbmcpy as cp  # ty: ignore

RETURNED_PC = -1
"""PC of a frame whose function has executed ``END_FUNCTION``."""
STOPPED_PC = -2
"""PC of a frame stopped by exhausted object IDs (event ``-1``)."""


@dataclass(frozen=True)
class Instruction:
    """A reflected GOTO instruction (``goto_programt::instructiont``)."""

    function: str
    location_number: int
    type: str
    text: str
    file: str
    line: int | None
    working_directory: str
    property_id: str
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

    def _entry_frame(self, arguments):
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
    blocks: dict[int, Block]
    properties: dict[int, Instruction]
    State: smt.DatatypeSortRef
    Frame: smt.DatatypeSortRef
    World: smt.DatatypeSortRef
    zero_world: smt.ExprRef
    globals: dict[str, smt.FuncDeclRef]
    static_addresses: dict[str, smt.ExprRef]
    pointer_bits: int
    object_bits: int
    step: smt.FuncDeclRef
    trace: smt.FuncDeclRef
    reach: smt.FuncDeclRef
    no_fail: smt.FuncDeclRef
    within_capacity: smt.FuncDeclRef
    memory_ops: dict[str, smt.FuncDeclRef] = field(default_factory=dict)
    alloc: smt.FuncDeclRef | None = None

    def pointer_object(self, pointer):
        """``__CPROVER_POINTER_OBJECT``: the high ``object_bits`` of a pointer."""
        return _pointer_object(pointer, self.object_bits)

    def pointer_offset(self, pointer):
        """``__CPROVER_POINTER_OFFSET``: the remaining low bits of a pointer."""
        return _pointer_offset(pointer, self.object_bits)

    def in_bounds(self, world, pointer, size) -> smt.BoolRef:
        """The bytes lie in a live object, within its ``object_size``."""
        live, size_of = self.World.live(world), self.World.object_size(world)
        return _r_ok(live, size_of, pointer, size, self.object_bits)

    def entry(self, function: str, *arguments, world=None) -> smt.ExprRef:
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

    def returned(self, function: str, state: smt.ExprRef) -> smt.BoolRef:
        """The active frame of ``function`` has executed ``END_FUNCTION``."""
        f = self.functions[function]
        frame = self.State.frame(state)
        return smt.And(f.recognizer(frame), f.pc(frame) == RETURNED_PC)

    def valid_nf(
        self,
        function: str,
        *arguments,
        world=None,
        requires: smt.BoolRef | bool = True,
        ensures: Callable[[smt.ExprRef | None, smt.ExprRef], smt.BoolRef | bool] = (
            lambda return_value, world: True
        ),
    ) -> smt.BoolRef:
        """Partial correctness without failure for a direct call (AutoCorres ``validNF``).

        Under ``requires``, no reachable step fails a property, and every
        top-level return satisfies ``ensures(return_value, final_world)``
        (``None`` for void). Running out of object IDs stops execution
        without failing, as in CBMC, where it is a tool limit; see
        ``within_capacity``. Quantify symbolic inputs outside this call.

        For a function checked with CBMC's ``code_contractst`` the C
        contract is already in the program as assumptions and assertions,
        so ``valid_nf(name, *args, world=world)`` states it.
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


def _pointer_object(pointer, object_bits):
    width = pointer.size()
    return smt.Extract(width - 1, width - object_bits, pointer)


def _pointer_offset(pointer, object_bits):
    return smt.Extract(pointer.size() - object_bits - 1, 0, pointer)


def _r_ok(live, object_size, pointer, size, object_bits):
    obj, offset = (
        _pointer_object(pointer, object_bits),
        _pointer_offset(pointer, object_bits),
    )
    w = pointer.size() + 1
    return smt.And(
        smt.UGT(obj, 1),
        live[obj],
        offset >= 0,
        smt.ULE(_resize(offset, w) + _resize(size, w), _resize(object_size[obj], w)),
    )


def _and(*xs):
    """And, without ``True`` conjuncts or a wrapper around a single one."""
    xs = [x for x in xs if not (x is True or smt.is_true(x))]
    return xs[0] if len(xs) == 1 else smt.And(*xs)


def _or(*xs):
    return xs[0] if len(xs) == 1 else smt.Or(*xs)


def _first_failure(checks, otherwise):
    """The event of the first failing check, or ``otherwise`` if all hold.

    ``checks`` lists ``(guard, event)`` in execution order. The result is a
    linear ``If`` chain, so its size grows with the number of checks.
    """
    event = otherwise
    for guard, label in reversed(checks):
        event = smt.If(guard, event, label)
    return event


def _zero(sort):
    if sort == smt.BoolSort():
        return smt.BoolVal(False)
    if sort == smt.IntSort():
        return smt.IntVal(0)
    if isinstance(sort, smt.BitVecSortRef):
        return smt.BitVecVal(0, sort.size())
    if isinstance(sort, smt.ArraySortRef):
        return smt.K(sort.domain(), _zero(sort.range()))
    raise UnsupportedGoto(f"no initial term for {sort}")


def _resize(value, width, signed=False):
    extra = width - value.size()
    if extra < 0:
        return smt.Extract(width - 1, 0, value)
    if extra:
        return (smt.SignExt if signed else smt.ZeroExt)(extra, value)
    return value


def _join(parts):
    return parts[0] if len(parts) == 1 else smt.Concat(*parts)


def _name(text):
    return re.sub(r"[^a-zA-Z0-9_]", "_", text)


def _update_fields(original, fields):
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
    import cbmcpy as cp  # ty: ignore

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
    fn: Function
    body: object
    basic_blocks: list
    variables: dict
    address_taken: dict
    return_type: object


class _Reflector:
    def __init__(self, cp, model, entries, prefix, object_bits):
        from ._lower import Lowering

        self.cp, self.prefix = cp, prefix
        self.symbols = model.symbol_table
        self.ns = cp.namespacet(self.symbols)
        self.low = Lowering(self)
        self.functions: dict[str, _FunctionInfo] = {}
        self.properties = {}
        self.call_sites = {}
        self.address_taken = set()
        self.global_types = {}
        self.memory_ops = {}
        self.alloc = None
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

    def arch(self, field):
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

    def instruction(self, function, ins):
        s = ins.source_location()
        line = s.get_line()
        return Instruction(
            function,
            ins.location_number,
            ins.to_string(),
            str(ins).strip(),
            s.get_file(),
            int(line) if line.isdecimal() else None,
            s.get(self.cp.ID_working_directory),
            s.get_property_id(),
            s.get_comment(),
        )

    def error(self, function, ins, error):
        i = self.instruction(function, ins)
        return UnsupportedGoto(
            f"{function}, GOTO {i.location_number} ({i.file}:{i.line}): {error}"
        )

    def collect(self, name, bodies):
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

    def collect_expr(self, expr, variables):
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

    def define(self, name, args, body):
        return kd.kernel.define_simple(f"{self.prefix}.{name}", args, body)

    def setup_sorts(self):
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
                if n in self.address_taken:
                    info.address_taken[n] = None
                sort = (
                    self.ptr
                    if n in info.address_taken and n not in fn.parameters
                    else low.sort(typ)
                )
                local = _name(n.rsplit("::", 1)[-1])
                fields.append((f"{tag}.v{len(fields)}.{local}", sort))
            for n in fn.parameters:
                if n in info.address_taken:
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
            for n in info.address_taken:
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
        self.static = {}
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

    def build(self):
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
        within_capacity = self.define(
            "within_capacity",
            [s],
            smt.Not(smt.Exists([t, u], smt.And(reach(s, t), step(t, -1, u)))),
        )
        functions = {n: info.fn for n, info in self.functions.items()}
        return Program(
            functions,
            {b.pc: b for f in functions.values() for b in f.blocks.values()},
            self.properties,
            self.State,
            self.Frame,
            self.World,
            self.zero_world,
            self.global_fields,
            self.static,
            self.pointer_bits,
            self.object_bits,
            step,
            trace,
            reach,
            no_fail,
            within_capacity,
            self.memory_ops,
            self.alloc,
        )

    def block(self, info, pc, bb, s, e, t, st, edges):
        guards = [g for g, _ in st.capacity_guards]
        body = _and(*guards, _or(*edges))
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
        instructions = tuple(self.instruction(fn.name, ins) for ins in bb)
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

    def successor(self, info, ins):
        successors = info.body.get_successors(ins)
        if len(successors) != 1:
            raise UnsupportedGoto(
                f"expected one successor at GOTO {ins.location_number}"
            )
        return successors[0].location_number

    def lower_instruction(self, st, ins, event, after):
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
                property = self.instruction(info.fn.name, ins)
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

    def call(self, st, ins, event, after):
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

    def end_function(self, st, event, after):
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
    def call_block_pc(info, ins):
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

    def __init__(self, ctx, info, before, *, frame=None):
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
        self.nondets = []
        self.capacity_guards = []  # (guard, event so far)
        self.checks = []  # (guard, event) for each assertion so far

    def event(self):
        """0, or the event of the first assertion so far that fails."""
        return _first_failure(self.checks, smt.IntVal(0))

    def nondet(self, sort, name):
        v = smt.FreshConst(sort, prefix=name)
        self.nondets.append(v)
        return v

    def decl(self, n, value=None):
        low, typ = self.ctx.low, self.info.variables[n]
        if n in self.addresses:
            self.addresses[n] = low.allocate(self, low.nbytes(typ), dynamic=False)
            if value is not None:
                low.store(self, self.addresses[n], value, typ)
        else:
            self.values[n] = (
                self.nondet(low.sort(typ), _name(n)) if value is None else value
            )

    def dead(self, n):
        if n in self.addresses:
            p = self.addresses[n]
            obj = self.ctx.low.pointer_object(p)
            live = self.memory["live"]
            self.memory["live"] = smt.If(p == 0, live, smt.Store(live, obj, False))
            self.addresses[n] = smt.BitVecVal(0, self.ctx.pointer_bits)

    def frame_at(self, pc):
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
            fields.append((fn.return_value, self.return_value))
        # The block or return edge guards the original frame's constructor.
        return _update_fields(self.original, fields)

    def rebase(self, world):
        """Continue from ``world``, with no field changed yet."""
        ctx = self.ctx
        self.world_base = world
        self.memory = {n: acc(world) for n, acc in ctx.memory_fields.items()}
        self.globals = {n: acc(world) for n, acc in ctx.global_fields.items()}

    def world(self):
        """The current world: the base with the changed fields updated."""
        ctx = self.ctx
        return _update_fields(
            self.world_base,
            (
                *((acc, self.memory[n]) for n, acc in ctx.memory_fields.items()),
                *((acc, self.globals[n]) for n, acc in ctx.global_fields.items()),
            ),
        )

    def state_term(self, frame, *, call_stack=None, world=None):
        state = self.ctx.State
        if world is None:
            world = self.world()
        fields = [
            (state.frame, frame),
            (state.call_stack, self.call_stack if call_stack is None else call_stack),
            (state.world, world),
        ]
        return _update_fields(self.before, fields)

    def edge(self, after, event, pc, guard=True):
        return _and(
            guard, event == self.event(), after == self.state_term(self.frame_at(pc))
        )
