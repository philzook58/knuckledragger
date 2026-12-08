"""Reflect typed CBMC GOTO into ordinary Knuckledragger definitions.

Install the optional ``cbmcpy`` bindings (distribution ``kdrag-cbmc``).
Prepare and instrument the model with CBMC before calling :func:`reflect`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from itertools import count
from pathlib import Path
import re
from typing import TYPE_CHECKING

import kdrag as kd
from kdrag import smt

if TYPE_CHECKING:
    import cbmcpy as cp  # ty: ignore


@dataclass(frozen=True)
class Site:
    """Original location of a reflected GOTO instruction."""

    function: str
    location: int
    file: str
    line: str
    kind: str
    instruction: str
    property_id: str
    comment: str
    working_directory: str = ""


class UnsupportedGoto(NotImplementedError):
    """The model uses an operation outside the reflected GOTO fragment."""


@dataclass(frozen=True)
class Block:
    pc: int
    name: str
    sites: tuple[Site, ...]
    relation: smt.FuncDeclRef
    successor_pcs: tuple[int, ...]
    callee: str | None = None


@dataclass
class CFunction:
    name: str
    parameters: tuple[str, ...]
    entry_pc: int
    loop_heads: tuple[int, ...]
    blocks: dict[int, Block] = field(default_factory=dict)
    assertions: dict[int, Site] = field(default_factory=dict)
    locals: dict[str, smt.FuncDeclRef] = field(default_factory=dict)
    addresses: dict[str, smt.FuncDeclRef] = field(default_factory=dict)
    pc: smt.FuncDeclRef = field(init=False, repr=False)
    result: smt.FuncDeclRef | None = None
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
        """Show the function or a selected PC, with optional equations and raw GOTO."""
        blocks = {block.pc: block for block in self.blocks.values()}
        checks = {
            site.location: (event, site) for event, site in self.assertions.items()
        }
        sources: dict[Path, list[str]] = {}
        sections = [f"{self.name} (entry PC {self.entry_pc})"]
        for block in blocks.values() if pc is None else (blocks[pc],):
            header = f"PC {block.pc}  {block.name}"
            if block.callee is not None:
                header += f"\nCalls {block.callee}"
            if block.successor_pcs:
                successors = ", ".join(
                    f"PC {target} {blocks[target].name}"
                    for target in block.successor_pcs
                )
                edge = "Resumes at" if block.callee is not None else "CFG successors"
                header += f"\n{edge}: {successors}"
            source = []
            seen = set()
            for site in block.sites:
                if (
                    not site.file
                    or site.file.startswith("<")
                    or not site.line.isdecimal()
                ):
                    continue
                path = Path(site.working_directory) / site.file
                line = int(site.line)
                if (path, line) in seen:
                    continue
                seen.add((path, line))
                if path not in sources:
                    try:
                        sources[path] = path.read_text(
                            encoding="utf-8", errors="replace"
                        ).splitlines()
                    except OSError:
                        sources[path] = []
                location = f"{site.file}:{line}"
                if 0 < line <= len(sources[path]):
                    location += f"  {sources[path][line - 1].strip()}"
                source.append(location)
            goto = [site.instruction for site in block.sites] if show_goto else []
            notes = []
            for site in block.sites:
                if site.location in checks:
                    event, check = checks[site.location]
                    note = check.comment or check.property_id or "assertion"
                    notes.append(f"Check (failure event {event}): {note}")
            equation = (
                [kd.pretty_expr(smt.simplify(block.relation.defn.thm), width=width)]
                if show_equations
                else []
            )
            sections.append("\n".join((header, *source, *notes, *goto, *equation)))
        return "\n\n".join(sections)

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
    functions: dict[str, CFunction]
    assertions: dict[int, Site]
    State: smt.DatatypeSortRef
    Frame: smt.DatatypeSortRef
    World: smt.DatatypeSortRef
    empty_world: smt.ExprRef
    globals: dict[str, smt.FuncDeclRef]
    static_addresses: dict[str, smt.ExprRef]
    pointer_bits: int
    object_bits: int
    step: smt.FuncDeclRef
    trace: smt.FuncDeclRef
    reach: smt.FuncDeclRef
    no_bad: smt.FuncDeclRef
    within_capacity: smt.FuncDeclRef

    @property
    def blocks_by_pc(self) -> dict[int, Block]:
        """Look up an executable block from a generated machine PC."""
        return {
            block.pc: block
            for f in self.functions.values()
            for block in f.blocks.values()
        }

    def entry(self, function: str, *arguments, world=None) -> smt.ExprRef:
        """Construct a direct entry. Pass the initialized world for a C call.

        The empty world is the input to ``__CPROVER__start`` or
        ``__CPROVER_initialize``. Direct calls with a supplied world share it.
        """
        f = self.functions[function]
        if len(arguments) != len(f.parameters):
            raise TypeError(f"{function} expects {len(f.parameters)} arguments")
        frame = f._entry_frame(arguments)
        if world is None:
            world = self.empty_world
        return self.State.mk(frame, smt.Empty(smt.SeqSort(self.Frame)), world)

    def returned(self, function: str, state: smt.ExprRef) -> smt.BoolRef:
        """Recognize normal completion of a top-level invocation."""
        f = self.functions[function]
        frame = self.State.active(state)
        return smt.And(f.recognizer(frame), f.pc(frame) == 0)

    def safe_call(
        self,
        function: str,
        *arguments,
        world=None,
        requires: smt.BoolRef | bool = True,
        on_return: Callable[[smt.ExprRef | None, smt.ExprRef], smt.BoolRef | bool],
    ) -> smt.BoolRef:
        """Build a safety and normal-return specification for a direct call.

        Under ``requires``, no reachable step fails an assertion or exhausts
        object capacity. Every normal return satisfies
        ``on_return(result, final_world)``, with ``None`` for a void result.
        The formula makes no termination claim. Quantify symbolic inputs
        outside this call. World initialization is the same as for ``entry``.
        """
        initial = self.entry(function, *arguments, world=world)
        final = smt.FreshConst(self.State, prefix="final")
        result = self.functions[function].result
        value = None if result is None else result(self.State.active(final))
        normal_return = smt.And(
            self.reach(initial, final),
            self.returned(function, final),
            smt.Length(self.State.callers(final)) == 0,
        )
        return smt.Implies(
            requires,
            smt.And(
                self.no_bad(initial),
                self.within_capacity(initial),
                smt.ForAll(
                    [final],
                    smt.Implies(
                        normal_return, on_return(value, self.State.world(final))
                    ),
                ),
            ),
        )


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


def _suspended_pc(call_pc: int) -> int:
    return -call_pc - 1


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

    Use the same ``object_bits`` as CBMC. The first memory model supports
    little-endian targets. Object identities are allocated monotonically. A
    capacity stop is observable through ``within_capacity`` independently of
    the original assertions in ``no_bad``.
    """
    import cbmcpy as cp  # ty: ignore

    return _Reflector(
        cp, model, entries, f"{namespace}.{next(_namespaces)}", object_bits
    ).build()


@dataclass
class _Function:
    public: CFunction
    body: object
    chunks: list
    slots: dict
    spills: dict
    result_sort: object


class _Reflector:
    def __init__(self, cp, model, entries, name, object_bits):
        from ._lower import Lowering

        self.cp, self.prefix = cp, name
        self.symbols = model.symbol_table
        self.ns = cp.namespacet(self.symbols)
        self.low = Lowering(self)
        self.functions = {}
        self.assertions = {}
        self.callers = {}
        self.address_taken = set()
        self.global_types = {}
        self.pcs = {}
        self.next_pc = count(1)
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

    def site(self, function, instruction):
        s = instruction.source_location()
        return Site(
            function,
            instruction.location_number,
            s.get_file(),
            s.get_line(),
            instruction.to_string(),
            str(instruction).strip(),
            s.get_property_id(),
            s.get_comment(),
            s.get(self.cp.ID_working_directory),
        )

    def error(self, function, instruction, error):
        s = self.site(function, instruction)
        return UnsupportedGoto(
            f"{s.function}, GOTO {s.location} ({s.file}:{s.line}): {error}"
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
        terminators = {cp.ASSERT, cp.ASSUME, cp.GOTO, cp.FUNCTION_CALL, cp.END_FUNCTION}
        chunks = []
        previous = None
        for ins in instrs:
            if (
                previous is None
                or ins.is_target()
                or ins.type() in terminators
                or previous.type() in terminators
            ):
                chunks.append([])
                self.pcs[ins] = next(self.next_pc)
            chunks[-1].append(ins)
            previous = ins
        variables = {p: self.symbols[p].type for p in params}
        fn = CFunction(
            name,
            params,
            self.pcs[instrs[0]],
            tuple(i.location_number for i in cp.natural_loops(f.body)),
        )
        ret = cp.to_code_type(self.symbols[name].type).return_type()
        info = _Function(
            fn, f.body, chunks, variables, {}, None if ret.id() == cp.ID_empty else ret
        )
        try:
            for typ in variables.values():
                self.low.sort(typ)
            if info.result_sort is not None:
                self.low.sort(info.result_sort)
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
                        self.callers.setdefault(callee, []).append((info, ins))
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
        low = self.low
        frame = smt.Datatype(f"{self.prefix}.Frame")
        for idx, info in enumerate(self.functions.values()):
            fn = info.public
            tag = f"{self.prefix}.f{idx}.{_name(fn.name)}"
            fields = [(f"{tag}.pc", smt.IntSort())]
            for n, typ in info.slots.items():
                if n in self.address_taken:
                    info.spills[n] = self.ptr
                sort = (
                    self.ptr
                    if n in info.spills and n not in fn.parameters
                    else low.sort(typ)
                )
                local = _name(n.rsplit("::", 1)[-1])
                fields.append((f"{tag}.v{len(fields)}.{local}", sort))
            for n in fn.parameters:
                if n in info.spills:
                    fields.append((f"{tag}.v{len(fields)}.address", self.ptr))
            if info.result_sort is not None:
                fields.append((f"{tag}.result", low.sort(info.result_sort)))
            frame.declare(tag, *fields)
        self.Frame = frame.create()
        for idx, info in enumerate(self.functions.values()):
            fn = info.public
            fn.constructor, fn.recognizer = (
                self.Frame.constructor(idx),
                self.Frame.recognizer(idx),
            )
            fn.pc = self.Frame.accessor(idx, 0)
            for j, n in enumerate(info.slots, 1):
                fn.locals[n] = self.Frame.accessor(idx, j)
            j = 1 + len(info.slots)
            for n in info.spills:
                info.spills[n] = (
                    self.Frame.accessor(idx, j) if n in fn.parameters else fn.locals[n]
                )
                j += n in fn.parameters
            fn.addresses.update(info.spills)
            if info.result_sort is not None:
                fn.result = self.Frame.accessor(idx, j)
            if fn.result is not None or any(n in info.spills for n in fn.parameters):
                fn.entry_pc = next(self.next_pc)
        self.static = {}
        for n in sorted(self.address_taken & self.global_types.keys()):
            obj = len(self.static) + 2
            if obj >= 1 << self.object_bits:
                raise UnsupportedGoto("static objects exceed object ID capacity")
            self.static[n] = smt.BitVecVal(obj << self.offset_bits, self.pointer_bits)
        fields = [
            ("bytes", smt.ArraySort(self.ptr, smt.BitVecSort(8))),
            ("size", smt.ArraySort(self.obj, self.ptr)),
            ("live", smt.ArraySort(self.obj, smt.BoolSort())),
            ("dynamic", smt.ArraySort(self.obj, smt.BoolSort())),
            ("next_object", smt.IntSort()),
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
        self.world_fields = {
            k: self.World.accessor(0, i) for i, (k, _) in enumerate(fields[:5])
        }
        self.global_fields = {
            n: self.World.accessor(0, i + 5) for i, n in enumerate(global_names)
        }
        values = {name: _zero(acc.range()) for name, acc in self.world_fields.items()}
        values["next_object"] = smt.IntVal(len(self.static) + 2)
        for n, p in self.static.items():
            obj = low.object_of(p)
            values["live"] = smt.Store(values["live"], obj, True)
            values["size"] = smt.Store(
                values["size"], obj, low.nbytes(self.global_types[n])
            )
        self.empty_world = self.World.mk(
            *values.values(), *(_zero(a.range()) for a in self.global_fields.values())
        )
        self.stack_sort = smt.SeqSort(self.Frame)
        self.State = kd.Struct(
            f"{self.prefix}.State",
            ("active", self.Frame),
            ("callers", self.stack_sort),
            ("world", self.World),
        )

    def build(self):
        self.setup_sorts()
        s, t = smt.Consts("before after", self.State)
        e = smt.Int("event")
        relations = []
        for info in self.functions.values():
            fn = info.public
            body_pc = self.pcs[info.chunks[0][0]]
            if body_pc != fn.entry_pc:
                terms = _Terms(self, info, s)
                for n in fn.parameters:
                    if n in info.spills:
                        terms.declare(n, terms.values[n])
                if fn.result is not None:
                    terms.result = terms.choose(fn.result.range(), "initial_result")
                relations.append(
                    self.block(
                        info,
                        fn.entry_pc,
                        (),
                        s,
                        e,
                        t,
                        terms,
                        [terms.edge(t, e, body_pc)],
                    )
                )
            for chunk in info.chunks:
                pc = self.pcs[chunk[0]]
                terms = _Terms(self, info, s)
                for ins in chunk:
                    try:
                        edges = self.lower_instruction(terms, ins, e, t)
                    except UnsupportedGoto as exc:
                        raise self.error(fn.name, ins, exc) from exc
                if edges is None:
                    edges = [terms.edge(t, e, self.successor(info, chunk[-1]))]
                relations.append(self.block(info, pc, chunk, s, e, t, terms, edges))
        step = self.define(
            "step", [s, e, t], smt.Or(*(rel(s, e, t) for rel in relations))
        )
        trace_sort = smt.SeqSort(self.State)
        tr, i = smt.Const("states", trace_sort), smt.Int("i")
        length = smt.Length(tr)
        traces = self.define(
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
            smt.Exists([tr], smt.And(traces(tr), tr[0] == s, tr[length - 1] == t)),
        )
        u = smt.Const("successor", self.State)
        no_bad = self.define(
            "no_bad",
            [s],
            smt.Not(smt.Exists([t, e, u], smt.And(reach(s, t), e > 0, step(t, e, u)))),
        )
        capacity = self.define(
            "within_capacity",
            [s],
            smt.Not(smt.Exists([t, u], smt.And(reach(s, t), step(t, -1, u)))),
        )
        return Program(
            {n: info.public for n, info in self.functions.items()},
            self.assertions,
            self.State,
            self.Frame,
            self.World,
            self.empty_world,
            self.global_fields,
            self.static,
            self.pointer_bits,
            self.object_bits,
            step,
            traces,
            reach,
            no_bad,
            capacity,
        )

    def block(self, info, pc, chunk, s, e, t, terms, edges):
        body = smt.And(*terms.limits, smt.Or(*edges))
        if terms.limits:
            stopped = terms.state_term(terms.frame_at(-1), world=self.State.world(s))
            body = smt.Or(
                body, smt.And(smt.Not(smt.And(*terms.limits)), e == -1, t == stopped)
            )
        body = smt.Exists(terms.choices, body) if terms.choices else body
        fn = info.public
        sites = tuple(self.site(fn.name, ins) for ins in chunk)
        successors = (self.pcs[info.chunks[0][0]],)
        label = "entry_setup"
        callee = None
        if chunk:
            first = chunk[0]
            site = sites[0]
            successors = tuple(
                self.pcs[ins] for ins in info.body.get_successors(chunk[-1])
            )
            if chunk[-1].is_function_call():
                callee = self.cp.to_symbol_expr(chunk[-1].call_function()).identifier()
            source_labels = [
                name for name in first.labels if not name.startswith("__CPROVER")
            ]
            if source_labels:
                label = _name(source_labels[0])
            elif site.location in fn.loop_heads:
                label = "loop_head"
            elif first.is_goto() and first.is_backwards_goto():
                label = "loop_back"
            elif first.is_end_function():
                label = "return"
            else:
                label = site.kind.lower()
            label += (
                f"_l{site.line}" if site.line.isdecimal() else f"_goto{site.location}"
            )
        name = f"{_name(fn.name)}.{label}"
        if any(b.name == name for b in fn.blocks.values()):
            name += f"_goto{sites[0].location}"
        active = self.State.active(s)
        result = self.define(
            name,
            [s, e, t],
            smt.And(fn.recognizer(active), fn.pc(active) == pc, body),
        )
        fn.blocks[sites[0].location if sites else -1] = Block(
            pc, name, sites, result, successors, callee
        )
        return result

    def successor(self, info, ins):
        successors = info.body.get_successors(ins)
        if len(successors) != 1:
            raise UnsupportedGoto(
                f"expected one successor at GOTO {ins.location_number}"
            )
        return self.pcs[successors[0]]

    def lower_instruction(self, terms, ins, event, after):
        cp, low, info = self.cp, self.low, terms.info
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
                    low.eval(terms, expression)
                elif statement not in (cp.ID_input, cp.ID_output):
                    raise UnsupportedGoto(f"OTHER {statement}")
            case cp.DECL:
                terms.declare(ins.decl_symbol().identifier())
            case cp.DEAD:
                terms.kill(ins.dead_symbol().identifier())
            case cp.ASSIGN:
                rhs = ins.assign_rhs()
                low.assign(terms, ins.assign_lhs(), low.assignment_value(terms, rhs))
            case cp.SET_RETURN_VALUE:
                terms.result = low.eval(terms, ins.return_value())
            case cp.ASSERT:
                label = len(self.assertions) + 1
                site = self.site(info.public.name, ins)
                self.assertions[label] = info.public.assertions[label] = site
                guard = low.eval(terms, ins.condition())
                return [
                    terms.edge(
                        after,
                        event,
                        self.successor(info, ins),
                        label=smt.If(guard, 0, label),
                    )
                ]
            case cp.ASSUME:
                guard = low.eval(terms, ins.condition())
                successors = info.body.get_successors(ins)
                return [
                    terms.edge(after, event, self.pcs[succ], guard)
                    for succ in successors
                ]
            case cp.GOTO:
                guard = low.eval(terms, ins.condition())
                targets = ins.targets
                if len(targets) != 1:
                    raise UnsupportedGoto("GOTO must have one taken target")
                target = terms.edge(after, event, self.pcs[targets[0]], guard)
                fallthrough = info.body.get_successors(ins)[1:]
                return [
                    target,
                    *(
                        terms.edge(after, event, self.pcs[succ], smt.Not(guard))
                        for succ in fallthrough
                    ),
                ]
            case cp.FUNCTION_CALL:
                return self.call(terms, ins, event, after)
            case cp.END_FUNCTION:
                return self.return_(terms, event, after)
            case _:
                raise UnsupportedGoto(f"instruction {ins.type()}")
        return None

    def call(self, terms, ins, event, after):
        low = self.low
        name = self.cp.to_symbol_expr(ins.call_function()).identifier()
        args = [low.eval(terms, arg) for arg in ins.call_arguments()]
        if name == "__CPROVER_deallocate":
            obj = low.object_of(args[0])
            terms.world["live"] = smt.Store(terms.world["live"], obj, False)
            n = "__CPROVER_deallocated"
            if n in terms.globals:
                terms.globals[n] = smt.If(
                    terms.choose(smt.BoolSort(), "record_free"),
                    args[0],
                    terms.globals[n],
                )
            return [terms.edge(after, event, self.successor(terms.info, ins))]
        callee = self.functions[name].public
        if len(args) != len(callee.parameters):
            raise UnsupportedGoto("variadic or mismatched call arguments")
        frame = callee._entry_frame(args)
        saved = terms.frame_at(_suspended_pc(self.pcs[ins]))
        stack = smt.Concat(terms.stack, smt.Unit(saved))
        return [smt.And(event == 0, after == terms.state_term(frame, stack=stack))]

    def return_(self, terms, event, after):
        for n in terms.info.spills:
            terms.kill(n)
        depth = smt.Length(terms.stack)
        edges = [terms.edge(after, event, 0, depth == 0)]
        saved = terms.stack[depth - 1]
        for caller, ins in self.callers.get(terms.info.public.name, ()):
            f = caller.public
            resume = _Terms(self, caller, terms.before, frame=saved)
            resume.world = terms.world.copy()
            resume.globals = terms.globals.copy()
            resume.stack = smt.SubSeq(terms.stack, 0, depth - 1)
            resume.choices = terms.choices
            if ins.call_lhs().is_not_nil():
                if terms.result is None:
                    raise UnsupportedGoto("void call with a result destination")
                self.low.assign(resume, ins.call_lhs(), terms.result)
            guard = smt.And(
                depth > 0,
                f.recognizer(saved),
                f.pc(saved) == _suspended_pc(self.pcs[ins]),
            )
            edges.append(resume.edge(after, event, self.successor(caller, ins), guard))
        return edges


class _Terms:
    """Temporary term construction for one finite block."""

    def __init__(self, ctx, info, before, *, frame=None):
        self.ctx, self.info, self.before = ctx, info, before
        self.original = ctx.State.active(before) if frame is None else frame
        self.stack = ctx.State.callers(before)
        self.values = {n: acc(self.original) for n, acc in info.public.locals.items()}
        self.spills = {n: acc(self.original) for n, acc in info.spills.items()}
        self.result = (
            info.public.result(self.original)
            if info.public.result is not None
            else None
        )
        world = ctx.State.world(before)
        self.world = {n: acc(world) for n, acc in ctx.world_fields.items()}
        self.globals = {n: acc(world) for n, acc in ctx.global_fields.items()}
        self.choices = []
        self.limits = []

    def choose(self, sort, name):
        v = smt.FreshConst(sort, prefix=name)
        self.choices.append(v)
        return v

    def declare(self, n, value=None):
        low, typ = self.ctx.low, self.info.slots[n]
        if n in self.spills:
            self.spills[n] = low.allocate(self, low.nbytes(typ), dynamic=False)
            if value is not None:
                low.store(self, self.spills[n], value, typ)
        else:
            self.values[n] = (
                self.choose(low.sort(typ), _name(n)) if value is None else value
            )

    def kill(self, n):
        if n in self.spills:
            p = self.spills[n]
            obj = self.ctx.low.object_of(p)
            self.world["live"] = smt.If(
                p == 0, self.world["live"], smt.Store(self.world["live"], obj, False)
            )
            self.spills[n] = smt.BitVecVal(0, self.ctx.pointer_bits)

    def frame_at(self, pc):
        fn = self.info.public
        fields = [(fn.pc, smt.IntVal(pc))]
        fields.extend(
            (
                accessor,
                self.spills[n]
                if n in self.spills and n not in fn.parameters
                else self.values[n],
            )
            for n, accessor in fn.locals.items()
        )
        fields.extend(
            (fn.addresses[n], self.spills[n]) for n in fn.parameters if n in self.spills
        )
        if fn.result is not None:
            fields.append((fn.result, self.result))
        # The block or return edge guards the original frame's constructor.
        return _update_fields(self.original, fields)

    def state_term(self, frame, *, stack=None, world=None):
        state = self.ctx.State
        original_world = state.world(self.before)
        if world is None:
            world = _update_fields(
                original_world,
                (
                    *(
                        (accessor, self.world[name])
                        for name, accessor in self.ctx.world_fields.items()
                    ),
                    *(
                        (accessor, self.globals[name])
                        for name, accessor in self.ctx.global_fields.items()
                    ),
                ),
            )
        fields = [
            (state.active, frame),
            (state.callers, self.stack if stack is None else stack),
            (state.world, world),
        ]
        return _update_fields(self.before, fields)

    def edge(self, after, event, pc, guard=True, label=0):
        return smt.And(
            guard, event == label, after == self.state_term(self.frame_at(pc))
        )
