"""Build a Program from a GOTO model: block splitting, sorts, and symbolic lowering.

Internal to :mod:`kdrag.contrib.cbmc`; use :func:`kdrag.contrib.cbmc.reflect`.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field, replace
from itertools import count
import os
import re

import cbmcpy as cp

import kdrag as kd
from kdrag import smt

from . import (
    OK_EVENT,
    RETURNED_PC,
    STOPPED_EVENT,
    STOPPED_PC,
    Block,
    FrameRef,
    Function,
    Instruction,
    Program,
    StateRef,
    UnsupportedGoto,
    WorldRef,
    failed,
    _resize,
    _zero,
)


def build(
    model: cp.goto_modelt,
    entries: tuple[str, ...] | None,
    namespace: str,
    object_bits: int,
) -> Program:
    """Reflect a prepared model; see :func:`kdrag.contrib.cbmc.reflect`."""
    prefix = f"{namespace}.{next(_namespaces)}"
    return _Reflector(model, entries, prefix, object_bits).build()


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


@dataclass
class _FunctionInfo:
    """Reflection bookkeeping for one function, next to its public ``Function``."""

    name: str
    parameters: tuple[str, ...]
    loop_heads: tuple[int, ...]
    body: cp.goto_programt
    basic_blocks: list[list[cp.instructiont]]
    variables: dict[str, cp.typet]
    # Address-taken locals: the frame slot holding each one's address.
    address_taken: dict[str, smt.FuncDeclRef]
    return_type: cp.typet | None
    # The public Function, built by setup_sorts once Frame exists.
    fn: Function = field(init=False)


@dataclass(frozen=True)
class _Edge:
    guard: smt.BoolRef
    event: smt.ArithRef
    state: StateRef
    target: int | None  # None for transitions between functions.

    def relation(self, event: smt.ArithRef, after: StateRef) -> smt.BoolRef:
        moves = (event == self.event, after == self.state)
        return (
            smt.And(*moves) if smt.is_true(self.guard) else smt.And(self.guard, *moves)
        )


def _expr_from_irep(ir: cp.irept) -> cp.exprt:
    # cbmcpy exposes the children of a named irep as irept.
    ir_type = ir.find("type")
    typ = cp.typet(ir_type.id())
    for key, value in ir_type.get_named_sub().items():
        typ.add(key, value)
    expr = cp.exprt(ir.id(), typ, [_expr_from_irep(sub) for sub in ir.get_sub()])
    for key, value in ir.get_named_sub().items():
        if key != "type":
            expr.add(key, value)
    return expr


class _Reflector:
    """Collects a model's functions, then defines their sorts and block steps."""

    def __init__(
        self,
        model: cp.goto_modelt,
        entries: tuple[str, ...] | None,
        prefix: str,
        object_bits: int,
    ) -> None:
        from ._lower import Lowering

        self.prefix = prefix
        self.symbols = model.symbol_table
        self.ns = cp.namespacet(self.symbols)
        self.lowering = Lowering(self)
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
            else [n for n, goto_fn in bodies.items() if goto_fn.body_available()]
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
        while expression.id() == cp.ID_typecast:
            expression = expression.operands()[0]
        result = cp.numeric_cast(expression)
        if result is None:
            raise UnsupportedGoto(f"nonconstant architecture field {field}")
        return result

    def instruction(self, insn: cp.instructiont) -> Instruction:
        """The reflected record of a GOTO instruction, with its source location."""
        loc = insn.source_location()
        line = loc.get_line()
        file = loc.get_file()
        if file and not file.startswith("<"):
            file = os.path.join(loc.get(cp.ID_working_directory), file)
        return Instruction(
            insn.location_number,
            insn.to_string(),
            str(insn).strip(),
            file,
            int(line) if line.isdecimal() else None,
            loc.get_comment(),
        )

    def error(
        self, function: str, insn: cp.instructiont, error: Exception | str
    ) -> UnsupportedGoto:
        """``error``, located at an instruction of ``function``."""
        i = self.instruction(insn)
        return UnsupportedGoto(
            f"{function}, GOTO {i.location_number} ({i.file}:{i.line}): {error}"
        )

    def collect(self, name: str, bodies: dict[str, cp.goto_functiont]) -> None:
        """Split ``name`` into basic blocks and collect its callees, recursively."""
        if name in self.functions:
            return
        goto_fn = bodies.get(name)
        if goto_fn is None or not goto_fn.body_available():
            raise UnsupportedGoto(f"missing GOTO body for {name}")
        params = tuple(goto_fn.parameter_identifiers)
        instrs = goto_fn.body.instructions
        if not instrs:
            raise UnsupportedGoto(f"empty body for {name}")
        # A basic block ends at a jump target or around any instruction with
        # its own edges (branch, call, assumption, return). Assertions stay
        # inside a block; its event is the first one that fails.
        terminators = {cp.ASSUME, cp.GOTO, cp.FUNCTION_CALL, cp.END_FUNCTION}
        basic_blocks = []
        previous = None
        for insn in instrs:
            if (
                previous is None
                or insn.is_target()
                or any(not label.startswith("__CPROVER") for label in insn.labels)
                or insn.type() in terminators
                or previous.type() in terminators
            ):
                basic_blocks.append([])
            basic_blocks[-1].append(insn)
            previous = insn
        variables = {p: self.symbols[p].type for p in params}
        loop_heads = tuple(i.location_number for i in cp.natural_loops(goto_fn.body))
        ret = cp.to_code_type(self.symbols[name].type).return_type()
        return_type = None if ret.id() == cp.ID_empty else ret
        info = _FunctionInfo(
            name,
            params,
            loop_heads,
            goto_fn.body,
            basic_blocks,
            variables,
            {},
            return_type,
        )
        try:
            for typ in variables.values():
                self.lowering.sort(typ)
            if info.return_type is not None:
                self.lowering.sort(info.return_type)
        except UnsupportedGoto as exc:
            raise self.error(name, instrs[0], exc) from exc
        self.functions[name] = info
        for insn in instrs:
            try:
                self.collect_expr(insn.code(), variables)
                if insn.has_condition():
                    self.collect_expr(insn.condition(), variables)
                if insn.is_function_call():
                    expr = insn.call_function()
                    if expr.id() != cp.ID_symbol:
                        raise UnsupportedGoto("indirect call")
                    callee = cp.to_symbol_expr(expr).identifier()
                    if callee != "__CPROVER_deallocate":
                        self.collect(callee, bodies)
                        self.call_sites.setdefault(callee, []).append((info, insn))
            except UnsupportedGoto as exc:
                raise self.error(name, insn, exc) from exc

    def collect_expr(
        self,
        expr: cp.exprt,
        variables: dict[str, cp.typet],
        bound: frozenset[str] = frozenset(),
    ) -> None:
        """Record the locals, globals and address-taken symbols in ``expr``."""
        op = expr.id()
        # INPUT/OUTPUT and their format arguments are trace annotations.
        if op == cp.ID_code and expr.get(cp.ID_statement) in (
            cp.ID_input,
            cp.ID_output,
        ):
            return
        if op in (cp.ID_forall, cp.ID_exists):
            vars_expr, body = expr.operands()
            bound_names = set(bound)
            for v in vars_expr.operands():
                self.lowering.sort(v.type())
                bound_names.add(cp.to_symbol_expr(v).identifier())
            self.collect_expr(body, variables, frozenset(bound_names))
            return
        if op == cp.ID_symbol and expr.type().id() != cp.ID_code:
            name = cp.to_symbol_expr(expr).identifier()
            if name in bound:
                return
            self.lowering.sort(expr.type())
            symbol = self.symbols.lookup(name)
            if symbol is not None and symbol.is_static_lifetime:
                if (
                    symbol.is_extern
                    and symbol.value.is_nil()
                    and not name.startswith("__CPROVER_")
                ):
                    raise UnsupportedGoto(f"unresolved external object {name}")
                if name not in self.global_types:
                    self.global_types[name] = expr.type()
            elif name not in variables:
                variables[name] = expr.type()
        if op == cp.ID_address_of:
            root = expr.operands()[0]
            while root.id() in (cp.ID_index, cp.ID_member):
                root = root.operands()[0]
            if root.id() == cp.ID_symbol and root.type().id() != cp.ID_code:
                root_name = cp.to_symbol_expr(root).identifier()
                if root_name not in bound:
                    self.address_taken.add(root_name)
        for sub in expr.operands():
            self.collect_expr(sub, variables, bound)

    def define(
        self, name: str, args: list[smt.ExprRef], body: smt.ExprRef
    ) -> smt.FuncDeclRef:
        """A definition named within this program's namespace."""
        return kd.kernel.define_simple(f"{self.prefix}.{name}", args, body)

    def setup_sorts(self) -> None:
        """Declare Frame (one constructor per function), World, and State."""
        lowering = self.lowering
        frame = smt.Datatype(f"{self.prefix}.Frame")
        for idx, info in enumerate(self.functions.values()):
            tag = f"{self.prefix}.f{idx}.{_name(info.name)}"
            fields = [(f"{tag}.pc", smt.IntSort())]
            # An address-taken local lives in memory; its slot holds the address.
            # An address-taken parameter keeps its value slot and gets an extra
            # address slot, filled by the entry-setup block.
            for n, typ in info.variables.items():
                sort = (
                    self.ptr
                    if n in self.address_taken and n not in info.parameters
                    else lowering.sort(typ)
                )
                local = _name(n.rsplit("::", 1)[-1])
                fields.append((f"{tag}.v{len(fields)}.{local}", sort))
            for n in info.parameters:
                if n in self.address_taken:
                    fields.append((f"{tag}.v{len(fields)}.address", self.ptr))
            if info.return_type is not None:
                fields.append((f"{tag}.return_value", lowering.sort(info.return_type)))
            frame.declare(tag, *fields)
        self.Frame = frame.create()
        for idx, info in enumerate(self.functions.values()):
            locals_ = {
                n: self.Frame.accessor(idx, j) for j, n in enumerate(info.variables, 1)
            }
            j = 1 + len(info.variables)
            for n in info.variables:
                if n not in self.address_taken:
                    continue
                if n in info.parameters:
                    info.address_taken[n] = self.Frame.accessor(idx, j)
                    j += 1
                else:
                    info.address_taken[n] = locals_[n]
            return_value = (
                None if info.return_type is None else self.Frame.accessor(idx, j)
            )
            # A synthetic entry-setup block runs before the first instruction.
            setup = return_value is not None or any(
                n in info.address_taken for n in info.parameters
            )
            entry_pc = -3 - idx if setup else info.basic_blocks[0][0].location_number
            assigned = {
                symbol.identifier()
                for insn in (
                    info.body.instructions
                    if info.loop_heads and info.parameters
                    else ()
                )
                if insn.is_assign()
                for symbol in cp.find_symbols(insn.assign_lhs())
            }
            info.fn = Function(
                info.name,
                info.parameters,
                entry_pc,
                info.loop_heads,
                self.Frame.constructor(idx),
                self.Frame.recognizer(idx),
                self.Frame.accessor(idx, 0),
                locals_,
                dict(info.address_taken),
                return_value,
                _unchanged_params=tuple(
                    p
                    for p in info.parameters
                    if p not in assigned and p not in info.address_taken
                ),
                _integers={
                    n: typ.id() == cp.ID_signedbv
                    for n, typ in info.variables.items()
                    if typ.id() in (cp.ID_signedbv, cp.ID_unsignedbv)
                    and n not in info.address_taken
                },
            )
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
                lowering.sort(self.global_types[n]),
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
            obj = lowering.pointer_object(p)
            values["live"] = smt.Store(values["live"], obj, True)
            values["object_size"] = smt.Store(
                values["object_size"], obj, lowering.nbytes(self.global_types[n])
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
        before, after = smt.Consts("before after", self.State)
        event = smt.Int("event")
        steps = []
        for info in self.functions.values():
            fn = info.fn
            body_pc = info.basic_blocks[0][0].location_number
            if body_pc != fn.entry_pc:
                symex = _SymexState(self, info, before)
                for n in fn.parameters:
                    if n in info.address_taken:
                        symex.decl(n, symex.values[n])
                if fn.return_value is not None:
                    symex.return_value = symex.nondet(
                        fn.return_value.range(), "initial_return_value"
                    )
                steps.append(
                    self.block(
                        info,
                        fn.entry_pc,
                        (),
                        before,
                        event,
                        after,
                        symex,
                        [symex.edge(body_pc)],
                    )
                )
            for basic_block in info.basic_blocks:
                symex = _SymexState(self, info, before)
                for insn in basic_block:
                    try:
                        edges = self.lower_instruction(symex, insn)
                    except UnsupportedGoto as exc:
                        raise self.error(fn.name, insn, exc) from exc
                if edges is None:
                    edges = [symex.edge(self.successor(info, basic_block[-1]))]
                steps.append(
                    self.block(
                        info,
                        basic_block[0].location_number,
                        basic_block,
                        before,
                        event,
                        after,
                        symex,
                        edges,
                    )
                )
        step = self.define(
            "step",
            [before, event, after],
            smt.Or(*(r(before, event, after) for r in steps)),
        )
        states, i = smt.Const("states", smt.SeqSort(self.State)), smt.Int("i")
        length = smt.Length(states)
        trace = self.define(
            "trace",
            [states],
            smt.And(
                length > 0,
                smt.ForAll(
                    [i],
                    smt.Implies(
                        smt.And(i >= 0, i + 1 < length),
                        smt.Exists([event], step(states[i], event, states[i + 1])),
                    ),
                ),
            ),
        )
        reach = self.define(
            "reach",
            [before, after],
            smt.Exists(
                [states],
                smt.And(
                    trace(states), states[0] == before, states[length - 1] == after
                ),
            ),
        )
        # No state reachable from ``before`` has a failing step.
        state, next_state = smt.Consts("state next_state", self.State)
        no_fail = self.define(
            "no_fail",
            [before],
            smt.Not(
                smt.Exists(
                    [state, event, next_state],
                    smt.And(
                        reach(before, state),
                        failed(event),
                        step(state, event, next_state),
                    ),
                )
            ),
        )
        no_stop = self.define(
            "no_stop",
            [before],
            smt.Not(
                smt.Exists(
                    [state, event, next_state],
                    smt.And(
                        reach(before, state),
                        event == STOPPED_EVENT,
                        step(state, event, next_state),
                    ),
                )
            ),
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
            no_stop,
            self.memory_ops,
        )

    def block(
        self,
        info: _FunctionInfo,
        pc: int,
        basic_block: Sequence[cp.instructiont],
        before: StateRef,
        event: smt.ArithRef,
        after: StateRef,
        symex: _SymexState,
        edges: list[_Edge],
    ) -> smt.FuncDeclRef:
        """Define the step of the block at ``pc`` from its lowered state and edges."""
        guards = [guard for guard, _ in symex.capacity_guards]
        if guards:
            capacity = smt.And(*guards)
            edges = [
                replace(edge, guard=smt.And(capacity, edge.guard)) for edge in edges
            ]
            # Exhausted object IDs stop the run unless an earlier assertion failed.
            stopped = symex.state_term(
                _update_fields(symex.original, [(info.fn.pc, smt.IntVal(STOPPED_PC))]),
                world=self.State.world(before),
            )
            edges.extend(
                _Edge(
                    smt.And(*guards[:j], smt.Not(guard)),
                    _first_failure(checks, smt.IntVal(STOPPED_EVENT)),
                    stopped,
                    STOPPED_PC,
                )
                for j, (guard, checks) in enumerate(symex.capacity_guards)
            )
        body = smt.Or(edge.relation(event, after) for edge in edges)
        nondets = symex.nondets
        if nondets:
            body = smt.Exists(nondets, body)

        def wp(
            state: StateRef, post: Callable[[int, StateRef], smt.BoolRef]
        ) -> smt.BoolRef:
            def obligation(edge: _Edge) -> smt.BoolRef:
                safe = smt.Not(failed(edge.event))
                # Resuming a suspended caller is impossible with an empty stack.
                if edge.target is not None and edge.target != STOPPED_PC:
                    safe = smt.And(safe, post(edge.target, edge.state))
                return smt.Implies(edge.guard, safe)

            result = smt.And(obligation(edge) for edge in edges)
            if nondets:
                result = smt.simplify(smt.ForAll(nondets, result))
            return smt.substitute(result, (before, state))

        def edges_at(state: StateRef) -> list[_Edge]:
            fresh = [(v, smt.FreshConst(v.sort(), prefix="nondet")) for v in nondets]

            def at(t):
                return smt.substitute(t, (before, state), *fresh)

            return [
                _Edge(at(e.guard), at(e.event), at(e.state), e.target) for e in edges
            ]

        fn = info.fn
        instructions = tuple(self.instruction(insn) for insn in basic_block)
        successors = (info.basic_blocks[0][0].location_number,)
        label = "entry_setup"
        callee = None
        if basic_block:
            first, last = basic_block[0], basic_block[-1]
            source_labels = [n for n in first.labels if not n.startswith("__CPROVER")]
            fn.labels.update((label, pc) for label in source_labels)
            self.record_loop_invariant(info, last)
            successors = tuple(
                insn.location_number for insn in info.body.get_successors(last)
            )
            if last.is_function_call():
                name = cp.to_symbol_expr(last.call_function()).identifier()
                if name != "__CPROVER_deallocate":
                    callee = name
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
        if any(other.name == name for other in fn.blocks.values()):
            name += f"_goto{pc}"
        frame = self.State.frame(before)
        step = self.define(
            name,
            [before, event, after],
            smt.And(fn.recognizer(frame), fn.pc(frame) == pc, body),
        )
        fn.blocks[pc] = Block(
            pc, name, instructions, step, successors, callee, wp, edges_at
        )
        return step

    def record_loop_invariant(self, info: _FunctionInfo, insn: cp.instructiont) -> None:
        if not insn.is_goto() or not insn.is_backwards_goto():
            return
        target = insn.targets[0].location_number
        if target not in info.fn.loop_heads:
            return
        clauses = insn.condition().find(cp.ID_C_spec_loop_invariant).get_sub()
        if not clauses:
            return

        def invariant(state: StateRef) -> smt.BoolRef:
            symex = _SymexState(self, info, state)
            return smt.And(
                self.lowering.convert(symex, _expr_from_irep(clause))
                for clause in clauses
            )

        info.fn.loop_invariants[target] = invariant

    def successor(self, info: _FunctionInfo, insn: cp.instructiont) -> int:
        """The PC after ``insn``, which must have exactly one successor."""
        successors = info.body.get_successors(insn)
        if len(successors) != 1:
            raise UnsupportedGoto(
                f"expected one successor at GOTO {insn.location_number}"
            )
        return successors[0].location_number

    def lower_instruction(
        self,
        symex: _SymexState,
        insn: cp.instructiont,
    ) -> list[_Edge] | None:
        """Add one instruction's effect to ``st``; return edges if it ends the block."""
        lowering, info = self.lowering, symex.info
        match insn.type():
            case cp.SKIP | cp.LOCATION:
                pass
            case cp.OTHER:
                other = insn.get_other()
                statement = other.get(cp.ID_statement)
                if statement == cp.ID_expression:
                    (expression,) = other.operands()
                    if (
                        expression.id() == cp.ID_typecast
                        and expression.type().id() == cp.ID_empty
                    ):
                        (expression,) = expression.operands()
                    lowering.convert(symex, expression)
                elif statement not in (cp.ID_input, cp.ID_output):
                    raise UnsupportedGoto(f"OTHER {statement}")
            case cp.DECL:
                symex.decl(insn.decl_symbol().identifier())
            case cp.DEAD:
                symex.dead(insn.dead_symbol().identifier())
            case cp.ASSIGN:
                rhs = insn.assign_rhs()
                if (
                    rhs.id() == cp.ID_side_effect
                    and cp.to_side_effect_expr(rhs).get_statement() == cp.ID_allocate
                ):
                    size, zero = (
                        lowering.convert(symex, arg) for arg in rhs.operands()
                    )
                    size = _resize(size, self.pointer_bits)
                    value = lowering.allocate(symex, size, dynamic=True, zero=zero)
                else:
                    value = lowering.convert(symex, rhs)
                lowering.assign(symex, insn.assign_lhs(), value)
            case cp.SET_RETURN_VALUE:
                symex.return_value = lowering.convert(symex, insn.return_value())
            case cp.ASSERT:
                event_id = len(self.properties) + 1
                property = self.instruction(insn)
                self.properties[event_id] = info.fn.properties[event_id] = property
                guard = lowering.convert(symex, insn.condition())
                symex.checks.append((smt.simplify(guard), event_id))
            case cp.ASSUME:
                guard = lowering.convert(symex, insn.condition())
                return [
                    symex.edge(succ.location_number, guard)
                    for succ in info.body.get_successors(insn)
                ]
            case cp.GOTO:
                guard = lowering.convert(symex, insn.condition())
                if len(insn.targets) != 1:
                    raise UnsupportedGoto("GOTO must have one taken target")
                taken = symex.edge(insn.targets[0].location_number, guard)
                return [
                    taken,
                    *(
                        symex.edge(succ.location_number, smt.Not(guard))
                        for succ in info.body.get_successors(insn)[1:]
                    ),
                ]
            case cp.FUNCTION_CALL:
                return self.call(symex, insn)
            case cp.END_FUNCTION:
                return self.end_function(symex)
            case _:
                raise UnsupportedGoto(f"instruction {insn.type()}")
        return None

    def call(
        self,
        symex: _SymexState,
        insn: cp.instructiont,
    ) -> list[_Edge]:
        """Push the caller and enter the callee; ``__CPROVER_deallocate`` frees."""
        lowering = self.lowering
        name = cp.to_symbol_expr(insn.call_function()).identifier()
        if name == "__CPROVER_deallocate":
            args = [lowering.convert(symex, arg) for arg in insn.call_arguments()]
            # As in goto-symex: mark the object dead and nondeterministically
            # record it in __CPROVER_deallocated for goto_check_c's checks.
            obj = lowering.pointer_object(args[0])
            symex.memory["live"] = smt.Store(symex.memory["live"], obj, False)
            n = "__CPROVER_deallocated"
            if n in symex.globals:
                symex.globals[n] = smt.If(
                    symex.nondet(smt.BoolSort(), "record_free"),
                    args[0],
                    symex.globals[n],
                )
            return [symex.edge(self.successor(symex.info, insn))]
        callee_info = self.functions[name]
        callee = callee_info.fn
        call_args = insn.call_arguments()
        if len(call_args) != len(callee.parameters):
            raise UnsupportedGoto("variadic or mismatched call arguments")
        args = [
            lowering.cast(
                lowering.convert(symex, arg), arg.type(), callee_info.variables[param]
            )
            for arg, param in zip(call_args, callee.parameters)
        ]
        # The caller is saved at the call block's PC; END_FUNCTION resumes it.
        saved = symex.frame_at(self.call_block_pc(symex.info, insn))
        stack = smt.Concat(symex.call_stack, smt.Unit(saved))
        return [
            _Edge(
                smt.BoolVal(True),
                symex.event(),
                symex.state_term(callee._entry_frame(args), call_stack=stack),
                None,
            )
        ]

    def end_function(self, symex: _SymexState) -> list[_Edge]:
        """Return to the top-level caller, or pop and resume a saved call site."""
        # goto_check_c instruments DEAD instructions for locals, not parameters;
        # record dead parameters in __CPROVER_dead_object here.
        for n in symex.info.address_taken:
            symex.dead(n, record_dead=n in symex.info.parameters)
        depth = smt.Length(symex.call_stack)
        edges = [symex.edge(RETURNED_PC, depth == 0)]
        saved = symex.call_stack[depth - 1]
        for caller, insn in self.call_sites.get(symex.info.fn.name, ()):
            caller_fn = caller.fn
            call_pc = self.call_block_pc(caller, insn)
            resume = _SymexState(self, caller, symex.before, frame=saved)
            resume.world_base = symex.world_base
            resume.memory = symex.memory.copy()
            resume.globals = symex.globals.copy()
            resume.call_stack = smt.SubSeq(symex.call_stack, 0, depth - 1)
            resume.nondets = symex.nondets
            resume.checks = symex.checks
            if insn.call_lhs().is_not_nil():
                if symex.return_value is None or symex.info.return_type is None:
                    raise UnsupportedGoto("void call with a result destination")
                ret_val = self.lowering.cast(
                    symex.return_value, symex.info.return_type, insn.call_lhs().type()
                )
                self.lowering.assign(resume, insn.call_lhs(), ret_val)
            guard = smt.And(
                depth > 0, caller_fn.recognizer(saved), caller_fn.pc(saved) == call_pc
            )
            pc = self.successor(caller, insn)
            edges.append(
                _Edge(
                    guard, resume.event(), resume.state_term(resume.frame_at(pc)), None
                )
            )
        return edges

    @staticmethod
    def call_block_pc(info: _FunctionInfo, insn: cp.instructiont) -> int:
        """The PC of the block that ends with the call ``insn``."""
        n = insn.location_number
        return next(
            basic_block[0].location_number
            for basic_block in info.basic_blocks
            if basic_block[-1].location_number == n
        )


class _SymexState:
    """Symbolic state while lowering one basic block (cf. ``goto_symex_statet``).

    ``values`` holds register locals, ``addresses`` the memory addresses of
    address-taken locals, ``memory`` and ``globals`` the world fields.
    ``nondets`` are existentially bound in the block definition.
    """

    def __init__(
        self,
        reflector: _Reflector,
        info: _FunctionInfo,
        before: StateRef,
        *,
        frame: FrameRef | None = None,
    ) -> None:
        self.reflector, self.info, self.before = reflector, info, before
        self.original = reflector.State.frame(before) if frame is None else frame
        self.call_stack = reflector.State.call_stack(before)
        fn = info.fn
        self.values = {n: acc(self.original) for n, acc in fn.locals.items()}
        self.addresses = {
            n: acc(self.original) for n, acc in info.address_taken.items()
        }
        self.return_value = (
            fn.return_value(self.original) if fn.return_value is not None else None
        )
        self.rebase(reflector.State.world(before))
        self.bound: dict[str, smt.ExprRef] = {}
        self.quantifier_vars: list[smt.ExprRef] = []
        self.nondets: list[smt.ExprRef] = []
        # (guard, assertions so far) for each allocation
        self.capacity_guards: list[
            tuple[smt.BoolRef, list[tuple[smt.BoolRef, int]]]
        ] = []
        self.checks: list[tuple[smt.BoolRef, int]] = []  # (guard, event) per assertion

    def event(self) -> smt.ArithRef:
        """0, or the event of the first assertion so far that fails."""
        return _first_failure(self.checks, smt.IntVal(OK_EVENT))

    def nondet(self, sort: smt.SortRef, name: str) -> smt.ExprRef:
        """A fresh value, existentially bound in the block definition.

        Inside a quantifier, Skolemize over the bound variables as a fresh Z3
        array so distinct bound values get independent nondeterministic choices.
        """
        if self.quantifier_vars:
            table = smt.FreshConst(
                smt.ArraySort(*(v.sort() for v in self.quantifier_vars), sort),
                prefix=name,
            )
            self.nondets.append(table)
            return smt.Select(table, *self.quantifier_vars)
        v = smt.FreshConst(sort, prefix=name)
        self.nondets.append(v)
        return v

    def decl(self, n: str, value: smt.ExprRef | None = None) -> None:
        """Start local ``n``: allocate it if address-taken, else bind ``value`` or a nondet."""
        lowering, typ = self.reflector.lowering, self.info.variables[n]
        if n in self.addresses:
            self.addresses[n] = lowering.allocate(
                self, lowering.nbytes(typ), dynamic=False
            )
            if value is not None:
                lowering.store(self, self.addresses[n], value, typ)
        else:
            self.values[n] = (
                self.nondet(lowering.sort(typ), _name(n)) if value is None else value
            )

    def dead(self, n: str, *, record_dead: bool = False) -> None:
        """End local ``n``'s lifetime, killing its object if it has one."""
        if n in self.addresses:
            p = self.addresses[n]
            obj = self.reflector.lowering.pointer_object(p)
            live = self.memory["live"]
            self.memory["live"] = smt.If(p == 0, live, smt.Store(live, obj, False))
            dead_global = "__CPROVER_dead_object"
            if record_dead and dead_global in self.globals:
                record = smt.And(p != 0, self.nondet(smt.BoolSort(), "record_dead"))
                self.globals[dead_global] = smt.If(record, p, self.globals[dead_global])
            self.addresses[n] = smt.BitVecVal(0, self.reflector.pointer_bits)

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
        reflector = self.reflector
        self.world_base = world
        self.memory = {n: acc(world) for n, acc in reflector.memory_fields.items()}
        self.globals = {n: acc(world) for n, acc in reflector.global_fields.items()}

    def world(self) -> WorldRef:
        """The current world: the base with the changed fields updated."""
        reflector = self.reflector
        return _update_fields(
            self.world_base,
            (
                *((acc, self.memory[n]) for n, acc in reflector.memory_fields.items()),
                *((acc, self.globals[n]) for n, acc in reflector.global_fields.items()),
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
        state = self.reflector.State
        if world is None:
            world = self.world()
        fields = [
            (state.frame, frame),
            (state.call_stack, self.call_stack if call_stack is None else call_stack),
            (state.world, world),
        ]
        return _update_fields(self.before, fields)

    def edge(self, pc: int, guard: smt.ExprRef | bool = True) -> _Edge:
        return _Edge(
            smt.And(guard), self.event(), self.state_term(self.frame_at(pc)), pc
        )
