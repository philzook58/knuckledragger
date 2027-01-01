"""Reflect EBMC's word-level hardware transition relation into SMT.

With ``kdrag-cbmc`` 0.2.0 or later, elaborate a Verilog counter that starts at
zero and wraps after nine on the rising clock edge:

>>> from tempfile import NamedTemporaryFile
>>> import cbmcpy as cp
>>> import kdrag as kd
>>> from kdrag import smt
>>> from kdrag.contrib.cbmc import ebmc
>>> with NamedTemporaryFile(mode="w", suffix=".v") as source:
...     _ = source.write('''
... module mod10_counter(input clk, output reg [3:0] count);
...     initial count = 4'd0;
...     always @(posedge clk)
...         count <= count == 4'd9 ? 4'd0 : count + 4'd1;
... endmodule
... ''')
...     source.flush()
...     system = cp.get_transition_system([source.name], top="mod10_counter")
>>> model = ebmc.reflect(system)

The four-bit count is unsigned. Prove that the initial frame is in range
and that a sampled transition preserves the range:

>>> before, after = smt.Consts("before after", model.Frame)
>>> count = model.signals["mod10_counter.count"]
>>> def in_range(frame):
...     return smt.ULE(count(frame), 9)
>>> base = kd.prove(
...     smt.ForAll(before, smt.Implies(model.init(before), in_range(before))),
...     unfold=[model.init],
... )
>>> preserve = kd.prove(
...     smt.ForAll([before, after], smt.Implies(
...         smt.And(model.step(before, after), in_range(before)), in_range(after)
...     )),
...     unfold=[model.step],
... )

By induction on the tick, these two facts imply that every frame of every
run starting from ``model.init`` is in range. See ``examples/verilog/counter.py``
for a quantified trace statement and its induction proof.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import count
from operator import add, and_, ge, gt, le, lt, mul, or_, sub, truediv, xor
from typing import TYPE_CHECKING, Callable

import kdrag as kd
from kdrag import smt

from . import _resize

if TYPE_CHECKING:
    import cbmcpy as cp


@dataclass(frozen=True)
class Model:
    """A frame contains state, input and wire values for one EBMC time step.

    ``init(frame)`` includes the initial and combinational constraints.
    ``step(before, after)`` includes the combinational constraints on both frames.
    Signal names are relative to EBMC's elaborated root, e.g. ``counter.value``.

    Hidden ``$choice.*`` fields hold choices such as out-of-range bit selects.
    Each frame has its own choices, and evaluations within that frame share
    them. Full frame equality compares these fields along with the signals.
    """

    Frame: smt.DatatypeSortRef
    signals: dict[str, smt.FuncDeclRef]  # Frame -> signal sort for each accessor
    init: smt.FuncDeclRef  # Frame -> Bool
    invar: smt.FuncDeclRef  # Frame -> Bool
    step: smt.FuncDeclRef  # (Frame, Frame) -> Bool


_namespaces = count()


def reflect(system: cp.transition_systemt, *, namespace: str = "ebmc") -> Model:
    """Reflect the Boolean and bitvector part of an elaborated design.

    Pass the result of ``cbmcpy.get_transition_system``. Clock discipline,
    in-RTL ``assert``/``assume`` statements, testbench properties, and
    environmental constraints are not enforced by ``trans_expr`` and must be
    supplied separately in the proof.
    """
    import cbmcpy as cp

    lower = _Lowering(cp)
    root = system.main_symbol.name + "."
    # Make even unused input ports available to a driver.
    for port in system.inputs():
        signal = system.symbol_table[port.identifier()]
        lower.signal(signal.name, signal.type)
    relation = system.trans_expr
    initial = lower.term(relation.init())
    invariant = lower.term(relation.invar())
    transition = lower.term(relation.trans(), allow_next=True)

    prefix = f"{namespace}.{next(_namespaces)}"
    frame, accessors = lower.struct(f"{prefix}.Frame", lambda n: n.removeprefix(root))
    signals = {
        name.removeprefix(root): accessor
        for name, accessor in accessors.items()
        if not name.startswith("$choice.")
    }
    before, after = smt.Consts("before after", frame)
    initial = lower.at(initial, accessors, before)
    transition = lower.at(transition, accessors, before, after)
    here, there = (lower.at(invariant, accessors, f) for f in (before, after))
    return Model(
        frame,
        signals,
        kd.define(f"{prefix}.init", before, smt.And(initial, here)),
        kd.define(f"{prefix}.invar", before, here),
        kd.define(f"{prefix}.step", [before, after], smt.And(here, transition, there)),
    )


class _Lowering:
    def __init__(self, cp):
        self.cp = cp
        self.current: dict[str, smt.ExprRef] = {}
        self.following: dict[str, smt.ExprRef] = {}
        self.choices: dict[cp.exprt, str] = {}
        self.terms: dict[tuple[cp.exprt, bool], smt.ExprRef] = {}

    def sort(self, typ: cp.typet) -> smt.SortRef:
        cp = self.cp
        match typ.id():
            case cp.ID_bool:
                return smt.BoolSort()
            case cp.ID_signedbv | cp.ID_unsignedbv | cp.ID_bv:
                return smt.BitVecSort(typ.get_size_t(cp.ID_width))
            case cp.ID_integer:
                return smt.IntSort()
            case _:
                raise NotImplementedError(f"EBMC type {typ.id()}")

    def signal(
        self, name: str, typ: cp.typet, *, following: bool = False
    ) -> smt.ExprRef:
        sort = self.sort(typ)
        if name not in self.current:
            self.current[name] = smt.FreshConst(sort, "signal")
        if self.current[name].sort() != sort:
            raise ValueError(f"EBMC signal {name} has inconsistent types")
        if not following:
            return self.current[name]
        if name not in self.following:
            self.following[name] = smt.FreshConst(sort, "next_signal")
        return self.following[name]

    def struct(
        self, name: str, rename: Callable[[str], str]
    ) -> tuple[smt.DatatypeSortRef, dict[str, smt.FuncDeclRef]]:
        """Make a struct of every signal seen so far, and its accessors."""
        frame = kd.Struct(
            name, *((rename(n), t.sort()) for n, t in self.current.items())
        )
        return frame, {n: frame.accessor(0, i) for i, n in enumerate(self.current)}

    def at(
        self,
        expr: smt.ExprRef,
        accessors: dict[str, smt.FuncDeclRef],
        now: smt.ExprRef,
        then: smt.ExprRef | None = None,
    ) -> smt.ExprRef:
        """Read the current signals from ``now`` and the next ones from ``then``."""
        signals = [(t, accessors[n](now)) for n, t in self.current.items()]
        if then is not None:
            signals += [(t, accessors[n](then)) for n, t in self.following.items()]
        return smt.substitute(expr, *signals)

    def choice(self, expr: cp.exprt) -> smt.ExprRef:
        if expr not in self.choices:
            self.choices[expr] = f"$choice.{len(self.choices)}"
        return self.signal(self.choices[expr], expr.type())

    def term(self, expr: cp.exprt, allow_next: bool = False) -> smt.ExprRef:
        key = (expr, allow_next)
        if key not in self.terms:
            self.terms[key] = self.convert(expr, allow_next)
        return self.terms[key]

    def const_int(self, expr: cp.exprt) -> int | None:
        if expr.id() != self.cp.ID_constant:
            return None
        number = self.cp.numeric_cast(expr)
        if number is not None:
            return number
        typ = expr.type()
        if typ.id() in (self.cp.ID_signedbv, self.cp.ID_unsignedbv, self.cp.ID_bv):
            return self.cp.bvrep2integer(
                expr.get(self.cp.ID_value),
                typ.get_size_t(self.cp.ID_width),
                typ.id() == self.cp.ID_signedbv,
            )
        return None

    def convert(self, expr: cp.exprt, allow_next: bool) -> smt.ExprRef:
        cp = self.cp
        op, typ, args = expr.id(), expr.type(), expr.operands()
        if op in (cp.ID_symbol, cp.ID_next_symbol):
            following = op == cp.ID_next_symbol
            if following and not allow_next:
                raise ValueError(
                    "next-state symbol outside the EBMC transition relation"
                )
            return self.signal(expr.get(cp.ID_identifier), typ, following=following)
        if op == cp.ID_nondet_symbol:
            return self.choice(expr)
        if op == cp.ID_constant:
            sort = self.sort(typ)
            value = expr.get(cp.ID_value)
            if sort == smt.BoolSort():
                if value == cp.ID_true:
                    return smt.BoolVal(True)
                if value == cp.ID_false:
                    return smt.BoolVal(False)
                raise NotImplementedError(f"EBMC constant {expr.pretty()}")
            number = self.const_int(expr)
            if number is not None:
                return sort.cast(number)
            raise NotImplementedError(f"EBMC constant {expr.pretty()}")

        values = [self.term(arg, allow_next) for arg in args]
        match op:
            case cp.ID_equal:
                return smt.Eq(*values)
            case cp.ID_notequal:
                return smt.Not(smt.Eq(*values))
            case cp.ID_and:
                return smt.And(*values)
            case cp.ID_or:
                return smt.Or(*values)
            case cp.ID_xor:
                return reduce(smt.Xor, values)
            case cp.ID_implies:
                return smt.Implies(*values)
            case cp.ID_not:
                return smt.Not(values[0])
            case cp.ID_if:
                return smt.If(*values)
            case cp.ID_lt | cp.ID_le | cp.ID_gt | cp.ID_ge:
                signed = args[0].type().id() not in (cp.ID_unsignedbv, cp.ID_bv)
                comparisons = {
                    cp.ID_lt: lt if signed else smt.ULT,
                    cp.ID_le: le if signed else smt.ULE,
                    cp.ID_gt: gt if signed else smt.UGT,
                    cp.ID_ge: ge if signed else smt.UGE,
                }
                return comparisons[op](*values)
            case cp.ID_minus:
                return sub(*values)
            case cp.ID_unary_minus:
                return -values[0]
            case cp.ID_div | cp.ID_mod:
                # The quotient rounds towards zero and the remainder has the sign
                # of the dividend. Division by zero gives an arbitrary value.
                if typ.id() == cp.ID_signedbv:
                    divide = truediv if op == cp.ID_div else smt.SRem
                elif typ.id() == cp.ID_unsignedbv:
                    divide = smt.UDiv if op == cp.ID_div else smt.URem
                else:
                    raise NotImplementedError(f"EBMC expression {op} of {typ.id()}")
                if self.const_int(args[1]):
                    return divide(*values)
                return smt.If(values[1] == 0, self.choice(expr), divide(*values))
            case cp.ID_plus | cp.ID_mult | cp.ID_bitand | cp.ID_bitor | cp.ID_bitxor:
                operators = {
                    cp.ID_plus: add,
                    cp.ID_mult: mul,
                    cp.ID_bitand: and_,
                    cp.ID_bitor: or_,
                    cp.ID_bitxor: xor,
                }
                return reduce(operators[op], values)
            case cp.ID_bitnot:
                return ~values[0]
            case cp.ID_typecast:
                return self.cast(values[0], args[0].type(), typ)
            case cp.ID_concatenation:
                parts = [
                    self.cast(value, arg.type(), cp.unsignedbv_typet(1))
                    if smt.is_bool(value)
                    else value
                    for value, arg in zip(values, args)
                ]
                if not parts:
                    raise NotImplementedError(
                        f"empty EBMC concatenation {expr.pretty()}"
                    )
                return parts[0] if len(parts) == 1 else smt.Concat(*parts)
            case cp.ID_extractbit | cp.ID_extractbits:
                return self.extract(expr, args, values)
        raise NotImplementedError(f"EBMC expression {op} of type {typ.id()}")

    def cast(self, value: smt.ExprRef, src: cp.typet, dst: cp.typet) -> smt.ExprRef:
        target = self.sort(dst)
        signed = src.id() == self.cp.ID_signedbv
        if value.sort() == target:
            return value
        if target == smt.BoolSort():
            return smt.Distinct(value, 0)
        if isinstance(target, smt.BitVecSortRef):
            if smt.is_bool(value):
                return smt.If(value, target.cast(1), target.cast(0))
            if isinstance(value, smt.BitVecRef):
                return _resize(value, target.size(), signed)
            if smt.is_int(value):
                return smt.Int2BV(value, target.size())
        if target == smt.IntSort() and isinstance(value, smt.BitVecRef):
            return smt.BV2Int(value, is_signed=signed)
        raise NotImplementedError(f"EBMC cast from {src} to {dst}")

    def extract(
        self, expr: cp.exprt, args: list[cp.exprt], values: list[smt.ExprRef]
    ) -> smt.ExprRef:
        """Lower constant slices to bitvectors and bit selects to Booleans."""
        source, index = values
        assert isinstance(source, smt.BitVecRef)
        offset = self.const_int(args[1])
        if expr.id() == self.cp.ID_extractbits:
            result_sort = self.sort(expr.type())
            if not isinstance(result_sort, smt.BitVecSortRef):
                raise NotImplementedError(f"EBMC slice {expr.pretty()}")
            width = result_sort.size()
            if offset is None or width <= 0 or not 0 <= offset <= source.size() - width:
                raise NotImplementedError(f"EBMC slice {expr.pretty()}")
            return smt.Extract(offset + width - 1, offset, source)
        if offset is not None and 0 <= offset < source.size():
            return smt.Extract(offset, offset, source) == 1

        # Use a per-frame choice when the index is outside the vector.
        value = self.choice(expr)
        if offset is None:
            if smt.is_bool(index):
                index = self.cast(index, args[1].type(), self.cp.unsignedbv_typet(1))
            if isinstance(index, smt.BitVecRef):
                signed = args[1].type().id() == self.cp.ID_signedbv
                # Leave room for the sign bit when comparing against a valid offset.
                min_width = (source.size() - 1).bit_length() + int(signed)
                index = _resize(index, max(index.size(), min_width), signed)
            elif not smt.is_int(index):
                raise NotImplementedError(f"EBMC bit-select index {args[1].pretty()}")
            for bit in range(source.size()):
                value = smt.If(index == bit, smt.Extract(bit, bit, source) == 1, value)
        return value
