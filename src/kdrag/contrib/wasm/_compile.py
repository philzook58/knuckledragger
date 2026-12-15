"""Translate Knuckledragger terms to WebAssembly text (WAT).

The compiler is one recursive walk, ``_Function.expr``, emitting WAT's folded
form ``(op arg1 arg2)``: the walk's post-order is the stack machine's order, so
the stack needs no bookkeeping. Parameters are locals. A term z3 shares (its
terms are DAGs) gets a local at its first use, ``(local.tee $t e)``, and is
``(local.get $t)`` after that; without this, code size is exponential in the
sharing depth. A local first set inside a branch or a short-circuited argument
is forgotten after it, since that code may not have run. Optimizing is left to
wasmtime.

Representation:

- ``Bool`` is an ``i32`` holding 0 or 1.
- ``BitVec(w)`` is an ``i32`` (w <= 32) or ``i64`` (w <= 64) whose bits above
  ``w`` are zero. Every operation masks its result back to ``w`` bits; signed
  operations sign-extend their operands first.
- ``BitVec(128)`` is a ``v128``. Only operations that are one instruction
  compile: bitwise ``&``/``|``/``^``/``~``, ``==``, whole-lane ``Extract`` and
  equal-width lane ``Concat``, and the intrinsics of ``simd``, whose definitions
  give their meaning and whose calls become their instruction.
- ``Int`` is an ``i64``. Arithmetic traps on overflow, and ``div``/``mod`` trap
  on a zero divisor (z3 leaves that case unspecified). A trap means "no answer",
  never a wrong one.
- A function symbol with a ``kd.define`` definition becomes a wasm function.
  Recursive calls in tail position become ``return_call``, so tail recursion
  runs as a loop.
"""

import re

import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm.simd import INTRINSICS


def wasm_type(sort: smt.SortRef) -> str:
    """The wasm value type that holds values of ``sort``."""
    if sort == smt.BoolSort():
        return "i32"
    if sort == smt.IntSort():
        return "i64"
    if isinstance(sort, smt.BitVecSortRef) and sort.size() <= 64:
        return "i32" if sort.size() <= 32 else "i64"
    if isinstance(sort, smt.BitVecSortRef) and sort.size() == 128:
        return "v128"
    raise NotImplementedError(f"no wasm representation for sort {sort}")


def bit_width(sort: smt.SortRef) -> int:
    """The number of meaningful low bits in the wasm value of ``sort``."""
    if sort == smt.BoolSort():
        return 1
    if sort == smt.IntSort():
        return 64
    assert isinstance(sort, smt.BitVecSortRef)
    return sort.size()


def _container_bits(typ: str) -> int:
    """32 for ``i32``, 64 for ``i64``."""
    return 32 if typ == "i32" else 64


def _identifier(name: str) -> str:
    """A WAT identifier for ``name``: characters WAT forbids become ``_``."""
    return "$" + re.sub(r"[^0-9A-Za-z!#$%&'*+\-./:<=>?@\\^_`|~]", "_", name)


class _Module:
    """The wasm functions needed so far, one per defined function symbol."""

    def __init__(self) -> None:
        self.names: dict[smt.FuncDeclRef, str] = {}
        self.pending: list[smt.FuncDeclRef] = []
        self.functions: list[str] = []
        self.used_names: set[str] = set()
        self.definitions: list[kd.kernel.Unfolding] = []

    def fresh_name(self, name: str) -> str:
        """A function identifier based on ``name`` and not used before."""
        base = _identifier(name)
        candidate, counter = base, 0
        while candidate in self.used_names:
            counter += 1
            candidate = f"{base}_{counter}"
        self.used_names.add(candidate)
        return candidate

    def function_name(self, decl: smt.FuncDeclRef) -> str:
        """The wasm name of a defined function symbol, queuing it for compilation."""
        if decl not in self.names:
            self.names[decl] = self.fresh_name(decl.name())
            self.pending.append(decl)
        return self.names[decl]

    def add_function(
        self,
        name: str,
        params: list[smt.ExprRef],
        body: smt.ExprRef,
        export: str | None = None,
    ) -> None:
        """Compile ``params |-> body`` into the wasm function ``name``."""
        self.functions.append(_Function(self, params).compile(name, body, export))

    def finish(self) -> str:
        """Compile every queued definition and return the module text."""
        while self.pending:
            decl = self.pending.pop()
            definition = kd.kernel.defns[decl]
            self.definitions.append(definition)
            self.add_function(self.names[decl], definition.args, definition.body)
        runtime = _runtime("i32") + _runtime("i64") + _INT_RUNTIME
        return "(module" + runtime + "\n" + "\n".join(self.functions) + ")\n"


class _Function:
    """Compiles the body of one wasm function."""

    def __init__(self, module: _Module, params: list[smt.ExprRef]) -> None:
        self.module = module
        self.params = params
        self.env: dict[int, str] = {}  # term id -> the local holding its value
        self.uses: dict[int, int] = {}  # term id -> number of parents
        self.locals: list[tuple[str, str]] = []
        self.counter = 0
        for index, param in enumerate(params):
            assert smt.is_const(param), f"parameter {param} is not a constant"
            self.env[param.get_id()] = (
                f"$p{index}_{_identifier(param.decl().name())[1:]}"
            )

    def compile(self, name: str, body: smt.ExprRef, export: str | None) -> str:
        """The text of the whole function."""
        self.count_uses(body)
        result = self.expr(body, tail=True)
        params = " ".join(
            f"(param {self.env[param.get_id()]} {wasm_type(param.sort())})"
            for param in self.params
        )
        locals_ = " ".join(f"(local {local} {typ})" for local, typ in self.locals)
        exported = f' (export "{export}")' if export is not None else ""
        lines = [
            f"  (func {name}{exported} {params} (result {wasm_type(body.sort())}) {locals_}",
            f"    {result})",
        ]
        return "\n".join(lines)

    def fresh_local(self, typ: str, hint: str = "t") -> str:
        """A new local of type ``typ``."""
        self.counter += 1
        local = f"${hint}{self.counter}"
        self.locals.append((local, typ))
        return local

    def fresh_label(self, hint: str) -> str:
        """A new block or loop label."""
        self.counter += 1
        return f"${hint}{self.counter}"

    def count_uses(self, term: smt.ExprRef) -> None:
        """Count the parents of each subterm of ``term``; shared ones get a local."""
        todo = [term]
        while todo:
            subterm = todo.pop()
            key = subterm.get_id()
            self.uses[key] = self.uses.get(key, 0) + 1
            if self.uses[key] == 1:
                todo.extend(subterm.children())

    def keep(self, term: smt.ExprRef) -> None:
        """Give ``term`` a local even if it has one parent, because the caller reads it twice."""
        self.uses[term.get_id()] = 2

    def branch(self, term: smt.ExprRef, tail: bool = False) -> str:
        """Code for ``term`` on a path that may not run: the locals it sets are forgotten after it."""
        saved = dict(self.env)
        code = self.expr(term, tail)
        self.env = saved
        return code

    def expr(self, term: smt.ExprRef, tail: bool = False) -> str:
        """A folded WAT expression for ``term``. ``tail``: it is the function's result.

        Code must be generated in the order it runs: the first occurrence of a
        shared subterm stores it with ``local.tee``, later ones ``local.get`` it.
        """
        # The walk recurses in Python: terms nested a few hundred deep hit the
        # recursion limit (from z3 calls it shows as ctypes.ArgumentError). Kept
        # simple on purpose; an explicit stack would lift it if it ever matters.
        key = term.get_id()
        if key in self.env:
            return f"(local.get {self.env[key]})"
        code = self.compute(term, tail)
        if (
            tail
            or self.uses.get(key, 0) < 2
            or not smt.is_app(term)
            or term.num_args() == 0
        ):
            return code
        local = self.fresh_local(wasm_type(term.sort()))
        self.env[key] = local
        return f"(local.tee {local} {code})"

    def compute(self, term: smt.ExprRef, tail: bool) -> str:
        """Dispatch on the operator of ``term``."""
        if not smt.is_app(term):
            raise NotImplementedError(f"cannot compile {term}")
        decl, kind, args = term.decl(), term.decl().kind(), term.children()
        if kind == z3.Z3_OP_UNINTERPRETED and decl in INTRINSICS:
            return f"({INTRINSICS[decl]} {' '.join(self.expr(arg) for arg in args)})"
        if kind == z3.Z3_OP_UNINTERPRETED:
            if decl not in kd.kernel.defns:
                raise NotImplementedError(
                    f"{term} is neither a parameter nor a defined function"
                )
            op = "return_call" if tail else "call"
            name = self.module.function_name(decl)
            return f"({op} {name} {' '.join(self.expr(arg) for arg in args)})"
        if kind == z3.Z3_OP_ITE:
            cond, then, else_ = args
            return (
                f"(if (result {wasm_type(term.sort())}) {self.expr(cond)}"
                f" (then {self.branch(then, tail)}) (else {self.branch(else_, tail)}))"
            )
        sort = term.sort()
        if sort == smt.BoolSort():
            return self.boolean(term, kind, args, tail)
        if isinstance(sort, smt.BitVecSortRef):
            return self.bitvec(term, kind, args)
        if sort == smt.IntSort():
            return self.integer(term, kind, args)
        raise NotImplementedError(f"cannot compile {term} of sort {sort}")

    # Bit tricks on the container type.

    def mask(self, code: str, width: int, typ: str) -> str:
        """Clear the bits of ``code`` above ``width``."""
        return f"({typ}.and {code} ({typ}.const {hex((1 << width) - 1)}))"

    def sign_extend(self, code: str, width: int, typ: str) -> str:
        """Copy bit ``width - 1`` of ``code`` into the bits above it."""
        shift = _container_bits(typ) - width
        return f"({typ}.shr_s ({typ}.shl {code} ({typ}.const {shift})) ({typ}.const {shift}))"

    def convert(self, code: str, source: str, target: str, signed: bool = False) -> str:
        """Move ``code`` between ``i32`` and ``i64``."""
        if source == target:
            return code
        if source == "i32":
            return f"(i64.extend_i32_{'s' if signed else 'u'} {code})"
        return f"(i32.wrap_i64 {code})"

    def operand(self, term: smt.ExprRef, signed: bool) -> str:
        """``term`` ready for a wasm instruction: sign-extended if ``signed``."""
        code = self.expr(term)
        if signed:
            code = self.sign_extend(
                code, bit_width(term.sort()), wasm_type(term.sort())
            )
        return code

    # Sorts.

    def boolean(
        self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef], tail: bool
    ) -> str:
        """Compile a ``Bool`` term."""
        if kind == z3.Z3_OP_TRUE:
            return "(i32.const 1)"
        if kind == z3.Z3_OP_FALSE:
            return "(i32.const 0)"
        if kind == z3.Z3_OP_NOT:
            return f"(i32.eqz {self.expr(args[0])})"
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            if len(args) == 0:
                return f"(i32.const {int(kind == z3.Z3_OP_AND)})"
            # Short-circuit: every argument after the first runs only if the ones before
            # it did not decide the answer, so the locals they set are forgotten after.
            first, *rest = args
            codes = [self.expr(first, tail and not rest)]
            saved = dict(self.env)
            codes += [
                self.expr(arg, tail and i == len(rest) - 1)
                for i, arg in enumerate(rest)
            ]
            self.env = saved
            code = codes[-1]
            for cond in reversed(codes[:-1]):
                if kind == z3.Z3_OP_AND:
                    code = (
                        f"(if (result i32) {cond} (then {code}) (else (i32.const 0)))"
                    )
                else:
                    code = (
                        f"(if (result i32) {cond} (then (i32.const 1)) (else {code}))"
                    )
            return code
        if kind == z3.Z3_OP_IMPLIES:
            return (
                f"(if (result i32) {self.expr(args[0])}"
                f" (then {self.branch(args[1], tail)}) (else (i32.const 1)))"
            )
        if kind == z3.Z3_OP_XOR:
            return f"(i32.xor {self.expr(args[0])} {self.expr(args[1])})"
        if kind in (z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT):
            typ = wasm_type(args[0].sort())
            if typ == "v128":
                if len(args) != 2:
                    raise NotImplementedError(f"cannot compile {term}")
                code = f"(i64x2.all_true (i64x2.eq {self.expr(args[0])} {self.expr(args[1])}))"
                return code if kind == z3.Z3_OP_EQ else f"(i32.eqz {code})"
            if kind == z3.Z3_OP_EQ or len(args) == 2:
                op = "eq" if kind == z3.Z3_OP_EQ else "ne"
                return f"({typ}.{op} {self.expr(args[0])} {self.expr(args[1])})"
            for arg in args:
                self.keep(arg)
            code = "(i32.const 1)"
            for i in range(len(args)):
                for j in range(i + 1, len(args)):
                    code = f"(i32.and {code} ({typ}.ne {self.expr(args[i])} {self.expr(args[j])}))"
            return code
        if kind in _BV_COMPARE and wasm_type(args[0].sort()) == "v128":
            raise NotImplementedError(
                f"cannot compile {term}: only lanewise intrinsics on 128 bits"
            )
        if kind in _BV_COMPARE:
            op, signed = _BV_COMPARE[kind]
            typ = wasm_type(args[0].sort())
            return f"({typ}.{op} {self.operand(args[0], signed)} {self.operand(args[1], signed)})"
        if kind in _INT_COMPARE:
            return (
                f"(i64.{_INT_COMPARE[kind]} {self.expr(args[0])} {self.expr(args[1])})"
            )
        raise NotImplementedError(f"cannot compile {term}")

    def bitvec(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a ``BitVec`` term."""
        width, typ = bit_width(term.sort()), wasm_type(term.sort())
        if typ == "v128":
            return self.vector(term, kind, args)
        if isinstance(term, smt.BitVecNumRef):
            return f"({typ}.const {hex(term.as_long())})"
        if kind in _BV_FOLD:
            op, needs_mask = _BV_FOLD[kind]
            code = self.expr(args[0])
            for arg in args[1:]:
                code = f"({typ}.{op} {code} {self.expr(arg)})"
            return self.mask(code, width, typ) if needs_mask else code
        if kind in (z3.Z3_OP_BNOT, z3.Z3_OP_BNAND, z3.Z3_OP_BNOR, z3.Z3_OP_BXNOR):
            inner = {
                z3.Z3_OP_BNOT: z3.Z3_OP_BOR,
                z3.Z3_OP_BNAND: z3.Z3_OP_BAND,
                z3.Z3_OP_BNOR: z3.Z3_OP_BOR,
                z3.Z3_OP_BXNOR: z3.Z3_OP_BXOR,
            }[kind]
            code = self.bitvec(term, inner, args)
            return f"({typ}.xor {code} ({typ}.const {hex((1 << width) - 1)}))"
        if kind == z3.Z3_OP_BNEG:
            return self.mask(
                f"({typ}.sub ({typ}.const 0) {self.expr(args[0])})", width, typ
            )
        if kind in _BV_BINARY_RUNTIME:
            op, signed = _BV_BINARY_RUNTIME[kind]
            code = f"(call ${op}_{typ} {self.operand(args[0], signed)} {self.operand(args[1], signed)})"
            return self.mask(code, width, typ)
        if kind in _BV_SHIFT_RUNTIME:
            op, signed = _BV_SHIFT_RUNTIME[kind]
            code = (
                f"(call ${op}_{typ} {self.operand(args[0], signed)}"
                f" {self.expr(args[1])} ({typ}.const {width}))"
            )
            return self.mask(code, width, typ)
        if kind == z3.Z3_OP_CONCAT:
            code = self.convert(self.expr(args[0]), wasm_type(args[0].sort()), typ)
            for arg in args[1:]:
                part = self.convert(self.expr(arg), wasm_type(arg.sort()), typ)
                code = f"({typ}.or ({typ}.shl {code} ({typ}.const {bit_width(arg.sort())})) {part})"
            return code
        if kind == z3.Z3_OP_EXTRACT and wasm_type(args[0].sort()) == "v128":
            return self.lane(term, args[0])
        if kind == z3.Z3_OP_EXTRACT:
            _, low = term.params()
            source = wasm_type(args[0].sort())
            code = self.expr(args[0])
            if low:
                code = f"({source}.shr_u {code} ({source}.const {low}))"
            return self.mask(self.convert(code, source, typ), width, typ)
        if kind == z3.Z3_OP_ZERO_EXT:
            return self.convert(self.expr(args[0]), wasm_type(args[0].sort()), typ)
        if kind == z3.Z3_OP_SIGN_EXT:
            source = wasm_type(args[0].sort())
            code = self.convert(
                self.operand(args[0], signed=True), source, typ, signed=True
            )
            return self.mask(code, width, typ)
        if kind in (z3.Z3_OP_ROTATE_LEFT, z3.Z3_OP_ROTATE_RIGHT):
            (amount,) = term.params()
            amount %= width
            if kind == z3.Z3_OP_ROTATE_RIGHT:
                amount = (width - amount) % width
            if amount == 0:
                return self.expr(args[0])
            self.keep(args[0])
            return self.mask(
                f"({typ}.or ({typ}.shl {self.expr(args[0])} ({typ}.const {amount}))"
                f" ({typ}.shr_u {self.expr(args[0])} ({typ}.const {width - amount})))",
                width,
                typ,
            )
        if kind == z3.Z3_OP_REPEAT:
            part_width = bit_width(args[0].sort())
            self.keep(args[0])
            source = wasm_type(args[0].sort())
            code = self.convert(self.expr(args[0]), source, typ)
            for _ in range(width // part_width - 1):
                part = self.convert(self.expr(args[0]), source, typ)
                code = (
                    f"({typ}.or ({typ}.shl {code} ({typ}.const {part_width})) {part})"
                )
            return code
        if kind == z3.Z3_OP_BCOMP:
            source = wasm_type(args[0].sort())
            return f"({source}.eq {self.expr(args[0])} {self.expr(args[1])})"
        if kind == z3.Z3_OP_BREDOR:
            source = wasm_type(args[0].sort())
            return f"({source}.ne {self.expr(args[0])} ({source}.const 0))"
        if kind == z3.Z3_OP_BREDAND:
            source = wasm_type(args[0].sort())
            ones = hex((1 << bit_width(args[0].sort())) - 1)
            return f"({source}.eq {self.expr(args[0])} ({source}.const {ones}))"
        if kind == z3.Z3_OP_INT2BV:
            return self.mask(self.convert(self.expr(args[0]), "i64", typ), width, typ)
        raise NotImplementedError(f"cannot compile {term}")

    def vector(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a ``BitVec(128)`` term: the operations that are one ``v128`` instruction."""
        if isinstance(term, smt.BitVecNumRef):
            value = term.as_long()
            return f"(v128.const i64x2 {hex(value & (2**64 - 1))} {hex(value >> 64)})"
        if kind in _V128_OPS:
            code = self.expr(args[0])
            for arg in args[1:]:
                code = f"(v128.{_V128_OPS[kind]} {code} {self.expr(arg)})"
            return code
        if kind == z3.Z3_OP_BNOT:
            return f"(v128.not {self.expr(args[0])})"
        if kind == z3.Z3_OP_CONCAT:
            # z3 nests Concat; the lanes are its leaves. Popping visits lane 0 first.
            parts, todo = [], [term]
            while todo:
                part = todo.pop()
                if smt.is_app_of(part, z3.Z3_OP_CONCAT):
                    todo.extend(part.children())
                else:
                    parts.append(part)
            width = parts[0].size()
            if width not in (8, 16, 32, 64) or any(p.size() != width for p in parts):
                raise NotImplementedError(
                    f"cannot compile {term}: lanes must have equal width"
                )
            shape = f"i{width}x{128 // width}"
            code = f"({shape}.splat {self.expr(parts[0])})"
            for i, part in enumerate(parts[1:], 1):
                code = f"({shape}.replace_lane {i} {code} {self.expr(part)})"
            return code
        raise NotImplementedError(
            f"cannot compile {term}: only lanewise intrinsics on 128 bits"
        )

    def lane(self, term: smt.ExprRef, vector: smt.ExprRef) -> str:
        """``Extract`` of one whole lane of a ``v128``."""
        high, low = term.params()
        width = high - low + 1
        if width not in (8, 16, 32, 64) or low % width:
            raise NotImplementedError(f"cannot compile {term}: not a whole lane")
        sign = "_u" if width < 32 else ""
        return f"(i{width}x{128 // width}.extract_lane{sign} {low // width} {self.expr(vector)})"

    def integer(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile an ``Int`` term."""
        if isinstance(term, smt.IntNumRef):
            value = term.as_long()
            if not -(1 << 63) <= value < (1 << 63):
                raise NotImplementedError(f"{value} does not fit in i64")
            return f"(i64.const {value})"
        if kind in _INT_FOLD:
            code = self.expr(args[0])
            for arg in args[1:]:
                code = f"(call {_INT_FOLD[kind]} {code} {self.expr(arg)})"
            return code
        if kind == z3.Z3_OP_UMINUS:
            return f"(call $int_neg {self.expr(args[0])})"
        if (
            kind in (z3.Z3_OP_BV2INT, z3.Z3_OP_SBV2INT)
            and bit_width(args[0].sort()) > 64
        ):
            raise NotImplementedError(f"cannot compile {term}")
        if kind == z3.Z3_OP_BV2INT:
            source_width = bit_width(args[0].sort())
            code = self.convert(self.expr(args[0]), wasm_type(args[0].sort()), "i64")
            return f"(call $bv64_to_int {code})" if source_width == 64 else code
        if kind == z3.Z3_OP_SBV2INT:
            source = wasm_type(args[0].sort())
            return self.convert(
                self.operand(args[0], signed=True), source, "i64", signed=True
            )
        raise NotImplementedError(f"cannot compile {term}")


def compile_module(
    entries: dict[str, tuple[list[smt.ExprRef], smt.ExprRef]],
) -> tuple[str, list[kd.kernel.Unfolding]]:
    """WAT for a module exporting ``name`` as ``params |-> body`` for each entry,
    and the definitions whose bodies it compiled."""
    module = _Module()
    for export, (params, body) in entries.items():
        module.add_function(
            module.fresh_name("entry_" + export), list(params), body, export
        )
    return module.finish(), module.definitions


# Op tables and runtime helpers.

_V128_OPS = {z3.Z3_OP_BAND: "and", z3.Z3_OP_BOR: "or", z3.Z3_OP_BXOR: "xor"}


def _runtime(typ: str) -> str:
    """Helpers giving z3's total semantics to division, remainder and shifts."""
    bits = _container_bits(typ)
    minimum = -(1 << (bits - 1))
    return f"""
  (func $udiv_{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then ({typ}.const -1))
      (else ({typ}.div_u (local.get $x) (local.get $y)))))
  (func $urem_{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (local.get $x))
      (else ({typ}.rem_u (local.get $x) (local.get $y)))))
  (func $sdiv_{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (select ({typ}.const 1) ({typ}.const -1) ({typ}.lt_s (local.get $x) ({typ}.const 0))))
      (else
        (if (result {typ})
          (i32.and ({typ}.eq (local.get $x) ({typ}.const {minimum}))
                   ({typ}.eq (local.get $y) ({typ}.const -1)))
          (then (local.get $x))
          (else ({typ}.div_s (local.get $x) (local.get $y)))))))
  (func $srem_{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (local.get $x))
      (else ({typ}.rem_s (local.get $x) (local.get $y)))))
  (func $smod_{typ} (param $x {typ}) (param $y {typ}) (result {typ}) (local $r {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (local.get $x))
      (else
        (local.set $r ({typ}.rem_s (local.get $x) (local.get $y)))
        (if (result {typ})
          (i32.and ({typ}.ne (local.get $r) ({typ}.const 0))
                   ({typ}.lt_s ({typ}.xor (local.get $r) (local.get $y)) ({typ}.const 0)))
          (then ({typ}.add (local.get $r) (local.get $y)))
          (else (local.get $r))))))
  (func $shl_{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (if (result {typ}) ({typ}.ge_u (local.get $y) (local.get $width))
      (then ({typ}.const 0))
      (else ({typ}.shl (local.get $x) (local.get $y)))))
  (func $lshr_{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (if (result {typ}) ({typ}.ge_u (local.get $y) (local.get $width))
      (then ({typ}.const 0))
      (else ({typ}.shr_u (local.get $x) (local.get $y)))))
  (func $ashr_{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    ({typ}.shr_s (local.get $x)
      (select ({typ}.const {bits - 1}) (local.get $y) ({typ}.ge_u (local.get $y) (local.get $width)))))
  (func $rotl_{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (local.set $y ({typ}.rem_u (local.get $y) (local.get $width)))
    ({typ}.or ({typ}.shl (local.get $x) (local.get $y))
              ({typ}.shr_u (local.get $x) ({typ}.sub (local.get $width) (local.get $y)))))
  (func $rotr_{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (local.set $y ({typ}.rem_u (local.get $y) (local.get $width)))
    ({typ}.or ({typ}.shr_u (local.get $x) (local.get $y))
              ({typ}.shl (local.get $x) ({typ}.sub (local.get $width) (local.get $y)))))"""


_INT_RUNTIME = """
  (func $int_add (param $x i64) (param $y i64) (result i64) (local $r i64)
    (local.set $r (i64.add (local.get $x) (local.get $y)))
    (if (i64.lt_s (i64.and (i64.xor (local.get $x) (local.get $r))
                           (i64.xor (local.get $y) (local.get $r))) (i64.const 0))
      (then unreachable))
    (local.get $r))
  (func $int_sub (param $x i64) (param $y i64) (result i64) (local $r i64)
    (local.set $r (i64.sub (local.get $x) (local.get $y)))
    (if (i64.lt_s (i64.and (i64.xor (local.get $x) (local.get $y))
                           (i64.xor (local.get $x) (local.get $r))) (i64.const 0))
      (then unreachable))
    (local.get $r))
  (func $int_neg (param $x i64) (result i64)
    (if (i64.eq (local.get $x) (i64.const -9223372036854775808)) (then unreachable))
    (i64.sub (i64.const 0) (local.get $x)))
  (func $int_mul (param $x i64) (param $y i64) (result i64) (local $r i64)
    (local.set $r (i64.mul (local.get $x) (local.get $y)))
    ;; div_s itself traps for r = MIN, x = -1, which is an overflow too.
    (if (i64.ne (local.get $x) (i64.const 0))
      (then (if (i64.ne (i64.div_s (local.get $r) (local.get $x)) (local.get $y))
              (then unreachable))))
    (local.get $r))
  (func $int_div (param $a i64) (param $b i64) (result i64) (local $q i64)
    (if (i64.eqz (local.get $b)) (then unreachable))
    (local.set $q (i64.div_s (local.get $a) (local.get $b)))
    (if (result i64) (i64.lt_s (i64.rem_s (local.get $a) (local.get $b)) (i64.const 0))
      (then (if (result i64) (i64.gt_s (local.get $b) (i64.const 0))
              (then (i64.sub (local.get $q) (i64.const 1)))
              (else (i64.add (local.get $q) (i64.const 1)))))
      (else (local.get $q))))
  (func $int_mod (param $a i64) (param $b i64) (result i64) (local $r i64)
    (if (i64.eqz (local.get $b)) (then unreachable))
    (local.set $r (i64.rem_s (local.get $a) (local.get $b)))
    (if (result i64) (i64.lt_s (local.get $r) (i64.const 0))
      (then (if (result i64) (i64.gt_s (local.get $b) (i64.const 0))
              (then (i64.add (local.get $r) (local.get $b)))
              (else (i64.sub (local.get $r) (local.get $b)))))
      (else (local.get $r))))
  (func $bv64_to_int (param $x i64) (result i64)
    (if (i64.lt_s (local.get $x) (i64.const 0)) (then unreachable))
    (local.get $x))"""


_BV_BINARY_RUNTIME = {
    z3.Z3_OP_BUDIV: ("udiv", False),
    z3.Z3_OP_BUREM: ("urem", False),
    z3.Z3_OP_BSDIV: ("sdiv", True),
    z3.Z3_OP_BSREM: ("srem", True),
    z3.Z3_OP_BSMOD: ("smod", True),
}
_BV_SHIFT_RUNTIME = {
    z3.Z3_OP_BSHL: ("shl", False),
    z3.Z3_OP_BLSHR: ("lshr", False),
    z3.Z3_OP_BASHR: ("ashr", True),
    z3.Z3_OP_EXT_ROTATE_LEFT: ("rotl", False),
    z3.Z3_OP_EXT_ROTATE_RIGHT: ("rotr", False),
}
_BV_FOLD = {
    z3.Z3_OP_BADD: ("add", True),
    z3.Z3_OP_BSUB: ("sub", True),
    z3.Z3_OP_BMUL: ("mul", True),
    z3.Z3_OP_BAND: ("and", False),
    z3.Z3_OP_BOR: ("or", False),
    z3.Z3_OP_BXOR: ("xor", False),
}
_BV_COMPARE = {
    z3.Z3_OP_ULEQ: ("le_u", False),
    z3.Z3_OP_ULT: ("lt_u", False),
    z3.Z3_OP_UGEQ: ("ge_u", False),
    z3.Z3_OP_UGT: ("gt_u", False),
    z3.Z3_OP_SLEQ: ("le_s", True),
    z3.Z3_OP_SLT: ("lt_s", True),
    z3.Z3_OP_SGEQ: ("ge_s", True),
    z3.Z3_OP_SGT: ("gt_s", True),
}
_INT_COMPARE = {
    z3.Z3_OP_LE: "le_s",
    z3.Z3_OP_LT: "lt_s",
    z3.Z3_OP_GE: "ge_s",
    z3.Z3_OP_GT: "gt_s",
}
_INT_FOLD = {
    z3.Z3_OP_ADD: "$int_add",
    z3.Z3_OP_SUB: "$int_sub",
    z3.Z3_OP_MUL: "$int_mul",
    z3.Z3_OP_IDIV: "$int_div",
    z3.Z3_OP_MOD: "$int_mod",
}
