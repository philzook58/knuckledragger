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
- ``Int`` is an ``i64``. Arithmetic traps on overflow, and ``div``/``mod`` trap
  on a zero divisor (z3 leaves that case unspecified). A trap means "no answer",
  never a wrong one.
- An algebraic datatype is a Wasm GC struct type with a final subtype per
  constructor: constructors are ``struct.new``, recognizers ``ref.test``,
  accessors ``struct.get`` after a ``ref.cast`` that traps on the wrong
  constructor (z3 leaves that case unspecified). A field update is a
  ``struct.new`` copying the other fields, or the value itself if another
  constructor built it. ``==`` is a generated structural equality. Datatype
  values cannot be passed to or from Python.
- A datatype with one constructor is unboxed: its value is its fields, flattened
  into several wasm values, in parameters, multi-value results, locals and the
  fields of other structs. Nothing is allocated.
- A function symbol with a ``kd.define`` definition becomes a wasm function.
  Recursive calls in tail position become ``return_call``, so tail recursion
  runs as a loop.
"""

import functools

import z3

import kdrag as kd
import kdrag.smt as smt


def wasm_type(sort: smt.SortRef) -> str:
    """The wasm value type that holds values of ``sort``."""
    if sort == smt.BoolSort():
        return "i32"
    if sort == smt.IntSort():
        return "i64"
    if isinstance(sort, smt.BitVecSortRef) and sort.size() <= 64:
        return "i32" if sort.size() <= 32 else "i64"
    if isinstance(sort, smt.DatatypeSortRef):
        assert not _is_unboxed(sort), f"{sort} is several wasm values"
        return f"(ref {_type_name(sort)})"
    raise NotImplementedError(f"no wasm representation for sort {sort}")


def _is_unboxed(sort: smt.SortRef) -> bool:
    """A datatype with one constructor, held as its fields."""
    return isinstance(sort, smt.DatatypeSortRef) and sort.num_constructors() == 1


def _leaves(sort: smt.SortRef) -> list[smt.SortRef]:
    """The sorts of the wasm values that hold a value of ``sort``. Terminates:
    a datatype can only contain itself through one with several constructors."""
    if not _is_unboxed(sort):
        return [sort]
    assert isinstance(sort, smt.DatatypeSortRef)
    constructor = sort.constructor(0)
    return [
        leaf
        for j in range(constructor.arity())
        for leaf in _leaves(constructor.domain(j))
    ]


@functools.cache  # z3 sort comparisons are slow; this runs once per shared term
def wasm_types(sort: smt.SortRef) -> list[str]:
    """The wasm value types that hold values of ``sort``."""
    return [wasm_type(leaf) for leaf in _leaves(sort)]


def _fields(constructor: smt.FuncDeclRef, j: int) -> range:
    """The wasm fields (or values) of ``constructor`` that hold its field ``j``."""
    start = sum(len(wasm_types(constructor.domain(k))) for k in range(j))
    return range(start, start + len(wasm_types(constructor.domain(j))))


def _results(types: list[str]) -> str:
    """A result clause, e.g. `` (result i64 i32)``."""
    return f" (result{''.join(' ' + typ for typ in types)})"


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


def _escape(name: str) -> str:
    """``name`` with ``~ . < >`` and the characters WAT forbids written as ``~hex~``.

    Different names stay different, and the result never contains ``.``: every
    identifier the compiler makes up has one, so it cannot meet an escaped name.
    ``<`` and ``>`` are left free to bracket the parts of a sort's name.
    """
    return "".join(
        c if c.isascii() and (c.isalnum() or c in _NAME_CHARS) else f"~{ord(c):x}~"
        for c in name
    )


_NAME_CHARS = "!#$%&'*+-/:=?@\\^_`|"  # WAT identifier characters, but . ~ < >


def _identifier(name: str) -> str:
    """The WAT identifier for a z3 name."""
    return "$" + _escape(name)


def _sort_key(sort: smt.SortRef) -> str:
    """A name for ``sort`` in WAT identifiers: a datatype's escaped name, or for a
    built-in sort one starting with ``.``, which escaped names never contain."""
    if isinstance(sort, smt.DatatypeSortRef):
        return _escape(sort.name())
    if sort == smt.BoolSort():
        return ".bool"
    if sort == smt.IntSort():
        return ".int"
    if isinstance(sort, smt.BitVecSortRef):
        return f".bv{sort.size()}"
    raise NotImplementedError(f"no wasm representation for sort {sort}")


def _type_name(sort: smt.SortRef) -> str:
    """The wasm type of a datatype sort, e.g. ``$List``."""
    return "$" + _sort_key(sort)


def _struct(sort: smt.DatatypeSortRef, constructor: smt.FuncDeclRef) -> str:
    """The struct type of one constructor of a datatype, e.g. ``$List.Cons``."""
    return f"{_type_name(sort)}.{_escape(constructor.name())}"


def _eq_name(sort: smt.DatatypeSortRef) -> str:
    """The structural equality function of a datatype, e.g. ``$eq.List``."""
    return f"$eq.{_sort_key(sort)}"


def _all(codes: list[str]) -> str:
    """The conjunction of ``i32`` conditions, evaluated left to right until one fails."""
    code = "(i32.const 1)"
    for i, same in enumerate(reversed(codes)):
        code = (
            same
            if i == 0
            else f"(if (result i32) {same} (then {code}) (else (i32.const 0)))"
        )
    return code


def _same(sort: smt.SortRef, x: str, y: str, last: bool) -> str:
    """``x == y`` on ``sort``. The ``last`` comparison of an equality is a tail call."""
    if isinstance(sort, smt.DatatypeSortRef):
        return f"({'return_call' if last else 'call'} {_eq_name(sort)} {x} {y})"
    return f"({wasm_type(sort)}.eq {x} {y})"


def _equality(sort: smt.DatatypeSortRef) -> str:
    """Structural equality on ``sort``: ``ref.eq`` would compare pointers.

    Equal values are built by the same constructor from equal fields. The last
    field is compared by a tail call, so equality of lists runs as a loop. Values
    are immutable, so one reference is equal to itself: shared parts are skipped.
    An unboxed value is equal to another when their wasm values are.
    """
    if _is_unboxed(sort):
        leaves = _leaves(sort)
        params = " ".join(
            f"(param ${v}{k} {wasm_type(leaf)})"
            for v in "xy"
            for k, leaf in enumerate(leaves)
        )
        code = _all(
            [
                _same(
                    leaf,
                    f"(local.get $x{k})",
                    f"(local.get $y{k})",
                    k == len(leaves) - 1,
                )
                for k, leaf in enumerate(leaves)
            ]
        )
        return f"  (func {_eq_name(sort)} {params} (result i32)\n    {code})"
    code = "unreachable"  # every value is built by one of the constructors
    for i in reversed(range(sort.num_constructors())):
        constructor = sort.constructor(i)
        struct = _struct(sort, constructor)
        same = []
        for j in range(constructor.arity()):
            x, y = (
                " ".join(
                    f"(struct.get {struct} {k} (ref.cast (ref {struct}) (local.get {v})))"
                    for k in _fields(constructor, j)
                )
                for v in ("$x", "$y")
            )
            same.append(
                _same(constructor.domain(j), x, y, j == constructor.arity() - 1)
            )
        fields = _all(same)
        is_x, is_y = (
            f"(ref.test (ref {struct}) (local.get {v}))" for v in ("$x", "$y")
        )
        code = (
            f"(if (result i32) {is_x}"
            f" (then (if (result i32) {is_y} (then {fields}) (else (i32.const 0))))"
            f" (else {code}))"
        )
    same_ref = "(ref.eq (local.get $x) (local.get $y))"
    code = f"(if (result i32) {same_ref} (then (i32.const 1)) (else {code}))"
    typ = wasm_type(sort)
    return f"  (func {_eq_name(sort)} (param $x {typ}) (param $y {typ}) (result i32)\n    {code})"


def _types(sort: smt.DatatypeSortRef) -> list[str]:
    """An abstract struct type for ``sort``, and a final subtype per constructor;
    none for an unboxed sort."""
    if _is_unboxed(sort):
        return []
    name = _type_name(sort)
    lines = [f"(type {name} (sub (struct)))"]
    for i in range(sort.num_constructors()):
        constructor = sort.constructor(i)
        fields = "".join(
            f" (field {typ})"
            for j in range(constructor.arity())
            for typ in wasm_types(constructor.domain(j))
        )
        lines.append(
            f"(type {_struct(sort, constructor)} (sub final {name} (struct{fields})))"
        )
    return lines


class _Module:
    """The wasm functions needed so far, one per defined function symbol."""

    def __init__(self) -> None:
        self.names: dict[smt.FuncDeclRef, str] = {}
        self.pending: list[smt.FuncDeclRef] = []
        self.functions: list[str] = []
        self.used_names: set[str] = set()
        self.definitions: list[kd.kernel.Unfolding] = []
        self.datatypes: dict[str, smt.DatatypeSortRef] = {}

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

    def use_sort(self, sort: smt.SortRef) -> None:
        """Record a datatype sort, and the datatypes its fields mention."""
        if not isinstance(sort, smt.DatatypeSortRef):
            return
        name = _sort_key(sort)
        if name in self.datatypes:
            if self.datatypes[name] != sort:
                raise NotImplementedError(f"two different datatypes named {sort}")
            return
        self.datatypes[name] = sort
        for i in range(sort.num_constructors()):
            constructor = sort.constructor(i)
            for j in range(constructor.arity()):
                self.use_sort(constructor.domain(j))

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
        datatypes = list(self.datatypes.values())
        types = [line for sort in datatypes for line in _types(sort)]
        # One recursive group, so datatypes may mention each other.
        rec = "\n  (rec\n    " + "\n    ".join(types) + ")" if types else ""
        functions = [_equality(sort) for sort in datatypes] + self.functions
        return "(module" + rec + runtime + "\n" + "\n".join(functions) + ")\n"


class _Function:
    """Compiles the body of one wasm function."""

    def __init__(self, module: _Module, params: list[smt.ExprRef]) -> None:
        self.module = module
        self.params = params
        self.env: dict[int, list[str]] = {}  # term id -> the locals holding its value
        self.uses: dict[int, int] = {}  # term id -> number of parents
        self.locals: list[tuple[str, str]] = []
        self.counter = 0
        for index, param in enumerate(params):
            assert smt.is_const(param), f"parameter {param} is not a constant"
            module.use_sort(param.sort())
            name = f"$p{index}_{_identifier(param.decl().name())[1:]}"
            types = wasm_types(param.sort())
            self.env[param.get_id()] = (
                [name]
                if len(types) == 1
                else [f"{name}.{k}" for k in range(len(types))]
            )

    def compile(self, name: str, body: smt.ExprRef, export: str | None) -> str:
        """The text of the whole function."""
        self.count_uses(body)
        result = self.expr(body, tail=True)
        params = " ".join(
            f"(param {local} {typ})"
            for param in self.params
            for local, typ in zip(self.env[param.get_id()], wasm_types(param.sort()))
        )
        locals_ = " ".join(f"(local {local} {typ})" for local, typ in self.locals)
        exported = f' (export "{export}")' if export is not None else ""
        lines = [
            f"  (func {name}{exported} {params}{_results(wasm_types(body.sort()))} {locals_}",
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
                self.module.use_sort(subterm.sort())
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
            return " ".join(f"(local.get {local})" for local in self.env[key])
        if (
            tail
            or self.uses.get(key, 0) < 2
            or not smt.is_app(term)
            or term.num_args() == 0
        ):
            return self.compute(term, tail)
        types = wasm_types(term.sort())
        if len(types) != 1:
            code = self.bind(term)
            return " ".join(
                [code] + [f"(local.get {local})" for local in self.env[key]]
            )
        code = self.compute(term, tail)
        local = self.fresh_local(types[0])
        self.env[key] = [local]
        return f"(local.tee {local} {code})"

    def bind(self, term: smt.ExprRef) -> str:
        """Code that puts the value of ``term`` in locals, recorded in ``env``;
        none if it is there already."""
        key = term.get_id()
        if key in self.env:
            return ""
        code = self.compute(term, False)
        self.env[key] = [self.fresh_local(typ) for typ in wasm_types(term.sort())]
        return " ".join(
            [code] + [f"(local.set {local})" for local in reversed(self.env[key])]
        )

    def compute(self, term: smt.ExprRef, tail: bool) -> str:
        """Dispatch on the operator of ``term``."""
        if not smt.is_app(term):
            raise NotImplementedError(f"cannot compile {term}")
        decl, kind, args = term.decl(), term.decl().kind(), term.children()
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
                f"(if{_results(wasm_types(term.sort()))} {self.expr(cond)}"
                f" (then {self.branch(then, tail)}) (else {self.branch(else_, tail)}))"
            )
        if kind in _DATATYPE_OPS:
            return self.datatype(term, kind, args)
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
        if kind == z3.Z3_OP_EQ:
            return self.equal(args[0], args[1])
        if kind == z3.Z3_OP_DISTINCT:
            if len(args) > 2:
                for arg in args:
                    self.keep(arg)
            code = "(i32.const 1)"
            for i in range(len(args)):
                for j in range(i + 1, len(args)):
                    code = f"(i32.and {code} (i32.eqz {self.equal(args[i], args[j])}))"
            return code
        if kind in _BV_COMPARE:
            op, signed = _BV_COMPARE[kind]
            typ = wasm_type(args[0].sort())
            return f"({typ}.{op} {self.operand(args[0], signed)} {self.operand(args[1], signed)})"
        if kind in _INT_COMPARE:
            return (
                f"(i64.{_INT_COMPARE[kind]} {self.expr(args[0])} {self.expr(args[1])})"
            )
        raise NotImplementedError(f"cannot compile {term}")

    def equal(self, a: smt.ExprRef, b: smt.ExprRef) -> str:
        """``a == b``: an instruction, or the structural equality of a datatype."""
        sort = a.sort()
        if isinstance(sort, smt.DatatypeSortRef):
            return f"(call {_eq_name(sort)} {self.expr(a)} {self.expr(b)})"
        return f"({wasm_type(sort)}.eq {self.expr(a)} {self.expr(b)})"

    def datatype(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a constructor, recognizer, accessor or field update. A wrong-constructor access traps."""
        decl = term.decl()
        if kind == z3.Z3_OP_DT_CONSTRUCTOR:
            fields = " ".join(self.expr(arg) for arg in args)
            if _is_unboxed(term.sort()):
                return fields
            return f"(struct.new {_struct(term.sort(), decl)} {fields})"
        sort = args[0].sort()
        if _is_unboxed(sort):
            return self.unboxed(term, kind, args)
        if kind == z3.Z3_OP_DT_UPDATE_FIELD:
            # z3: a value built by the field's constructor, with that field
            # replaced; a value built by another constructor, unchanged.
            accessor = decl.params()[0]
            i, j = next(
                (i, j)
                for i in range(sort.num_constructors())
                for j in range(sort.constructor(i).arity())
                if sort.accessor(i, j).eq(accessor)
            )
            struct = _struct(sort, sort.constructor(i))
            self.keep(args[0])
            value = self.expr(args[0])  # always runs: later uses read its local
            saved = dict(self.env)
            fields = [
                self.expr(args[1])
                if k == j
                else self.field(struct, _fields(sort.constructor(i), k), args[0])
                for k in range(sort.constructor(i).arity())
            ]
            self.env = saved
            return (
                f"(if (result {wasm_type(sort)}) (ref.test (ref {struct}) {value})"
                f" (then (struct.new {struct} {' '.join(fields)})) (else {self.expr(args[0])}))"
            )
        for i in range(sort.num_constructors()):
            constructor = sort.constructor(i)
            struct = _struct(sort, constructor)
            if kind != z3.Z3_OP_DT_ACCESSOR and sort.recognizer(i).eq(decl):
                return f"(ref.test (ref {struct}) {self.expr(args[0])})"
            for j in range(constructor.arity()):
                if kind == z3.Z3_OP_DT_ACCESSOR and sort.accessor(i, j).eq(decl):
                    wasm_fields = _fields(constructor, j)
                    if len(wasm_fields) > 1:
                        self.keep(args[0])
                    return self.field(struct, wasm_fields, args[0])
        raise NotImplementedError(f"cannot compile {term}")

    def field(self, struct: str, wasm_fields: range, value: smt.ExprRef) -> str:
        """Read ``wasm_fields`` of ``value``, built by the constructor ``struct``."""
        return " ".join(
            f"(struct.get {struct} {k} (ref.cast (ref {struct}) {self.expr(value)}))"
            for k in wasm_fields
        )

    def unboxed(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """A recognizer, accessor or field update on an unboxed value, from its locals."""
        if kind in (z3.Z3_OP_DT_RECOGNISER, z3.Z3_OP_DT_IS):
            return "(i32.const 1)"  # only one constructor
        constructor = args[0].sort().constructor(0)
        accessor = decl = term.decl()
        if kind == z3.Z3_OP_DT_UPDATE_FIELD:
            accessor = decl.params()[0]
        j = next(
            j
            for j in range(constructor.arity())
            if args[0].sort().accessor(0, j).eq(accessor)
        )
        code = self.bind(args[0])
        values = [f"(local.get {local})" for local in self.env[args[0].get_id()]]
        wasm_fields = _fields(constructor, j)
        if kind == z3.Z3_OP_DT_ACCESSOR:
            return " ".join([code] + values[wasm_fields.start : wasm_fields.stop])
        values[wasm_fields.start : wasm_fields.stop] = [self.expr(args[1])]
        return " ".join([code] + values)

    def bitvec(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a ``BitVec`` term."""
        width, typ = bit_width(term.sort()), wasm_type(term.sort())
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
            code = f"(call ${op}.{typ} {self.operand(args[0], signed)} {self.operand(args[1], signed)})"
            return self.mask(code, width, typ)
        if kind in _BV_SHIFT_RUNTIME:
            op, signed = _BV_SHIFT_RUNTIME[kind]
            code = (
                f"(call ${op}.{typ} {self.operand(args[0], signed)}"
                f" {self.expr(args[1])} ({typ}.const {width}))"
            )
            return self.mask(code, width, typ)
        if kind == z3.Z3_OP_CONCAT:
            code = self.convert(self.expr(args[0]), wasm_type(args[0].sort()), typ)
            for arg in args[1:]:
                part = self.convert(self.expr(arg), wasm_type(arg.sort()), typ)
                code = f"({typ}.or ({typ}.shl {code} ({typ}.const {bit_width(arg.sort())})) {part})"
            return code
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
            return f"(call $int.neg {self.expr(args[0])})"
        if kind == z3.Z3_OP_BV2INT:
            source_width = bit_width(args[0].sort())
            code = self.convert(self.expr(args[0]), wasm_type(args[0].sort()), "i64")
            return f"(call $bv64.to_int {code})" if source_width == 64 else code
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


def _runtime(typ: str) -> str:
    """Helpers giving z3's total semantics to division, remainder and shifts."""
    bits = _container_bits(typ)
    minimum = -(1 << (bits - 1))
    return f"""
  (func $udiv.{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then ({typ}.const -1))
      (else ({typ}.div_u (local.get $x) (local.get $y)))))
  (func $urem.{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (local.get $x))
      (else ({typ}.rem_u (local.get $x) (local.get $y)))))
  (func $sdiv.{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (select ({typ}.const 1) ({typ}.const -1) ({typ}.lt_s (local.get $x) ({typ}.const 0))))
      (else
        (if (result {typ})
          (i32.and ({typ}.eq (local.get $x) ({typ}.const {minimum}))
                   ({typ}.eq (local.get $y) ({typ}.const -1)))
          (then (local.get $x))
          (else ({typ}.div_s (local.get $x) (local.get $y)))))))
  (func $srem.{typ} (param $x {typ}) (param $y {typ}) (result {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (local.get $x))
      (else ({typ}.rem_s (local.get $x) (local.get $y)))))
  (func $smod.{typ} (param $x {typ}) (param $y {typ}) (result {typ}) (local $r {typ})
    (if (result {typ}) ({typ}.eqz (local.get $y))
      (then (local.get $x))
      (else
        (local.set $r ({typ}.rem_s (local.get $x) (local.get $y)))
        (if (result {typ})
          (i32.and ({typ}.ne (local.get $r) ({typ}.const 0))
                   ({typ}.lt_s ({typ}.xor (local.get $r) (local.get $y)) ({typ}.const 0)))
          (then ({typ}.add (local.get $r) (local.get $y)))
          (else (local.get $r))))))
  (func $shl.{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (if (result {typ}) ({typ}.ge_u (local.get $y) (local.get $width))
      (then ({typ}.const 0))
      (else ({typ}.shl (local.get $x) (local.get $y)))))
  (func $lshr.{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (if (result {typ}) ({typ}.ge_u (local.get $y) (local.get $width))
      (then ({typ}.const 0))
      (else ({typ}.shr_u (local.get $x) (local.get $y)))))
  (func $ashr.{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    ({typ}.shr_s (local.get $x)
      (select ({typ}.const {bits - 1}) (local.get $y) ({typ}.ge_u (local.get $y) (local.get $width)))))
  (func $rotl.{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (local.set $y ({typ}.rem_u (local.get $y) (local.get $width)))
    ({typ}.or ({typ}.shl (local.get $x) (local.get $y))
              ({typ}.shr_u (local.get $x) ({typ}.sub (local.get $width) (local.get $y)))))
  (func $rotr.{typ} (param $x {typ}) (param $y {typ}) (param $width {typ}) (result {typ})
    (local.set $y ({typ}.rem_u (local.get $y) (local.get $width)))
    ({typ}.or ({typ}.shr_u (local.get $x) (local.get $y))
              ({typ}.shl (local.get $x) ({typ}.sub (local.get $width) (local.get $y)))))"""


_INT_RUNTIME = """
  (func $int.add (param $x i64) (param $y i64) (result i64) (local $r i64)
    (local.set $r (i64.add (local.get $x) (local.get $y)))
    (if (i64.lt_s (i64.and (i64.xor (local.get $x) (local.get $r))
                           (i64.xor (local.get $y) (local.get $r))) (i64.const 0))
      (then unreachable))
    (local.get $r))
  (func $int.sub (param $x i64) (param $y i64) (result i64) (local $r i64)
    (local.set $r (i64.sub (local.get $x) (local.get $y)))
    (if (i64.lt_s (i64.and (i64.xor (local.get $x) (local.get $y))
                           (i64.xor (local.get $x) (local.get $r))) (i64.const 0))
      (then unreachable))
    (local.get $r))
  (func $int.neg (param $x i64) (result i64)
    (if (i64.eq (local.get $x) (i64.const -9223372036854775808)) (then unreachable))
    (i64.sub (i64.const 0) (local.get $x)))
  (func $int.mul (param $x i64) (param $y i64) (result i64) (local $r i64)
    (local.set $r (i64.mul (local.get $x) (local.get $y)))
    ;; div_s itself traps for r = MIN, x = -1, which is an overflow too.
    (if (i64.ne (local.get $x) (i64.const 0))
      (then (if (i64.ne (i64.div_s (local.get $r) (local.get $x)) (local.get $y))
              (then unreachable))))
    (local.get $r))
  (func $int.div (param $a i64) (param $b i64) (result i64) (local $q i64)
    (if (i64.eqz (local.get $b)) (then unreachable))
    (local.set $q (i64.div_s (local.get $a) (local.get $b)))
    (if (result i64) (i64.lt_s (i64.rem_s (local.get $a) (local.get $b)) (i64.const 0))
      (then (if (result i64) (i64.gt_s (local.get $b) (i64.const 0))
              (then (i64.sub (local.get $q) (i64.const 1)))
              (else (i64.add (local.get $q) (i64.const 1)))))
      (else (local.get $q))))
  (func $int.mod (param $a i64) (param $b i64) (result i64) (local $r i64)
    (if (i64.eqz (local.get $b)) (then unreachable))
    (local.set $r (i64.rem_s (local.get $a) (local.get $b)))
    (if (result i64) (i64.lt_s (local.get $r) (i64.const 0))
      (then (if (result i64) (i64.gt_s (local.get $b) (i64.const 0))
              (then (i64.add (local.get $r) (local.get $b)))
              (else (i64.sub (local.get $r) (local.get $b)))))
      (else (local.get $r))))
  (func $bv64.to_int (param $x i64) (result i64)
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
    z3.Z3_OP_ADD: "$int.add",
    z3.Z3_OP_SUB: "$int.sub",
    z3.Z3_OP_MUL: "$int.mul",
    z3.Z3_OP_IDIV: "$int.div",
    z3.Z3_OP_MOD: "$int.mod",
}
_DATATYPE_OPS = (
    z3.Z3_OP_DT_CONSTRUCTOR,
    z3.Z3_OP_DT_IS,
    z3.Z3_OP_DT_RECOGNISER,
    z3.Z3_OP_DT_ACCESSOR,
    z3.Z3_OP_DT_UPDATE_FIELD,
)
