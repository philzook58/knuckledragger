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
- ``Char`` is an ``i32`` holding a code point, at most ``0x2FFFF`` as in
  SMT-LIB. ``String`` is the sequence of them; a literal is a data segment.
- ``Int`` is an ``i64``. Arithmetic traps on overflow, and ``div``/``mod`` trap
  on a zero divisor (z3 leaves that case unspecified). A trap means "no answer",
  never a wrong one.
- ``Float32`` and ``Float64`` are ``f32`` and ``f64``. Wasm float arithmetic is
  IEEE 754 with subnormals and one rounding mode, to nearest with ties to even,
  so an operation that rounds compiles to one instruction when its rounding
  mode is ``RNE`` (z3py's default) and is refused otherwise.
  ``fp.min``/``fp.max`` use helpers because wasm's ``min``/``max`` propagate
  NaN. ``=`` compares values: every NaN is the
  one z3 NaN, and ``+0`` differs from ``-0``. What z3 leaves unspecified traps:
  ``fp.min``/``fp.max`` of ``+0`` and ``-0``, and ``fp.to_ieee_bv`` of NaN,
  whose bits wasm leaves nondeterministic too. ``fp.rem``, ``fp.fma``,
  ``fp.to_real``, ``fp.roundToIntegral`` and numeric float-to-bitvector
  conversions are not compiled.
- An algebraic datatype is a Wasm GC struct type with a final subtype per
  constructor. A constructor without fields is its number as an ``i31ref``,
  which is not allocated, and its recognizer is ``ref.eq``. Other constructors
  are ``struct.new``, their recognizers ``ref.test``, and
  accessors ``struct.get`` after a ``ref.cast`` that traps on the wrong
  constructor (z3 leaves that case unspecified). A field update is a
  ``struct.new`` copying the other fields, or the value itself if another
  constructor built it.
- A sequence is a Wasm GC array: ``Length`` is ``array.len``, ``Nth`` is
  ``array.get`` (trapping out of range, which z3 leaves unspecified), and
  ``Concat``, ``At`` and ``Extract`` are helpers that copy into a new array.
  ``Contains``, ``SeqMap``, ``SeqMapI`` and ``SeqFoldLeft`` are loops. All but
  ``Contains`` call their function on every element, so they trap if it traps on
  any.
- A function value ``Array(A, B)`` is defunctionalized, as in MLton: a struct
  type per way of building one (``K``, ``Store``, ``Map`` of each function, and
  each lambda in the program, holding the variables it captures), and ``Select``
  is a generated ``$apply`` that dispatches on it. A lambda's body is a wasm
  function.
- ``==`` on a datatype or sequence is structural equality. On function values it
  compares them at the keys of the ``Store``s they are built from, and then
  their defaults: the values at all other keys. A lambda that uses its variable
  ``k`` only to read other arrays, as in ``a[k]``, is like a ``Map`` of them.
  Other lambdas have no default, so ``==`` traps if it needs one. It also traps
  if the defaults differ and the keys may be all there are.
  ``Contains`` compares elements with ``==``, so it can trap too. Heap values
  cannot be passed to or from Python.
- A function symbol with a ``kd.define`` definition becomes a wasm function.
  Recursive calls in tail position become ``return_call``, so tail recursion
  runs as a loop. ``kd.definitions.register_code_definition`` gives another
  equation to compile instead, or one for a symbol without a definition. What
  ``unfold`` uses does not matter.
  A code definition can call its own symbol: the code computes the least fixed
  point of the equations, and the functions themselves are a total solution of
  them, so an answer is always the right one. A useless equation like
  ``f(x) == f(x)`` just runs forever.
"""

import ctypes
from dataclasses import dataclass

import z3

import kdrag as kd
import kdrag.smt as smt


def wasm_type(sort: smt.SortRef) -> str:
    """The wasm value type that holds values of ``sort``."""
    if sort == smt.BoolSort(sort.ctx):
        return "i32"
    if sort == smt.IntSort(sort.ctx):
        return "i64"
    if isinstance(sort, smt.BitVecSortRef) and sort.size() <= 64:
        return "i32" if sort.size() <= 32 else "i64"
    if isinstance(sort, smt.CharSortRef):
        return "i32"
    if isinstance(sort, smt.FPSortRef):
        if (sort.ebits(), sort.sbits()) not in _FLOATS:
            raise NotImplementedError(
                f"no wasm representation for {sort}: only Float32 and Float64"
            )
        return _FLOATS[sort.ebits(), sort.sbits()]
    if isinstance(sort, smt.DatatypeSortRef) and _has_constant(sort):
        return "(ref eq)"  # a struct or an i31, which only have eq in common
    if _is_heap(sort):
        return f"(ref {_type_name(sort)})"
    raise NotImplementedError(f"no wasm representation for sort {sort}")


_FLOATS = {(8, 24): "f32", (11, 53): "f64"}


def _bits_type(typ: str) -> str:
    """The integer type with the bits of float type ``typ``."""
    return "i32" if typ == "f32" else "i64"


def _is_heap(sort: smt.SortRef) -> bool:
    """Datatypes, sequences and functions live on the Wasm GC heap."""
    return isinstance(sort, (smt.DatatypeSortRef, smt.SeqSortRef, smt.ArraySortRef))


def _has_constant(sort: smt.DatatypeSortRef) -> bool:
    """Whether some constructor of ``sort`` has no fields, so is an ``i31``."""
    return any(sort.constructor(i).arity() == 0 for i in range(sort.num_constructors()))


def _constant(i: int) -> str:
    """The ``i``-th constructor of a datatype, when it has no fields."""
    return f"(ref.i31 (i32.const {i}))"


def bit_width(sort: smt.SortRef) -> int:
    """The number of meaningful low bits in the wasm value of ``sort``."""
    if sort == smt.BoolSort(sort.ctx):
        return 1
    if sort == smt.IntSort(sort.ctx):
        return 64
    if isinstance(sort, smt.CharSortRef):
        return 18
    assert isinstance(sort, smt.BitVecSortRef)
    return sort.size()


MAX_CHAR = 0x2FFFF


def _container_bits(typ: str) -> int:
    """32 for ``i32``, 64 for ``i64``."""
    return 32 if typ == "i32" else 64


def _escape(name: str) -> str:
    """``name`` with ``~ . < > *`` and the characters WAT forbids written as ``~hex~``.

    Different names stay different, and the result never contains ``.``: every
    identifier the compiler makes up has one, so it cannot meet an escaped name.
    ``<`` and ``>`` bracket sort names, and ``*`` separates array index sorts.
    """
    return "".join(
        c if c.isascii() and (c.isalnum() or c in _NAME_CHARS) else f"~{ord(c):x}~"
        for c in name
    )


_NAME_CHARS = "!#$%&'+-/:=?@\\^_`|"  # WAT identifier characters except . ~ < > *


def _identifier(name: str) -> str:
    """The WAT identifier for a z3 name."""
    return "$" + _escape(name)


def _sort_key(sort: smt.SortRef) -> str:
    """A name for ``sort`` in WAT identifiers: a datatype's escaped name, or for a
    built-in sort one starting with ``.``, which escaped names never contain."""
    if isinstance(sort, smt.DatatypeSortRef):
        return _escape(sort.name())
    if isinstance(sort, smt.SeqSortRef):
        return f".seq<{_sort_key(sort.basis())}>"
    if isinstance(sort, smt.ArraySortRef):
        domain = "*".join(_sort_key(d) for d in smt.domains(sort))
        return f".array<{domain}><{_sort_key(sort.range())}>"
    if sort == smt.BoolSort(sort.ctx):
        return ".bool"
    if sort == smt.IntSort(sort.ctx):
        return ".int"
    if isinstance(sort, smt.BitVecSortRef):
        return f".bv{sort.size()}"
    if isinstance(sort, smt.CharSortRef):
        return ".char"
    if isinstance(sort, smt.FPSortRef):
        return "." + wasm_type(sort)
    raise NotImplementedError(f"no wasm representation for sort {sort}")


def _type_name(sort: smt.SortRef) -> str:
    """The wasm type of a heap sort, e.g. ``$List`` or ``$.seq<.int>``."""
    return "$" + _sort_key(sort)


def _struct(sort: smt.DatatypeSortRef, constructor: smt.FuncDeclRef) -> str:
    """The struct type of one constructor of a datatype, e.g. ``$List.Cons``."""
    return f"{_type_name(sort)}.{_escape(constructor.name())}"


def _eq_name(sort: smt.SortRef) -> str:
    """The equality function of a heap sort, e.g. ``$eq.List``."""
    return f"$eq.{_sort_key(sort)}"


def _apply_name(sort: smt.SortRef) -> str:
    """The function implementing ``Select`` on an array sort."""
    return f"$apply.{_sort_key(sort)}"


def _same(sort: smt.SortRef, x: str, y: str, tail: bool = False) -> str:
    """Code comparing two values of ``sort``."""
    if _is_heap(sort):
        return f"({'return_call' if tail else 'call'} {_eq_name(sort)} {x} {y})"
    if isinstance(sort, smt.FPSortRef):  # not IEEE equality: see $fp.same
        return (
            f"({'return_call' if tail else 'call'} $fp.same.{wasm_type(sort)} {x} {y})"
        )
    return f"({wasm_type(sort)}.eq {x} {y})"


def _parts(sort: smt.SortRef) -> list[smt.SortRef]:
    """The sorts a heap sort is built from."""
    if isinstance(sort, smt.SeqSortRef):
        return [sort.basis()]
    if isinstance(sort, smt.ArraySortRef):
        return smt.domains(sort) + [sort.range()]
    assert isinstance(sort, smt.DatatypeSortRef)
    return [
        sort.constructor(i).domain(j)
        for i in range(sort.num_constructors())
        for j in range(sort.constructor(i).arity())
    ]


def _equality(sort: smt.DatatypeSortRef) -> str:
    """Structural equality on ``sort``: ``ref.eq`` would compare pointers.

    Equal values are built by the same constructor from equal fields. The last
    field is compared by a tail call, so equality of lists runs as a loop. Values
    are immutable, so one reference is equal to itself: shared parts are skipped.
    """
    # Constants are equal only by ref.eq, below. Otherwise every value is built by
    # one of the constructors with fields.
    code = "(i32.const 0)" if _has_constant(sort) else "unreachable"
    for i in reversed(range(sort.num_constructors())):
        constructor = sort.constructor(i)
        if constructor.arity() == 0:
            continue
        struct = _struct(sort, constructor)
        fields = "(i32.const 1)"
        for j in reversed(range(constructor.arity())):
            field_sort = constructor.domain(j)
            x, y = (
                f"(struct.get {struct} {j} (ref.cast (ref {struct}) (local.get {v})))"
                for v in ("$x", "$y")
            )
            last = j == constructor.arity() - 1
            same = _same(field_sort, x, y, tail=last)
            if not last:
                same = f"(if (result i32) {same} (then {fields}) (else (i32.const 0)))"
            fields = same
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


def _sequence_functions(sort: smt.SeqSortRef) -> list[str]:
    """Structural equality on ``sort``, and the helpers that copy into new arrays."""
    name, typ, key = _type_name(sort), wasm_type(sort), _sort_key(sort)
    x, y = (f"(array.get {name} (local.get {v}) (local.get $i))" for v in ("$x", "$y"))
    same = _same(sort.basis(), x, y)
    return [
        # Values never change, so a reference is equal to itself.
        f"""  (func {_eq_name(sort)} (param $x {typ}) (param $y {typ}) (result i32) (local $i i32)
    (if (ref.eq (local.get $x) (local.get $y)) (then (return (i32.const 1))))
    (if (i32.ne (array.len (local.get $x)) (array.len (local.get $y))) (then (return (i32.const 0))))
    (block $done (loop $next
      (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $x))))
      (if (i32.eqz {same}) (then (return (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $next)))
    (i32.const 1))""",
        # z3's seq.extract: empty unless 0 <= i < |s| and 0 < n; at most |s| - i long.
        f"""  (func $extract.{key} (param $s {typ}) (param $i i64) (param $n i64) (result {typ}) (local $r {typ}) (local $len i64)
    (local.set $len (i64.extend_i32_u (array.len (local.get $s))))
    (if (i32.or (i32.or (i64.lt_s (local.get $i) (i64.const 0)) (i64.ge_s (local.get $i) (local.get $len))) (i64.le_s (local.get $n) (i64.const 0)))
      (then (return (array.new_fixed {name} 0))))
    (if (i64.gt_s (local.get $n) (i64.sub (local.get $len) (local.get $i)))
      (then (local.set $n (i64.sub (local.get $len) (local.get $i)))))
    (local.set $r (array.new {name} (array.get {name} (local.get $s) (i32.wrap_i64 (local.get $i))) (i32.wrap_i64 (local.get $n))))
    (array.copy {name} {name} (local.get $r) (i32.const 0) (local.get $s) (i32.wrap_i64 (local.get $i)) (i32.wrap_i64 (local.get $n)))
    (local.get $r))""",
        # array.new needs an initial element: the first one of a.
        f"""  (func $concat.{key} (param $a {typ}) (param $b {typ}) (result {typ}) (local $r {typ})
    (if (i32.eqz (array.len (local.get $a))) (then (return (local.get $b))))
    (if (i32.eqz (array.len (local.get $b))) (then (return (local.get $a))))
    (local.set $r (array.new {name} (array.get {name} (local.get $a) (i32.const 0)) (i32.add (array.len (local.get $a)) (array.len (local.get $b)))))
    (array.copy {name} {name} (local.get $r) (i32.const 0) (local.get $a) (i32.const 0) (array.len (local.get $a)))
    (array.copy {name} {name} (local.get $r) (array.len (local.get $a)) (local.get $b) (i32.const 0) (array.len (local.get $b)))
    (local.get $r))""",
    ]


def _contains(sort: smt.SeqSortRef) -> str:
    """``Contains`` on ``sort``: is ``t`` equal to the elements of ``s`` from some ``i`` on?"""
    name, typ = _type_name(sort), wasm_type(sort)
    x = f"(array.get {name} (local.get $s) (i32.add (local.get $i) (local.get $j)))"
    y = f"(array.get {name} (local.get $t) (local.get $j))"
    return f"""  (func $contains.{_sort_key(sort)} (param $s {typ}) (param $t {typ}) (result i32) (local $i i32) (local $j i32)
    (loop $next
      (if (i32.gt_u (i32.add (local.get $i) (array.len (local.get $t))) (array.len (local.get $s)))
        (then (return (i32.const 0))))
      (local.set $j (i32.const 0))
      (block $differ (loop $same
        (if (i32.ge_u (local.get $j) (array.len (local.get $t))) (then (return (i32.const 1))))
        (br_if $differ (i32.eqz {_same(sort.basis(), x, y)}))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $same)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $next))
    unreachable)"""


def _map(sort: smt.ArraySortRef, *, indexed: bool = False) -> str:
    """Emit the loop for ``SeqMap`` or ``SeqMapI``."""
    element = sort.domain_n(1) if indexed else sort.domain()
    domain, result = smt.SeqSort(element), smt.SeqSort(sort.range())
    s, r = _type_name(domain), _type_name(result)
    name, start_param, index_arg = "$map", "", ""
    if indexed:
        name, start_param = "$mapi", " (param $start i64)"
        index_arg = (
            " (call $int.add (local.get $start) (i64.extend_i32_u (local.get $i)))"
        )
    f_s_i = f"(call {_apply_name(sort)} (local.get $f){index_arg} (array.get {s} (local.get $s) (local.get $i)))"
    # array.new needs an initial element: the first one of the result.
    return f"""  (func {name}.{_sort_key(sort)} (param $f {wasm_type(sort)}){start_param} (param $s {wasm_type(domain)}) (result {wasm_type(result)}) (local $r {wasm_type(result)}) (local $i i32)
    (if (i32.eqz (array.len (local.get $s))) (then (return (array.new_fixed {r} 0))))
    (local.set $r (array.new {r} {f_s_i} (array.len (local.get $s))))
    (loop $next
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (if (i32.ge_u (local.get $i) (array.len (local.get $s))) (then (return (local.get $r))))
      (array.set {r} (local.get $r) (local.get $i) {f_s_i})
      (br $next))
    unreachable)"""


def _foldl(sort: smt.ArraySortRef) -> str:
    """``SeqFoldLeft`` with a function of ``sort``, from accumulator and element to accumulator."""
    domain = smt.SeqSort(smt.domains(sort)[1])
    s, acc = _type_name(domain), wasm_type(sort.range())
    s_i = f"(array.get {s} (local.get $s) (local.get $i))"
    return f"""  (func $foldl.{_sort_key(sort)} (param $f {wasm_type(sort)}) (param $a {acc}) (param $s {wasm_type(domain)}) (result {acc}) (local $i i32)
    (loop $next
      (if (i32.ge_u (local.get $i) (array.len (local.get $s))) (then (return (local.get $a))))
      (local.set $a (call {_apply_name(sort)} (local.get $f) (local.get $a) {s_i}))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $next))
    unreachable)"""


def _apply(sort: smt.ArraySortRef, lambdas: list["_Lambda"], maps: list["_Map"]) -> str:
    """``Select`` on ``sort``: dispatch on how the function value was built.

    ``K(v)`` is ``v`` everywhere; ``Store(f, k, v)`` is ``v`` at ``k`` and ``f``
    elsewhere; ``Map(g, a, b)`` is ``g`` of ``a`` and ``b`` there; a lambda calls
    its body with the variables it captured. A multi-index array takes one
    parameter per index.
    """
    name, result = _type_name(sort), wasm_type(sort.range())
    domains = smt.domains(sort)
    indices = " ".join(f"(local.get $a{k})" for k in range(len(domains)))

    code = "unreachable"  # every value is built by K, Store, Map or a lambda
    for lam in reversed(lambdas):
        fields = " ".join(_field(lam.struct, j) for j in range(len(lam.captured)))
        call = f"(return_call {lam.function} {fields} {indices})"
        code = _if_built_by(lam.struct, result, call, code)
    for m in maps:
        args = " ".join(
            f"(call {_apply_name(a)} {code_a} {indices})" for a, code_a in m.args
        )
        call = f"(return_call {m.function} {args})"
        code = _if_built_by(m.struct, result, call, code)
    # A Store's fields: the base, one key per index, then the value.
    store = f"{name}.Store"
    base, value = _field(store, 0), _field(store, 1 + len(domains))
    # Compare keys left to right and stop at the first that differs: _same
    # may be a call (datatypes, floats) or trap (functions).
    key_is_a = "(i32.const 1)"
    for k, domain in reversed(list(enumerate(domains))):
        same = _same(domain, _field(store, 1 + k), f"(local.get $a{k})")
        key_is_a = f"(if (result i32) {same} (then {key_is_a}) (else (i32.const 0)))"
    at_store = (
        f"(if (result {result}) {key_is_a} (then {value})"
        f" (else (return_call {_apply_name(sort)} {base} {indices})))"
    )
    code = _if_built_by(store, result, at_store, code)
    code = _if_built_by(f"{name}.K", result, _field(f"{name}.K", 0), code)
    params = "".join(f" (param $a{k} {wasm_type(d)})" for k, d in enumerate(domains))
    return (
        f"  (func {_apply_name(sort)} (param $f (ref {name})){params}"
        f" (result {result})\n    {code})"
    )


def _field(struct: str, j: int) -> str:
    """Field ``j`` of the function value ``$f``, which is a ``struct``."""
    return f"(struct.get {struct} {j} (ref.cast (ref {struct}) (local.get $f)))"


def _if_built_by(struct: str, result: str, then: str, else_: str) -> str:
    """``then`` if the function value ``$f`` is a ``struct``."""
    test = f"(ref.test (ref {struct}) (local.get $f))"
    return f"(if (result {result}) {test} (then {then}) (else {else_}))"


def _default(sort: smt.ArraySortRef, maps: list["_Map"]) -> str:
    """The value of ``$f`` at every key that no ``Store`` in it has. Traps if there is none."""
    name, result = _type_name(sort), wasm_type(sort.range())
    code = "unreachable"
    for m in maps:
        args = " ".join(f"(call $default.{_sort_key(a)} {f})" for a, f in m.args)
        code = _if_built_by(m.struct, result, f"(call {m.function} {args})", code)
    call = f"(return_call $default.{_sort_key(sort)} {_field(f'{name}.Store', 0)})"
    code = _if_built_by(f"{name}.Store", result, call, code)
    code = _if_built_by(f"{name}.K", result, _field(f"{name}.K", 0), code)
    return f"  (func $default.{_sort_key(sort)} (param $f (ref {name})) (result {result})\n    {code})"


def _agree(part: smt.ArraySortRef, sort: smt.ArraySortRef, maps: list["_Map"]) -> str:
    """Are ``$x`` and ``$y`` of ``sort`` equal at every key of the ``Store``s in ``$f``?

    ``$f`` is a part of ``$x`` or ``$y``, of the sort ``part``. Traps on a lambda
    that is not in ``maps``.
    """
    name, typ, domains = _type_name(part), wasm_type(sort), smt.domains(sort)

    def agree(a: smt.ArraySortRef, f: str) -> str:
        return (
            f"$agree.{_sort_key(a)}.{_sort_key(sort)} {f} (local.get $x) (local.get $y)"
        )

    code = "unreachable"
    for m in maps:
        same = "(i32.const 1)"
        for a, f in reversed(m.args):
            same = f"(if (result i32) (call {agree(a, f)}) (then {same}) (else (i32.const 0)))"
        code = _if_built_by(m.struct, "i32", same, code)
    store = f"{name}.Store"
    keys = " ".join(_field(store, 1 + k) for k in range(len(domains)))
    x, y = (f"(call {_apply_name(sort)} (local.get {v}) {keys})" for v in ("$x", "$y"))
    at_store = (
        f"(if (result i32) {_same(sort.range(), x, y)}"
        f" (then (return_call {agree(part, _field(store, 0))})) (else (i32.const 0)))"
    )
    code = _if_built_by(store, "i32", at_store, code)
    code = _if_built_by(f"{name}.K", "i32", "(i32.const 1)", code)
    return (
        f"  (func $agree.{_sort_key(part)}.{_sort_key(sort)} (param $f (ref {name}))"
        f" (param $x {typ}) (param $y {typ}) (result i32)\n    {code})"
    )


def _function_equality(sort: smt.ArraySortRef, maps: list["_Map"]) -> list[str]:
    """Equality of function values: at the keys of their ``Store``s, and by default.

    Any other key has the default value of both. If the defaults differ, there has
    to be such a key: there is if a key sort has more values than fit in memory.
    """
    key, typ = _sort_key(sort), wasm_type(sort)
    # The sorts of the parts that a value can have
    parts = [sort]
    for part in parts:
        for m in maps:
            for a, _ in m.args if m.sort == part else []:
                if not any(a == p for p in parts):
                    parts.append(a)
    x, y = "(local.get $x)", "(local.get $y)"
    same = _same(
        sort.range(), f"(call $default.{key} {x})", f"(call $default.{key} {y})"
    )
    other_key = any(
        d.kind() in (z3.Z3_INT_SORT, z3.Z3_SEQ_SORT)
        or (isinstance(d, smt.BitVecSortRef) and d.size() >= 64)
        for d in smt.domains(sort)
    )
    return [
        *(_agree(part, sort, [m for m in maps if m.sort == part]) for part in parts),
        f"""  (func {_eq_name(sort)} (param $x {typ}) (param $y {typ}) (result i32)
    (if (ref.eq {x} {y}) (then (return (i32.const 1))))
    (if (i32.eqz (call $agree.{key}.{key} {x} {x} {y})) (then (return (i32.const 0))))
    (if (i32.eqz (call $agree.{key}.{key} {y} {x} {y})) (then (return (i32.const 0))))
    (if (result i32) {same} (then (i32.const 1)) (else {"(i32.const 0)" if other_key else "unreachable"})))""",
    ]


def _datatype_types(sort: smt.DatatypeSortRef) -> list[str]:
    """An abstract struct type for ``sort``, and a final subtype per constructor with fields."""
    name = _type_name(sort)
    lines = [f"(type {name} (sub (struct)))"]
    for i in range(sort.num_constructors()):
        constructor = sort.constructor(i)
        if constructor.arity() == 0:
            continue
        fields = "".join(
            f" (field {wasm_type(constructor.domain(j))})"
            for j in range(constructor.arity())
        )
        lines.append(
            f"(type {_struct(sort, constructor)} (sub final {name} (struct{fields})))"
        )
    return lines


def _array_types(
    sort: smt.ArraySortRef, lambdas: list["_Lambda"], maps: list["_Map"]
) -> list[str]:
    """An abstract struct type for a function sort; subtypes for K, Store, and each Map and lambda."""
    name = _type_name(sort)
    lines = [
        f"(type {name} (sub (struct)))",
        f"(type {name}.K (sub final {name} (struct (field {wasm_type(sort.range())}))))",
        f"(type {name}.Store (sub final {name} (struct (field (ref {name}))"
        + "".join(f" (field {wasm_type(d)})" for d in smt.domains(sort))
        + f" (field {wasm_type(sort.range())}))))",
    ]
    for lam in lambdas:
        fields = "".join(f" (field {wasm_type(c.sort())})" for c in lam.captured)
        lines.append(f"(type {lam.struct} (sub final {name} (struct{fields})))")
    for m in maps:
        fields = "".join(f" (field {wasm_type(a)})" for a, _ in m.args)
        lines.append(f"(type {m.struct} (sub final {name} (struct{fields})))")
    return lines


def _string_chars(term: smt.SeqRef) -> tuple[int, ...]:
    """The code points of a string literal."""
    # as_string gives z3's escaped text, where \u{e9} may be one character or six.
    size = z3.Z3_get_string_length(term.ctx_ref(), term.as_ast())
    chars = (ctypes.c_uint * size)()
    z3.Z3_get_string_contents(term.ctx_ref(), term.as_ast(), size, chars)
    return tuple(chars)


def _data(name: str, chars: tuple[int, ...]) -> str:
    """A passive data segment of little-endian ``i32`` code points."""
    text = "".join(f"\\{b:02x}" for c in chars for b in c.to_bytes(4, "little"))
    return f'  (data {name} "{text}")'


@dataclass
class _Lambda:
    """A lambda found while compiling: its closures are ``struct``, its body ``function``."""

    term: smt.QuantifierRef
    captured: list[smt.ExprRef]
    struct: str
    function: str


@dataclass
class _Map:
    """A function value ``$f`` that is ``g(a[k], b[k])`` at ``k``: ``Map(g, a, b)`` or a lambda."""

    sort: smt.ArraySortRef
    struct: str
    function: str  # g, followed by the variables it takes from a lambda
    args: list[tuple[smt.ArraySortRef, str]]  # sorts of a and b, and code for them


class _Module:
    """The wasm functions needed so far, one per defined function symbol."""

    def __init__(self) -> None:
        self.names: dict[smt.FuncDeclRef, str] = {}
        self.pending: list[kd.kernel.Unfolding] = []
        self.functions: list[str] = []
        self.used_names: set[str] = set()
        self.definitions: list[kd.kernel.Unfolding] = []
        self.heap_sorts: dict[str, smt.SortRef] = {}
        self.floats: set[str] = set()  # f32, f64: they need the float helpers
        self.lambdas: dict[tuple[int, tuple[int, ...]], _Lambda] = {}
        self.pending_lambdas: list[_Lambda] = []
        self.maps: dict[smt.FuncDeclRef, _Map] = {}
        self.lambda_maps: list[_Map] = []
        self.strings: dict[tuple[int, ...], str] = {}  # contents -> data segment
        self.sequence_loops: dict[str, str] = {}  # name -> code
        self.datatype_positions: dict[
            tuple[int, smt.DatatypeSortRef], dict[smt.FuncDeclRef, tuple[int, int]]
        ] = {}

    def positions(
        self, sort: smt.DatatypeSortRef
    ) -> dict[smt.FuncDeclRef, tuple[int, int]]:
        """Cache the positions of constructors, recognizers and accessors for this compilation."""
        # Z3 AST IDs used by sort equality are local to a context.
        key = (id(sort.ctx), sort)
        if key not in self.datatype_positions:
            positions = {}
            for i in range(sort.num_constructors()):
                positions[sort.constructor(i)] = (i, -1)
                positions[sort.recognizer(i)] = (i, -1)
                for j in range(sort.constructor(i).arity()):
                    positions[sort.accessor(i, j)] = (i, j)
            self.datatype_positions[key] = positions
        return self.datatype_positions[key]

    def fresh_name(self, name: str) -> str:
        """A function identifier based on ``name`` and not used before."""
        base = _identifier(name)
        candidate, counter = base, 0
        while candidate in self.used_names:
            counter += 1
            candidate = f"{base}_{counter}"
        self.used_names.add(candidate)
        return candidate

    def function_name(self, decl: smt.FuncDeclRef) -> str | None:
        """The wasm name of a function symbol, queuing it for compilation. None if
        there is no equation to compile it from."""
        if decl not in self.names:
            equation = kd.definitions.code_definition(decl)
            if equation is None:
                return None
            self.names[decl] = self.fresh_name(decl.name())
            self.pending.append(equation)
        return self.names[decl]

    def use_sort(self, sort: smt.SortRef) -> None:
        """Record a heap sort, and the sorts it is built from."""
        if isinstance(sort, smt.FPSortRef):
            self.floats.add(wasm_type(sort))
        if not _is_heap(sort):
            return
        name = _sort_key(sort)
        if name in self.heap_sorts:
            if self.heap_sorts[name] != sort:
                raise NotImplementedError(f"two different sorts named {sort}")
            return
        self.heap_sorts[name] = sort
        for part in _parts(sort):
            self.use_sort(part)

    def string(self, chars: tuple[int, ...]) -> str:
        """The data segment holding the code points of a string literal."""
        return self.strings.setdefault(chars, f"$str.{len(self.strings)}")

    def lambda_(self, term: smt.QuantifierRef, captured: list[smt.ExprRef]) -> _Lambda:
        """The ``_Lambda`` of ``term``; its body is compiled in ``finish``."""
        key = (term.get_id(), tuple(c.get_id() for c in captured))
        if key not in self.lambdas:
            n = len(self.lambdas)
            lam = _Lambda(
                term, captured, f"{_type_name(term.sort())}.lam{n}", f"$lam.{n}"
            )
            self.lambdas[key] = lam
            self.pending_lambdas.append(lam)
        return self.lambdas[key]

    def map_(self, term: smt.ExprRef) -> _Map:
        """The ``_Map`` of ``term``, which is ``Map(g, a, b)``."""
        g = z3.get_map_func(term)
        if g not in self.maps:
            sort, n = term.sort(), len(self.maps)
            struct = f"{_type_name(sort)}.map{n}"
            args = [
                (a.sort(), _field(struct, j)) for j, a in enumerate(term.children())
            ]
            self.maps[g] = _Map(sort, struct, f"$map.g{n}", args)
            xs = [smt.FreshConst(a.range()) for a, _ in args]
            self.add_function(f"$map.g{n}", xs, g(*xs))
        return self.maps[g]

    def lambda_map(
        self, lam: _Lambda, variables: list[smt.ExprRef], body: smt.ExprRef
    ) -> None:
        """Record ``lam`` as a ``_Map`` if ``variables`` are only used to read arrays.

        The arrays can be terms, like ``Store(a, i, x)[k]``. ``==`` computes them from
        the captured variables when it needs them, so creating and calling ``lam`` do
        not run anything else than its body.
        """

        ids = [v.get_id() for v in variables]

        def uses_variable(t: smt.ExprRef) -> bool:
            return any(c.get_id() in ids for c in kd.utils.consts(t))

        found = {
            t.get_id(): t
            for t in kd.utils.subterms(body)
            if smt.is_select(t)
            and [k.get_id() for k in t.children()[1:]] == ids
            and not uses_variable(t.arg(0))
        }
        reads = list(found.values())
        xs = [smt.FreshConst(t.sort()) for t in reads]
        value = smt.substitute(body, *zip(reads, xs))
        if uses_variable(value):
            return
        name = lam.function
        fields = "".join(f" {_field(lam.struct, j)}" for j in range(len(lam.captured)))
        args = []
        for n, t in enumerate(reads):
            self.add_function(f"{name}.array{n}", lam.captured, t.arg(0))
            args.append((t.arg(0).sort(), f"(call {name}.array{n}{fields})"))
        self.add_function(f"{name}.value", lam.captured + xs, value)
        self.lambda_maps.append(
            _Map(lam.term.sort(), lam.struct, f"{name}.value{fields}", args)
        )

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
        """Compile every queued definition and lambda, and return the module text."""
        while self.pending or self.pending_lambdas:
            if self.pending:
                definition = self.pending.pop()
                self.definitions.append(definition)
                name = self.names[definition.decl]
                self.add_function(name, definition.args, definition.body)
            else:
                lam = self.pending_lambdas.pop()
                variables, body = kd.utils.open_binder(lam.term)
                self.add_function(lam.function, lam.captured + variables, body)
                self.lambda_map(lam, variables, body)
        runtime = _runtime("i32") + _runtime("i64") + _INT_RUNTIME
        runtime += "".join(_float_runtime(typ) for typ in sorted(self.floats))
        types: list[str] = []
        functions: list[str] = []
        for sort in self.heap_sorts.values():
            if isinstance(sort, smt.DatatypeSortRef):
                types += _datatype_types(sort)
                functions.append(_equality(sort))
            elif isinstance(sort, smt.SeqSortRef):
                # Mutable only so the helpers can fill new arrays: no value changes after.
                types.append(
                    f"(type {_type_name(sort)} (array (mut {wasm_type(sort.basis())})))"
                )
                functions += _sequence_functions(sort)
            elif isinstance(sort, smt.ArraySortRef):
                lams = [lam for lam in self.lambdas.values() if lam.term.sort() == sort]
                maps = [m for m in self.maps.values() if m.sort == sort]
                types += _array_types(sort, lams, maps)
                functions.append(_apply(sort, lams, maps))
                all_maps = [*self.maps.values(), *self.lambda_maps]
                functions.append(
                    _default(sort, [m for m in all_maps if m.sort == sort])
                )
                functions += _function_equality(sort, all_maps)
        # One recursive group, so heap types may mention each other.
        rec = "\n  (rec\n    " + "\n    ".join(types) + ")" if types else ""
        functions += self.sequence_loops.values()
        functions += self.functions
        functions += [_data(name, chars) for chars, name in self.strings.items()]
        return "(module" + rec + runtime + "\n" + "\n".join(functions) + ")\n"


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
            module.use_sort(param.sort())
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
                self.module.use_sort(subterm.sort())
                # A lambda body is compiled as its own function.
                if not isinstance(subterm, smt.QuantifierRef):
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
        # A shared lambda gets a local too: one closure, so == sees one reference.
        shareable = isinstance(term, smt.QuantifierRef) or term.num_args() > 0
        if tail or self.uses.get(key, 0) < 2 or not shareable:
            return code
        local = self.fresh_local(wasm_type(term.sort()))
        self.env[key] = local
        return f"(local.tee {local} {code})"

    def compute(self, term: smt.ExprRef, tail: bool) -> str:
        """Dispatch on the operator of ``term``."""
        if isinstance(term, smt.QuantifierRef) and term.is_lambda():
            return self.closure(term)
        if not smt.is_app(term):
            raise NotImplementedError(f"cannot compile {term}")
        decl, kind, args = term.decl(), term.decl().kind(), term.children()
        if kind == z3.Z3_OP_UNINTERPRETED:
            name = self.module.function_name(decl)
            if name is None:
                raise NotImplementedError(
                    f"{term} is neither a parameter nor a defined function"
                )
            op = "return_call" if tail else "call"
            return f"({op} {name} {' '.join(self.expr(arg) for arg in args)})"
        if kind == z3.Z3_OP_ITE:
            cond, then, else_ = args
            return (
                f"(if (result {wasm_type(term.sort())}) {self.expr(cond)}"
                f" (then {self.branch(then, tail)}) (else {self.branch(else_, tail)}))"
            )
        if kind in _DATATYPE_OPS:
            return self.datatype(term, kind, args)
        if kind in _SEQUENCE_OPS:
            return self.sequence(term, kind, args)
        if isinstance(term, smt.SeqRef) and term.is_string_value():
            chars = _string_chars(term)
            if max(chars, default=0) > MAX_CHAR:
                raise NotImplementedError(f"{term} has a character that is not a Char")
            segment = self.module.string(chars)
            return f"(array.new_data {_type_name(term.sort())} {segment} (i32.const 0) (i32.const {len(chars)}))"
        # simplify turns s[i] into If(in range, seq.nth_i(s, i), seq.nth_u(s, i)).
        if kind == z3.Z3_OP_INTERNAL and decl.name() == "seq.nth_i":
            return self.sequence(term, z3.Z3_OP_SEQ_NTH, args)
        if kind == z3.Z3_OP_INTERNAL and decl.name() == "seq.nth_u":
            return "(unreachable)"
        if kind == z3.Z3_OP_SELECT:
            op = "return_call" if tail else "call"
            codes = " ".join(self.expr(arg) for arg in args)
            return f"({op} {_apply_name(args[0].sort())} {codes})"
        if kind == z3.Z3_OP_ARRAY_MAP:
            codes = " ".join(self.expr(arg) for arg in args)
            return f"(struct.new {self.module.map_(term).struct} {codes})"
        if kind in (z3.Z3_OP_STORE, z3.Z3_OP_CONST_ARRAY):
            struct = "Store" if kind == z3.Z3_OP_STORE else "K"
            codes = " ".join(self.expr(arg) for arg in args)
            return f"(struct.new {_type_name(term.sort())}.{struct} {codes})"
        sort = term.sort()
        if sort == smt.BoolSort(sort.ctx):
            return self.boolean(term, kind, args, tail)
        if isinstance(sort, smt.BitVecSortRef):
            return self.bitvec(term, kind, args)
        if sort == smt.IntSort(sort.ctx):
            return self.integer(term, kind, args)
        if isinstance(sort, smt.CharSortRef):
            return self.char(term, kind, args)
        if isinstance(sort, smt.FPSortRef):
            return self.floating(term, kind, args)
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
            return self.equal(args[0], args[1], tail)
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
        if kind == z3.Z3_OP_CHAR_LE:
            return f"(i32.le_u {self.expr(args[0])} {self.expr(args[1])})"
        if kind == z3.Z3_OP_CHAR_IS_DIGIT:
            zero = f"(i32.sub {self.expr(args[0])} (i32.const {ord('0')}))"
            return f"(i32.lt_u {zero} (i32.const 10))"
        if kind in _INT_COMPARE:
            return (
                f"(i64.{_INT_COMPARE[kind]} {self.expr(args[0])} {self.expr(args[1])})"
            )
        if kind in _FP_COMPARE:  # IEEE: false on NaN, -0 == +0
            typ = wasm_type(args[0].sort())
            return (
                f"({typ}.{_FP_COMPARE[kind]} {self.expr(args[0])} {self.expr(args[1])})"
            )
        if kind in _FP_CLASSIFY:
            typ = wasm_type(args[0].sort())
            return f"(call $fp.{_FP_CLASSIFY[kind]}.{typ} {self.expr(args[0])})"
        raise NotImplementedError(f"cannot compile {term}")

    def equal(self, a: smt.ExprRef, b: smt.ExprRef, tail: bool = False) -> str:
        """``a == b``: an instruction, or the equality helper of a heap sort."""
        return _same(a.sort(), self.expr(a), self.expr(b), tail)

    def closure(self, lam: smt.QuantifierRef) -> str:
        """A closure: a struct of the variables ``lam`` mentions that are bound here."""
        captured = [c for c in kd.utils.consts(lam) if c.get_id() in self.env]
        lam_ = self.module.lambda_(lam, captured)
        return f"(struct.new {lam_.struct} {' '.join(self.expr(c) for c in captured)})"

    def datatype(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a constructor, recognizer, accessor or field update. A wrong-constructor access traps."""
        decl = term.decl()
        if kind == z3.Z3_OP_DT_CONSTRUCTOR:
            if not args:
                return _constant(self.module.positions(term.sort())[decl][0])
            struct = _struct(term.sort(), decl)
            return f"(struct.new {struct} {' '.join(self.expr(arg) for arg in args)})"
        sort = args[0].sort()
        if kind == z3.Z3_OP_DT_UPDATE_FIELD:
            # z3: a value built by the field's constructor, with that field
            # replaced; a value built by another constructor, unchanged.
            i, j = self.module.positions(sort)[decl.params()[0]]
            struct = _struct(sort, sort.constructor(i))
            self.keep(args[0])
            value = self.expr(args[0])  # always runs: later uses read its local
            saved = dict(self.env)
            fields = [
                self.expr(args[1])
                if k == j
                else f"(struct.get {struct} {k} (ref.cast (ref {struct}) {self.expr(args[0])}))"
                for k in range(sort.constructor(i).arity())
            ]
            self.env = saved
            return (
                f"(if (result {wasm_type(sort)}) (ref.test (ref {struct}) {value})"
                f" (then (struct.new {struct} {' '.join(fields)})) (else {self.expr(args[0])}))"
            )
        i, j = self.module.positions(sort)[decl]
        struct = _struct(sort, sort.constructor(i))
        if j < 0 and sort.constructor(i).arity() == 0:
            return f"(ref.eq {self.expr(args[0])} {_constant(i)})"
        if j < 0:
            return f"(ref.test (ref {struct}) {self.expr(args[0])})"
        return (
            f"(struct.get {struct} {j} (ref.cast (ref {struct}) {self.expr(args[0])}))"
        )

    def sequence(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a sequence operation. ``Nth`` out of range traps (z3 leaves it unspecified)."""
        codes = [self.expr(arg) for arg in args]
        if kind == z3.Z3_OP_SEQ_LENGTH:
            return f"(i64.extend_i32_u (array.len {codes[0]}))"
        if kind == z3.Z3_OP_SEQ_NTH:
            seq = _type_name(args[0].sort())
            return f"(array.get {seq} {codes[0]} (call $seq.index {codes[1]}))"
        if kind in _SEQUENCE_LOOPS:
            op, function = _SEQUENCE_LOOPS[kind]
            name = f"${op}.{_sort_key(args[0].sort())}"
            self.module.sequence_loops[name] = function(args[0].sort())
            return f"(call {name} {' '.join(codes)})"
        seq, key = _type_name(term.sort()), _sort_key(term.sort())
        if kind == z3.Z3_OP_SEQ_EMPTY:
            return f"(array.new_fixed {seq} 0)"
        if kind == z3.Z3_OP_SEQ_UNIT:
            return f"(array.new_fixed {seq} 1 {codes[0]})"
        if kind == z3.Z3_OP_SEQ_CONCAT:
            code = codes[0]
            for arg in codes[1:]:
                code = f"(call $concat.{key} {code} {arg})"
            return code
        if kind == z3.Z3_OP_SEQ_AT:
            return f"(call $extract.{key} {codes[0]} {codes[1]} (i64.const 1))"
        if kind == z3.Z3_OP_SEQ_EXTRACT:
            return f"(call $extract.{key} {' '.join(codes)})"
        raise NotImplementedError(f"cannot compile {term}")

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
        if kind == z3.Z3_OP_CHAR_TO_BV:
            return self.expr(args[0])
        if kind == z3.Z3_OP_INT2BV:
            return self.mask(self.convert(self.expr(args[0]), "i64", typ), width, typ)
        if kind == z3.Z3_OP_FPA_TO_IEEE_BV:
            return f"(call $fp.bits.{wasm_type(args[0].sort())} {self.expr(args[0])})"
        raise NotImplementedError(f"cannot compile {term}")

    def floating(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a ``Float32`` or ``Float64`` term."""
        typ = wasm_type(term.sort())
        bits = _bits_type(typ)
        if smt.is_fp_value(term):
            assert isinstance(term, smt.FPNumRef)
            return f"({typ}.reinterpret_{bits} ({bits}.const {hex(_float_bits(term))}))"
        if kind in _FP_ROUNDED:
            _nearest_even(term, args[0])
            codes = " ".join(self.expr(arg) for arg in args[1:])
            return f"({typ}.{_FP_ROUNDED[kind]} {codes})"
        if kind in (z3.Z3_OP_FPA_NEG, z3.Z3_OP_FPA_ABS):
            op = "neg" if kind == z3.Z3_OP_FPA_NEG else "abs"
            return f"({typ}.{op} {self.expr(args[0])})"
        if kind in (z3.Z3_OP_FPA_MIN, z3.Z3_OP_FPA_MAX):
            op = "min" if kind == z3.Z3_OP_FPA_MIN else "max"
            return f"(call $fp.{op}.{typ} {self.expr(args[0])} {self.expr(args[1])})"
        if kind == z3.Z3_OP_FPA_TO_FP and len(args) == 1:  # the float with these bits
            return f"({typ}.reinterpret_{bits} {self.expr(args[0])})"
        if kind == z3.Z3_OP_FPA_TO_FP and len(args) == 2:
            rm, source = args
            if isinstance(source.sort(), smt.FPSortRef):
                source_type = wasm_type(source.sort())
                if source_type == typ:  # rounding to its own format is exact
                    return self.expr(source)
                if source_type == "f32":  # exact
                    return f"(f64.promote_f32 {self.expr(source)})"
                _nearest_even(term, rm)
                return f"(f32.demote_f64 {self.expr(source)})"
            if isinstance(source.sort(), smt.BitVecSortRef):
                _nearest_even(term, rm)
                code = self.operand(source, signed=True)
                return f"({typ}.convert_{wasm_type(source.sort())}_s {code})"
            raise NotImplementedError(
                f"cannot compile {term}: {source.sort()} has no wasm representation;"
                " write a float literal with FPVal"
            )
        if kind == z3.Z3_OP_FPA_TO_FP_UNSIGNED:
            _nearest_even(term, args[0])
            source = wasm_type(args[1].sort())
            return f"({typ}.convert_{source}_u {self.expr(args[1])})"
        if kind == z3.Z3_OP_FPA_FP:  # sign, exponent and significand bits
            code = self.convert(self.expr(args[0]), wasm_type(args[0].sort()), bits)
            for arg in args[1:]:
                part = self.convert(self.expr(arg), wasm_type(arg.sort()), bits)
                code = f"({bits}.or ({bits}.shl {code} ({bits}.const {bit_width(arg.sort())})) {part})"
            return f"({typ}.reinterpret_{bits} {code})"
        if kind in (z3.Z3_OP_FPA_REM, z3.Z3_OP_FPA_FMA):
            raise NotImplementedError(
                f"cannot compile {term}: wasm has no {term.decl().name()} instruction"
            )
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
        if kind == z3.Z3_OP_CHAR_TO_INT:
            return f"(i64.extend_i32_u {self.expr(args[0])})"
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

    def char(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a ``Char`` term."""
        if kind == z3.Z3_OP_CHAR_CONST:
            (code,) = term.params()
            # z3 accepts larger constants but also proves that no Char is larger.
            if code > MAX_CHAR:
                raise NotImplementedError(f"{code} is not a Char")
            return f"(i32.const {code})"
        if kind == z3.Z3_OP_CHAR_FROM_BV:
            return f"(call $char.from_bv {self.expr(args[0])})"
        raise NotImplementedError(f"cannot compile {term}")


def compile_module(
    entries: dict[str, tuple[list[smt.ExprRef], smt.ExprRef]],
) -> tuple[str, list[kd.kernel.Unfolding]]:
    """WAT for a module exporting ``name`` as ``params |-> body`` for each entry,
    and the definitions and code definitions whose bodies it compiled."""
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
  (func $seq.index (param $i i64) (result i32)
    (if (i64.ge_u (local.get $i) (i64.const 0x100000000)) (then unreachable))
    (i32.wrap_i64 (local.get $i)))
  (func $char.from_bv (param $x i32) (result i32)
    (if (i32.gt_u (local.get $x) (i32.const 0x2FFFF)) (then unreachable))
    (local.get $x))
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
_SEQUENCE_LOOPS = {
    z3.Z3_OP_SEQ_CONTAINS: ("contains", _contains),
    z3.Z3_OP_SEQ_MAP: ("map", _map),
    z3.Z3_OP_SEQ_MAPI: ("mapi", lambda sort: _map(sort, indexed=True)),
    z3.Z3_OP_SEQ_FOLDL: ("foldl", _foldl),
}
_SEQUENCE_OPS = (
    *_SEQUENCE_LOOPS,
    z3.Z3_OP_SEQ_EMPTY,
    z3.Z3_OP_SEQ_UNIT,
    z3.Z3_OP_SEQ_CONCAT,
    z3.Z3_OP_SEQ_LENGTH,
    z3.Z3_OP_SEQ_NTH,
    z3.Z3_OP_SEQ_AT,
    z3.Z3_OP_SEQ_EXTRACT,
)


def _float_runtime(typ: str) -> str:
    """Helpers for the float operations that are not one instruction."""
    bits = _bits_type(typ)
    min_normal = "0x1p-126" if typ == "f32" else "0x1p-1022"
    x, y = "(local.get $x)", "(local.get $y)"
    x_bits, y_bits = (
        f"({bits}.reinterpret_{typ} {x})",
        f"({bits}.reinterpret_{typ} {y})",
    )
    nan = lambda v: f"({typ}.ne {v} {v})"  # noqa: E731
    params = f"(param $x {typ}) (param $y {typ})"
    # fp.min/fp.max: a NaN operand is ignored; of +0 and -0, z3 leaves the
    # result unspecified, so it traps.
    extremum = {
        op: f"""
  (func $fp.{op}.{typ} {params} (result {typ})
    (if {nan(x)} (then (return {y})))
    (if {nan(y)} (then (return {x})))
    (if (i32.and ({typ}.eq {x} {y}) ({bits}.ne {x_bits} {y_bits})) (then unreachable))
    (select {x} {y} ({typ}.{cmp} {x} {y})))"""
        for op, cmp in (("min", "lt"), ("max", "gt"))
    }
    classify = {
        "is_nan": nan(x),
        "is_inf": f"({typ}.eq ({typ}.abs {x}) ({typ}.const inf))",
        "is_zero": f"({typ}.eq {x} ({typ}.const 0))",
        "is_normal": f"(i32.and ({typ}.ge ({typ}.abs {x}) ({typ}.const {min_normal}))"
        f" ({typ}.lt ({typ}.abs {x}) ({typ}.const inf)))",
        "is_subnormal": f"(i32.and ({typ}.lt ({typ}.abs {x}) ({typ}.const {min_normal}))"
        f" ({typ}.ne {x} ({typ}.const 0)))",
        "is_negative": f"(i32.and ({bits}.lt_s {x_bits} ({bits}.const 0)) ({typ}.eq {x} {x}))",
        "is_positive": f"(i32.and ({bits}.ge_s {x_bits} ({bits}.const 0)) ({typ}.eq {x} {x}))",
    }
    return (
        f"""
  (func $fp.same.{typ} {params} (result i32)
    ;; z3's =: the same value, so NaN = NaN and +0 != -0.
    (i32.or ({bits}.eq {x_bits} {y_bits}) (i32.and {nan(x)} {nan(y)})))"""
        + "".join(extremum.values())
        + "".join(
            f"\n  (func $fp.{name}.{typ} (param $x {typ}) (result i32) {code})"
            for name, code in classify.items()
        )
        + f"""
  (func $fp.bits.{typ} (param $x {typ}) (result {bits})
    ;; z3 leaves the bits of NaN unspecified.
    (if {nan(x)} (then unreachable))
    {x_bits})"""
    )


def _float_bits(value: smt.FPNumRef) -> int:
    """The IEEE bits of a float literal. z3 has one NaN: it becomes the quiet NaN."""
    if value.isNaN():
        sort = value.sort()
        assert isinstance(sort, smt.FPSortRef)
        exponent, fraction = sort.ebits(), sort.sbits() - 1
        return ((1 << exponent) - 1) << fraction | 1 << (fraction - 1)
    bits = smt.simplify(smt.fpToIEEEBV(value))
    assert isinstance(bits, smt.BitVecNumRef)
    return bits.as_long()


_ROUNDING_MODES = {
    z3.Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN: "RNE",
    z3.Z3_OP_FPA_RM_NEAREST_TIES_TO_AWAY: "RNA",
    z3.Z3_OP_FPA_RM_TOWARD_POSITIVE: "RTP",
    z3.Z3_OP_FPA_RM_TOWARD_NEGATIVE: "RTN",
    z3.Z3_OP_FPA_RM_TOWARD_ZERO: "RTZ",
}


def _rounding(rm: smt.ExprRef) -> str:
    """The name of a rounding-mode literal."""
    if not smt.is_app(rm) or rm.decl().kind() not in _ROUNDING_MODES:
        raise NotImplementedError(f"rounding mode {rm} is not a literal such as RNE()")
    return _ROUNDING_MODES[rm.decl().kind()]


def _nearest_even(term: smt.ExprRef, rm: smt.ExprRef) -> None:
    """Refuse ``term`` unless it rounds to nearest, ties to even: wasm's only mode."""
    mode = _rounding(rm)
    if mode != "RNE":
        raise NotImplementedError(
            f"cannot compile {term}: wasm float arithmetic rounds to nearest,"
            f" ties to even (RNE), never {mode}"
        )


_FP_ROUNDED = {
    z3.Z3_OP_FPA_ADD: "add",
    z3.Z3_OP_FPA_SUB: "sub",
    z3.Z3_OP_FPA_MUL: "mul",
    z3.Z3_OP_FPA_DIV: "div",
    z3.Z3_OP_FPA_SQRT: "sqrt",
}
_FP_COMPARE = {
    z3.Z3_OP_FPA_EQ: "eq",
    z3.Z3_OP_FPA_LT: "lt",
    z3.Z3_OP_FPA_GT: "gt",
    z3.Z3_OP_FPA_LE: "le",
    z3.Z3_OP_FPA_GE: "ge",
}
_FP_CLASSIFY = {
    z3.Z3_OP_FPA_IS_NAN: "is_nan",
    z3.Z3_OP_FPA_IS_INF: "is_inf",
    z3.Z3_OP_FPA_IS_ZERO: "is_zero",
    z3.Z3_OP_FPA_IS_NORMAL: "is_normal",
    z3.Z3_OP_FPA_IS_SUBNORMAL: "is_subnormal",
    z3.Z3_OP_FPA_IS_NEGATIVE: "is_negative",
    z3.Z3_OP_FPA_IS_POSITIVE: "is_positive",
}
