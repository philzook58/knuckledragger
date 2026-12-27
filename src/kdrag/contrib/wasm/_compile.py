"""Translate Knuckledragger terms to WebAssembly text (WAT).

EXPERIMENTAL BRANCH, not meant to be merged whole. ``main`` keeps the compiler
simple: each z3 operation becomes its wasm construct. This branch collects the
possible optimizations, one commit per pull request, so that one can be picked
out when something needs it.

In the compiler (more to trust):

- Reuse locals across the branches of an ``If`` (#324). Big case splits stay
  under wasm's limit of 50,000 locals, and Cranelift needs less memory.
- Emit only the helpers a module calls (#325). Small modules build about 2x faster.
- A sequence literal is one ``array.new_fixed`` (#302). Building one is linear
  instead of quadratic: 50 elements took 5400 ns, now 140 ns.
- A long sequence is a slice of a buffer with room to grow. Building one from either
  end is linear instead of quadratic: 20,000 appends of one element took 10,000 ns
  each, now 70 ns. A slice copies nothing, but keeps the whole buffer alive. Short
  sequences and literals are still plain arrays, so they cost what they did, but
  testing which it is makes scanning a ``String`` 1.5x slower.
- Cache the wasm types and names of sorts (#261). About 10% off WAT generation.
- A one-field datatype is held as its field (#326). A loop carrying one goes from
  33 to 3 ns per step.
- ``equations=``: compile a function from a proved equation instead of its
  definition (#336). The hook for ``optimize``.

Opt-in modules:

- ``optimize``: proved rewrites to run before compiling, with nothing to trust
  beyond ``equations=`` (#337). ``specialize`` takes a 6-field record loop from
  35 to 6 ns per step.
- ``flat``: arrays written in place that keep old versions readable, and bitsets
  (#294). Trusts about 100 lines of helpers. There are two designs:

  - Diffs, here: wasm GC nodes, where an old version is a diff to the next one, as
    in Baker's shallow binding but without rerooting. Writing to an old version
    copies the array. Never traps on an old version, and memory is collected.
  - An undo log, on branch ``wasm-undo-log``: linear memory written in place, an
    ``i64`` handle holding a version, and a circular log of the last 256 writes for
    reading older versions, which trap past that. Writing to an old version copies
    the array. Memory is never freed, and is not reset between calls yet, which it
    needs before real use. Close to Kumar, Blelloch and Harper, "Parallel
    Functional Arrays" (POPL 2017), who copy when the log fills instead of trapping.

  Diffs, then undo log:

  - nestest with its memory as a flat array: 14M and 35M instructions per second
    (``stepper``: 33M). Model checking 1M states of 30 bits (#295): 0.71 and 0.32 s.
  - Backtracking sudoku, 50,000 guesses: 83 and 107 ms.
  - Bubble sort, per step: 105 and 14 ns. Forking on every step: 0.5 and 4 us with
    64 elements, 0.8 and 12 us with 4096.

  nestest and the model checker never use an old version: they also run with every
  such use trapping, but sudoku does not. Tried and dropped: scheduling reads before
  writes so that nothing old is used (never complete), and undoing writes in place
  instead of copying (forks in 50 ns, but sudoku outruns the log and traps).
- ``stepper``: transition systems with arrays in linear memory (#321). About 34M
  6502 instructions per second on nestest. No floats, chars or multi-index arrays.
- ``simd``: 128-bit vectors, with instructions defined in Knuckledragger (#245).
  That the definitions match the instructions is tested, not proved.

Left out, on their own branches:

- Unboxed one-constructor datatypes as multi-value (#253, ``contrib-wasm-unboxed``).
  Also removes the boxes of records returned by non-tail calls, which ``optimize``
  does not. It predates sequences and arrays, and does not say how they hold a
  record.
- One-constructor datatypes without casts (#252): #253 does more.
- Every small array in place (#246): ``flat`` does this only where asked.
- Inline ``Int`` overflow checks (#327): about 3x on ``Int`` loops, but rejected as
  too complicated.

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
- ``BitVec(128)`` is a ``v128``. Only operations that are one instruction
  compile: bitwise ``&``/``|``/``^``/``~``, ``==``, whole-lane ``Extract`` and
  equal-width lane ``Concat``, and the intrinsics of ``simd``, whose definitions
  give their meaning and whose calls become their instruction.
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
  constructor: constructors are ``struct.new``, recognizers ``ref.test``,
  accessors ``struct.get`` after a ``ref.cast`` that traps on the wrong
  constructor (z3 leaves that case unspecified). A field update is a
  ``struct.new`` copying the other fields, or the value itself if another
  constructor built it. A datatype with one constructor of one field is held as
  that field.
- A sequence is a Wasm GC array, or a slice of one, as in Go: a struct of a buffer
  (an array), an offset and a length. Literals and what ``Concat`` and ``Extract``
  build up to ``SHORT`` elements are arrays, and longer results of these are slices.
  Its wasm type is ``(ref eq)``, and ``_open`` tells the two apart. ``Nth`` traps out
  of range, which z3 leaves unspecified. ``Concat(a, b)`` writes ``b`` in place
  after ``a``, or ``a`` before ``b``, if nothing has been written there: ``$.mark``,
  shared by the slices of a buffer, holds which part of it is used, and that must end
  where ``a`` does, or start where ``b`` does. Otherwise it copies both into a new
  buffer with room to grow. No slice reaches outside the used part, so no write is
  visible in an older value. ``Concat`` with ``Unit(x)`` does the same without
  building ``Unit(x)``. An array has no mark: it is full.
  ``Contains``, ``SeqMap`` and ``SeqFoldLeft`` are loops. The last two call
  their function on every element, so they trap if it traps on any.
  A literal, i.e. a ``Concat`` of only ``Unit``s, is one ``array.new_fixed``.
- A function value ``Array(A, B)`` is defunctionalized, as in MLton: a struct
  type per way of building one (``K``, ``Store``, and each lambda in the
  program, holding the variables it captures), and ``Select`` is a generated
  ``$apply`` that dispatches on it. A lambda's body is a wasm function.
- A ``flat.flat_array`` is a persistent array kept as diffs: see ``_flat``. Calls to
  its ``const``, ``get`` and ``set`` become operations on it instead of calls to
  their definitions, and nothing else may build one or look inside.
- ``==`` on a datatype or sequence is structural equality; on a function value
  it returns true on the same reference and traps otherwise. ``Contains``
  compares elements with it, so it can trap if they contain functions. Heap
  values cannot be passed to or from Python.
- A function symbol with a ``kd.define`` definition becomes a wasm function.
  Recursive calls in tail position become ``return_call``, so tail recursion
  runs as a loop.
- ``equations`` replace definitions: a proof of ``ForAll(xs, f(xs) == e)``
  compiles ``f`` from ``e`` instead, also for an ``f`` with no definition. This
  is sound even if ``e`` calls ``f``: the compiled code computes the least fixed
  point of the equations, and ``f`` is a total solution of them, so any value it
  returns is ``f``'s. A useless equation like ``f(x) == f(x)`` just runs forever.
"""

import ctypes
import functools
import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass

import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm.flat import FLAT_OPS, FLAT_SORTS
from kdrag.contrib.wasm.simd import INTRINSICS


def _cached(f: Callable) -> Callable:
    """Cache ``f`` by the z3 context of its first argument as well as its
    arguments: sorts and declarations are compared by AST id, which different
    contexts reuse."""
    cached = functools.lru_cache(maxsize=256)(lambda _ctx, *args: f(*args))
    return functools.wraps(f)(lambda *args: cached(args[0].ctx, *args))


@_cached
def wasm_type(sort: smt.SortRef) -> str:
    """The wasm value type that holds values of ``sort``."""
    sort = _held_as(sort)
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
    if isinstance(sort, smt.SeqSortRef):
        return "(ref eq)"  # an array or a slice
    if _is_heap(sort):
        return f"(ref {_type_name(sort)})"
    if isinstance(sort, smt.BitVecSortRef) and sort.size() == 128:
        return "v128"
    raise NotImplementedError(f"no wasm representation for sort {sort}")


_FLOATS = {(8, 24): "f32", (11, 53): "f64"}


def _bits_type(typ: str) -> str:
    """The integer type with the bits of float type ``typ``."""
    return "i32" if typ == "f32" else "i64"


def _is_heap(sort: smt.SortRef) -> bool:
    """Datatypes, sequences and functions live on the Wasm GC heap."""
    return isinstance(
        _held_as(sort), (smt.DatatypeSortRef, smt.SeqSortRef, smt.ArraySortRef)
    )


def _is_newtype(sort: smt.SortRef) -> bool:
    """A datatype with one constructor of one field, held as that field. A flat
    array looks like one but has its own representation."""
    return (
        isinstance(sort, smt.DatatypeSortRef)
        and sort not in FLAT_SORTS
        and sort.num_constructors() == 1
        and sort.constructor(0).arity() == 1
    )


def _held_as(sort: smt.SortRef) -> smt.SortRef:
    """The sort whose wasm values hold ``sort``: itself, or for a newtype what
    its field is held as. Ends: z3 rejects a datatype built only from itself."""
    while _is_newtype(sort):
        sort = sort.constructor(0).domain(0)  # type: ignore
    return sort


@_cached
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


@_cached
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


@_cached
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
    sort = _held_as(sort)
    if _is_heap(sort):
        return f"({'return_call' if tail else 'call'} {_eq_name(sort)} {x} {y})"
    if isinstance(sort, smt.FPSortRef):  # not IEEE equality: see $fp.same
        return (
            f"({'return_call' if tail else 'call'} $fp.same.{wasm_type(sort)} {x} {y})"
        )
    if wasm_type(sort) == "v128":
        return f"(i64x2.all_true (i64x2.eq {x} {y}))"
    return f"({wasm_type(sort)}.eq {x} {y})"


def _parts(sort: smt.SortRef) -> list[smt.SortRef]:
    """The sorts a heap sort is built from."""
    if isinstance(sort, smt.SeqSortRef):
        return [sort.basis()]
    if isinstance(sort, smt.ArraySortRef):
        return smt.domains(sort) + [sort.range()]
    assert isinstance(sort, smt.DatatypeSortRef)
    if sort in FLAT_SORTS:
        return list(FLAT_SORTS[sort])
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
    code = "unreachable"  # every value is built by one of the constructors
    for i in reversed(range(sort.num_constructors())):
        constructor = sort.constructor(i)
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


MARK_TYPE = "(type $.mark (struct (field $front (mut i32)) (field $back (mut i32))))"

# Can count elements go in the buffer, right after a slice ending at $end, or right
# before one starting at $start? Only if the slice reaches the used part's edge.
_MARK_RUNTIME = """  (func $fits_after (param $mark (ref null $.mark)) (param $end i32) (param $count i32) (param $size i32) (result i32)
    (if (ref.is_null (local.get $mark)) (then (return (i32.const 0))))
    (i32.and (i32.eq (struct.get $.mark $back (local.get $mark)) (local.get $end))
             (i32.le_u (i32.add (local.get $end) (local.get $count)) (local.get $size))))
  (func $fits_before (param $mark (ref null $.mark)) (param $start i32) (param $count i32) (result i32)
    (if (ref.is_null (local.get $mark)) (then (return (i32.const 0))))
    (i32.and (i32.eq (struct.get $.mark $front (local.get $mark)) (local.get $start))
             (i32.le_u (local.get $count) (local.get $start))))
  (func $min.u32 (param $x i32) (param $y i32) (result i32)
    (select (local.get $x) (local.get $y) (i32.lt_u (local.get $x) (local.get $y))))"""


def _buffer(sort: smt.SeqSortRef) -> str:
    """The array type behind ``sort``."""
    return f"{_type_name(sort)}.buffer"


# Sequences up to this long that Concat and Extract build are plain arrays.
SHORT = 8


def _open(sort: smt.SeqSortRef, *names: str) -> tuple[str, str]:
    """Locals for the parts of the sequences in the locals ``names``, and the code
    that sets them. A plain array is a slice of all of itself, without a mark."""
    seq, buffer = _type_name(sort), _buffer(sort)
    locals_ = " ".join(
        f"(local {s}.buffer (ref null {buffer})) (local {s}.offset i32) (local {s}.length i32) (local {s}.mark (ref null $.mark)) (local {s}.slice (ref null {seq}))"
        for s in names
    )
    code = "\n    ".join(
        f"""(if (ref.test (ref {buffer}) (local.get {s}))
      (then
        (local.set {s}.buffer (ref.cast (ref {buffer}) (local.get {s})))
        (local.set {s}.length (array.len (local.get {s}.buffer))))
      (else
        (local.set {s}.slice (ref.cast (ref {seq}) (local.get {s})))
        (local.set {s}.buffer (struct.get {seq} $buffer (local.get {s}.slice)))
        (local.set {s}.offset (struct.get {seq} $offset (local.get {s}.slice)))
        (local.set {s}.length (struct.get {seq} $length (local.get {s}.slice)))
        (local.set {s}.mark (struct.get {seq} $mark (local.get {s}.slice)))))"""
        for s in names
    )
    return locals_, code


def _field(sort: smt.SeqSortRef, s: str, field: str) -> str:
    """A part of the sequence in the local ``s``, after ``_open``."""
    return f"(local.get {s}.{field})"


def _element(sort: smt.SeqSortRef, s: str, i: str) -> str:
    """Element ``i``, an ``i32`` already known to be in range, of the local ``s``."""
    index = f"(i32.add {_field(sort, s, 'offset')} {i})"
    return f"(array.get {_buffer(sort)} {_field(sort, s, 'buffer')} {index})"


def _sequence_types(sort: smt.SeqSortRef) -> list[str]:
    """The buffer of ``sort`` and the slice of it that is a value."""
    name, buffer = _type_name(sort), _buffer(sort)
    return [
        f"(type {buffer} (array (mut {wasm_type(sort.basis())})))",
        f"(type {name} (struct (field $buffer (ref null {buffer})) (field $offset i32) (field $length i32) (field $mark (ref null $.mark))))",
    ]


def _concat(sort: smt.SeqSortRef) -> str:
    """``Concat``: in place next to the longer part if its buffer has room there, else
    in a new buffer, with as much room again on the side of the shorter part."""
    typ, seq, buffer = wasm_type(sort), _type_name(sort), _buffer(sort)
    a_buffer, a_offset, a_length, a_mark = (
        _field(sort, "$a", f) for f in ("buffer", "offset", "length", "mark")
    )
    b_buffer, b_offset, b_length, b_mark = (
        _field(sort, "$b", f) for f in ("buffer", "offset", "length", "mark")
    )
    copy = f"array.copy {buffer} {buffer}"
    return f"""  (func $concat.{_sort_key(sort)} (param $a {typ}) (param $b {typ}) (result {typ}) (local $length i32) (local $end i32) (local $start i32) (local $before i32) (local $front i32) (local $back i32) (local $new (ref {buffer})) {_open(sort, "$a", "$b")[0]}
    {_open(sort, "$a", "$b")[1]}
    (if (i32.eqz {a_length}) (then (return (local.get $b))))
    (if (i32.eqz {b_length}) (then (return (local.get $a))))
    (local.set $length (i32.add {a_length} {b_length}))
    (local.set $end (i32.add {a_offset} {a_length}))
    (local.set $before (call $fits_before {b_mark} {b_offset} {a_length}))
    (if (i32.and (i32.or (i32.eqz (local.get $before)) (i32.le_u {b_length} {a_length}))
                 (call $fits_after {a_mark} (local.get $end) {b_length} (array.len {a_buffer})))
      (then
        (struct.set $.mark $back {a_mark} (i32.add (local.get $end) {b_length}))
        ({copy} {a_buffer} (local.get $end) {b_buffer} {b_offset} {b_length})
        (return (struct.new {seq} {a_buffer} {a_offset} (local.get $length) {a_mark}))))
    (if (local.get $before)
      (then
        (local.set $start (i32.sub {b_offset} {a_length}))
        (struct.set $.mark $front {b_mark} (local.get $start))
        ({copy} {b_buffer} (local.get $start) {a_buffer} {a_offset} {a_length})
        (return (struct.new {seq} {b_buffer} (local.get $start) (local.get $length) {b_mark}))))
    (if (i32.gt_u (local.get $length) (i32.const {SHORT})) (then
    ;; Keep room that is already there, so pushing on both sides in turn stays linear.
    (if (call $fits_before {a_mark} {a_offset} (i32.const 0))
      (then (local.set $front (call $min.u32 {a_offset} (local.get $length)))))
    (if (call $fits_after {b_mark} (i32.add {b_offset} {b_length}) (i32.const 0) (array.len {b_buffer}))
      (then (local.set $back (call $min.u32 (i32.sub (array.len {b_buffer}) (i32.add {b_offset} {b_length})) (local.get $length)))))
    (if (i32.le_u {b_length} {a_length})
      (then (local.set $back (local.get $length)))
      (else (local.set $front (local.get $length))))))
    ;; array.new needs an initial element: the first one of a.
    (local.set $new (array.new {buffer} {_element(sort, "$a", "(i32.const 0)")} (i32.add (i32.add (local.get $front) (local.get $length)) (local.get $back))))
    ({copy} (local.get $new) (local.get $front) {a_buffer} {a_offset} {a_length})
    ({copy} (local.get $new) (i32.add (local.get $front) {a_length}) {b_buffer} {b_offset} {b_length})
    (if (i32.le_u (local.get $length) (i32.const {SHORT})) (then (return (local.get $new))))
    (struct.new {seq} (local.get $new) (local.get $front) (local.get $length)
      (struct.new $.mark (local.get $front) (i32.add (local.get $front) (local.get $length)))))"""


def _pushes(sort: smt.SeqSortRef) -> list[str]:
    """``Concat(a, Unit(x))`` and ``Concat(Unit(x), a)``, building the ``Unit`` only
    when the buffer has no room for ``x``."""
    typ, key, seq, buffer = (
        wasm_type(sort),
        _sort_key(sort),
        _type_name(sort),
        _buffer(sort),
    )
    elem = wasm_type(sort.basis())
    a_buffer, offset, length, mark = (
        _field(sort, "$a", f) for f in ("buffer", "offset", "length", "mark")
    )
    unit = f"(array.new_fixed {buffer} 1 (local.get $x))"
    return [
        f"""  (func $push.{key} (param $a {typ}) (param $x {elem}) (result {typ}) (local $end i32) {_open(sort, "$a")[0]}
    {_open(sort, "$a")[1]}
    (local.set $end (i32.add {offset} {length}))
    (if (i32.eqz (call $fits_after {mark} (local.get $end) (i32.const 1) (array.len {a_buffer})))
      (then (return_call $concat.{key} (local.get $a) {unit})))
    (struct.set $.mark $back {mark} (i32.add (local.get $end) (i32.const 1)))
    (array.set {buffer} {a_buffer} (local.get $end) (local.get $x))
    (struct.new {seq} {a_buffer} {offset} (i32.add {length} (i32.const 1)) {mark}))""",
        f"""  (func $push_front.{key} (param $x {elem}) (param $a {typ}) (result {typ}) (local $start i32) {_open(sort, "$a")[0]}
    {_open(sort, "$a")[1]}
    (if (i32.eqz (call $fits_before {mark} {offset} (i32.const 1)))
      (then (return_call $concat.{key} {unit} (local.get $a))))
    (local.set $start (i32.sub {offset} (i32.const 1)))
    (struct.set $.mark $front {mark} (local.get $start))
    (array.set {buffer} {a_buffer} (local.get $start) (local.get $x))
    (struct.new {seq} {a_buffer} (local.get $start) (i32.add {length} (i32.const 1)) {mark}))""",
    ]


def _sequence_functions(sort: smt.SeqSortRef) -> list[str]:
    """Structural equality on ``sort``, ``Nth``, ``Extract`` and ``Concat``."""
    typ, key, buffer = wasm_type(sort), _sort_key(sort), _buffer(sort)
    x, y = (_element(sort, s, "(local.get $i)") for s in ("$x", "$y"))
    same = _same(sort.basis(), x, y)
    empty = f"(array.new_fixed {buffer} 0)"
    return [
        # Values never change, so a reference is equal to itself.
        f"""  (func {_eq_name(sort)} (param $x {typ}) (param $y {typ}) (result i32) (local $i i32) {_open(sort, "$x", "$y")[0]}
    {_open(sort, "$x", "$y")[1]}
    (if (ref.eq (local.get $x) (local.get $y)) (then (return (i32.const 1))))
    (if (i32.ne {_field(sort, "$x", "length")} {_field(sort, "$y", "length")}) (then (return (i32.const 0))))
    (block $done (loop $next
      (br_if $done (i32.ge_u (local.get $i) {_field(sort, "$x", "length")}))
      (if (i32.eqz {same}) (then (return (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $next)))
    (i32.const 1))""",
        f"""  (func $length.{key} (param $s {typ}) (result i32)
    (if (ref.test (ref {buffer}) (local.get $s)) (then (return (array.len (ref.cast (ref {buffer}) (local.get $s))))))
    (struct.get {_type_name(sort)} $length (ref.cast (ref {_type_name(sort)}) (local.get $s))))""",
        # The hot path of every scan, so it reads only the parts it needs.
        f"""  (func $nth.{key} (param $s {typ}) (param $i i64) (result {wasm_type(sort.basis())}) (local $slice (ref {_type_name(sort)}))
    (if (i64.ge_u (local.get $i) (i64.const 0x100000000)) (then unreachable))
    (block $not_array (result (ref eq))
      (return (array.get {buffer} (br_on_cast_fail $not_array (ref eq) (ref {buffer}) (local.get $s)) (i32.wrap_i64 (local.get $i)))))
    (local.set $slice (ref.cast (ref {_type_name(sort)})))
    (if (i32.ge_u (i32.wrap_i64 (local.get $i)) (struct.get {_type_name(sort)} $length (local.get $slice))) (then unreachable))
    (array.get {buffer} (struct.get {_type_name(sort)} $buffer (local.get $slice))
      (i32.add (struct.get {_type_name(sort)} $offset (local.get $slice)) (i32.wrap_i64 (local.get $i)))))""",
        # z3's seq.extract: empty unless 0 <= i < |s| and 0 < n; at most |s| - i long.
        f"""  (func $extract.{key} (param $s {typ}) (param $i i64) (param $n i64) (result {typ}) (local $len i64) (local $r (ref {buffer})) {_open(sort, "$s")[0]}
    {_open(sort, "$s")[1]}
    (local.set $len (i64.extend_i32_u {_field(sort, "$s", "length")}))
    (if (i32.or (i32.or (i64.lt_s (local.get $i) (i64.const 0)) (i64.ge_s (local.get $i) (local.get $len))) (i64.le_s (local.get $n) (i64.const 0)))
      (then (return {empty})))
    (if (i64.gt_s (local.get $n) (i64.sub (local.get $len) (local.get $i)))
      (then (local.set $n (i64.sub (local.get $len) (local.get $i)))))
    (if (i64.le_s (local.get $n) (i64.const {SHORT})) (then
      (local.set $r (array.new {buffer} {_element(sort, "$s", "(i32.wrap_i64 (local.get $i))")} (i32.wrap_i64 (local.get $n))))
      (array.copy {buffer} {buffer} (local.get $r) (i32.const 0) {_field(sort, "$s", "buffer")} (i32.add {_field(sort, "$s", "offset")} (i32.wrap_i64 (local.get $i))) (i32.wrap_i64 (local.get $n)))
      (return (local.get $r))))
    (struct.new {_type_name(sort)} {_field(sort, "$s", "buffer")} (i32.add {_field(sort, "$s", "offset")} (i32.wrap_i64 (local.get $i))) (i32.wrap_i64 (local.get $n)) {_field(sort, "$s", "mark")}))""",
        _concat(sort),
        *_pushes(sort),
    ]


def _contains(sort: smt.SeqSortRef) -> str:
    """``Contains`` on ``sort``: is ``t`` equal to the elements of ``s`` from some ``i`` on?"""
    typ = wasm_type(sort)
    x = _element(sort, "$s", "(i32.add (local.get $i) (local.get $j))")
    y = _element(sort, "$t", "(local.get $j)")
    s_length, t_length = (_field(sort, s, "length") for s in ("$s", "$t"))
    return f"""  (func $contains.{_sort_key(sort)} (param $s {typ}) (param $t {typ}) (result i32) (local $i i32) (local $j i32) {_open(sort, "$s", "$t")[0]}
    {_open(sort, "$s", "$t")[1]}
    (loop $next
      (if (i32.gt_u (i32.add (local.get $i) {t_length}) {s_length})
        (then (return (i32.const 0))))
      (local.set $j (i32.const 0))
      (block $differ (loop $same
        (if (i32.ge_u (local.get $j) {t_length}) (then (return (i32.const 1))))
        (br_if $differ (i32.eqz {_same(sort.basis(), x, y)}))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $same)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $next))
    unreachable)"""


def _map(sort: smt.ArraySortRef) -> str:
    """``SeqMap`` of a function of ``sort``."""
    domain, result = smt.SeqSort(sort.domain()), smt.SeqSort(sort.range())
    r, length = _buffer(result), _field(domain, "$s", "length")
    f_s_i = f"(call {_apply_name(sort)} (local.get $f) {_element(domain, '$s', '(local.get $i)')})"
    # array.new needs an initial element: the first one of the result.
    return f"""  (func $map.{_sort_key(sort)} (param $f {wasm_type(sort)}) (param $s {wasm_type(domain)}) (result {wasm_type(result)}) (local $r (ref {r})) (local $i i32) {_open(domain, "$s")[0]}
    {_open(domain, "$s")[1]}
    (if (i32.eqz {length}) (then (return (array.new_fixed {r} 0))))
    (local.set $r (array.new {r} {f_s_i} {length}))
    (loop $next
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (if (i32.ge_u (local.get $i) {length}) (then (return (local.get $r))))
      (array.set {r} (local.get $r) (local.get $i) {f_s_i})
      (br $next))
    unreachable)"""


def _foldl(sort: smt.ArraySortRef) -> str:
    """``SeqFoldLeft`` with a function of ``sort``, from accumulator and element to accumulator."""
    domain = smt.SeqSort(smt.domains(sort)[1])
    acc, s_i = wasm_type(sort.range()), _element(domain, "$s", "(local.get $i)")
    return f"""  (func $foldl.{_sort_key(sort)} (param $f {wasm_type(sort)}) (param $a {acc}) (param $s {wasm_type(domain)}) (result {acc}) (local $i i32) {_open(domain, "$s")[0]}
    {_open(domain, "$s")[1]}
    (loop $next
      (if (i32.ge_u (local.get $i) {_field(domain, "$s", "length")}) (then (return (local.get $a))))
      (local.set $a (call {_apply_name(sort)} (local.get $f) (local.get $a) {s_i}))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $next))
    unreachable)"""


def _apply(sort: smt.ArraySortRef, lambdas: list["_Lambda"]) -> str:
    """``Select`` on ``sort``: dispatch on how the function value was built.

    ``K(v)`` is ``v`` everywhere; ``Store(f, k, v)`` is ``v`` at ``k`` and ``f``
    elsewhere; a lambda calls its body with the variables it captured. A
    multi-index array takes one parameter per index.
    """
    name, result = _type_name(sort), wasm_type(sort.range())
    domains = smt.domains(sort)
    indices = " ".join(f"(local.get $a{k})" for k in range(len(domains)))

    def field(struct: str, j: int) -> str:
        return f"(struct.get {struct} {j} (ref.cast (ref {struct}) (local.get $f)))"

    code = "unreachable"  # every value is built by K, Store or a lambda
    for lam in reversed(lambdas):
        fields = " ".join(field(lam.struct, j) for j in range(len(lam.captured)))
        call = f"(return_call {lam.function} {fields} {indices})"
        code = f"(if (result {result}) (ref.test (ref {lam.struct}) (local.get $f)) (then {call}) (else {code}))"
    # A Store's fields: the base, one key per index, then the value.
    store = f"{name}.Store"
    base, value = field(store, 0), field(store, 1 + len(domains))
    # Compare keys left to right and stop at the first that differs: _same
    # may be a call (datatypes, floats) or trap (functions).
    key_is_a = "(i32.const 1)"
    for k, domain in reversed(list(enumerate(domains))):
        same = _same(domain, field(store, 1 + k), f"(local.get $a{k})")
        key_is_a = f"(if (result i32) {same} (then {key_is_a}) (else (i32.const 0)))"
    at_store = (
        f"(if (result {result}) {key_is_a} (then {value})"
        f" (else (return_call {_apply_name(sort)} {base} {indices})))"
    )
    code = f"(if (result {result}) (ref.test (ref {store}) (local.get $f)) (then {at_store}) (else {code}))"
    const = f"{name}.K"
    code = f"(if (result {result}) (ref.test (ref {const}) (local.get $f)) (then {field(const, 0)}) (else {code}))"
    params = "".join(f" (param $a{k} {wasm_type(d)})" for k, d in enumerate(domains))
    return (
        f"  (func {_apply_name(sort)} (param $f (ref {name})){params}"
        f" (result {result})\n    {code})"
    )


def _function_equality(sort: smt.ArraySortRef) -> str:
    """Equality of function values: equal if the same reference, otherwise traps."""
    typ = wasm_type(sort)
    return (
        f"  (func {_eq_name(sort)} (param $x {typ}) (param $y {typ}) (result i32)\n"
        "    (if (result i32) (ref.eq (local.get $x) (local.get $y))"
        " (then (i32.const 1)) (else unreachable)))"
    )


def _flat(sort: smt.SortRef) -> tuple[list[str], list[str]]:
    """Types and helpers for a flat array: a persistent array as diffs (Baker).

    A value is a node. The newest version holds the data array; an older one is
    a diff ``(i, old, next)``: the same as ``next`` except that index ``i`` holds
    ``old``. ``set`` on the newest version writes in place, makes the new node,
    and turns the old node into a diff, so every version keeps its contents and
    writing in place is never observable. ``set`` on an old version copies.
    """
    name, typ, key = _type_name(sort), wasm_type(sort), _sort_key(sort)
    domain, range_ = FLAT_SORTS[sort]
    data, size = f"{name}.data", 1 << bit_width(domain)
    idx, val, bits = wasm_type(domain), wasm_type(range_), bit_width(range_)
    storage = "i8" if bits <= 8 else "i16" if bits <= 16 else val
    get = "array.get_u" if storage in ("i8", "i16") else "array.get"

    def newest(array: str) -> str:
        return f"(struct.new {name} {array} ({idx}.const 0) ({val}.const 0) (ref.null {name}))"

    types = [
        f"(type {data} (array (mut {storage})))",
        # data (null for a diff), diff index, diff value, next version
        f"(type {name} (struct (field (mut (ref null {data}))) (field (mut {idx}))"
        f" (field (mut {val})) (field (mut (ref null {name})))))",
    ]
    functions = [
        f"""  (func $const.{key} (param $x {val}) (result {typ})
    {newest(f"(array.new {data} (local.get $x) (i32.const {size}))")})""",
        f"""  (func $get.{key} (param $v {typ}) (param $i {idx}) (result {val}) (local $n (ref null {name}))
    (local.set $n (local.get $v))
    (loop $walk (result {val})
      (if (result {val}) (ref.is_null (struct.get {name} 0 (local.get $n)))
        (then (if (result {val}) ({idx}.eq (struct.get {name} 1 (local.get $n)) (local.get $i))
          (then (struct.get {name} 2 (local.get $n)))
          (else (local.set $n (struct.get {name} 3 (local.get $n))) (br $walk))))
        (else ({get} {data} (struct.get {name} 0 (local.get $n)) (local.get $i))))))""",
        # The contents of v in a new data array.
        f"""  (func $copy.{key} (param $v {typ}) (result (ref {data})) (local $d (ref null {data})) (local $src (ref null {data}))
    (local.set $src (struct.get {name} 0 (local.get $v)))
    (if (ref.is_null (local.get $src))
      (then
        (local.set $d (call $copy.{key} (ref.as_non_null (struct.get {name} 3 (local.get $v)))))
        (array.set {data} (local.get $d) (struct.get {name} 1 (local.get $v)) (struct.get {name} 2 (local.get $v))))
      (else
        (local.set $d (array.new_default {data} (i32.const {size})))
        (array.copy {data} {data} (local.get $d) (i32.const 0) (local.get $src) (i32.const 0) (i32.const {size}))))
    (ref.as_non_null (local.get $d)))""",
        f"""  (func $set.{key} (param $v {typ}) (param $i {idx}) (param $x {val}) (result {typ}) (local $d (ref null {data})) (local $new (ref null {name}))
    (local.set $d (struct.get {name} 0 (local.get $v)))
    (if (ref.is_null (local.get $d))
      (then
        (local.set $new {newest(f"(call $copy.{key} (local.get $v))")})
        (local.set $d (struct.get {name} 0 (local.get $new))))
      (else
        (local.set $new {newest("(local.get $d)")})
        (struct.set {name} 1 (local.get $v) (local.get $i))
        (struct.set {name} 2 (local.get $v) ({get} {data} (local.get $d) (local.get $i)))
        (struct.set {name} 3 (local.get $v) (local.get $new))
        (struct.set {name} 0 (local.get $v) (ref.null {data}))))
    (array.set {data} (local.get $d) (local.get $i) (local.get $x))
    (ref.as_non_null (local.get $new)))""",
        f"""  (func {_eq_name(sort)} (param $a {typ}) (param $b {typ}) (result i32) (local $x (ref null {data})) (local $y (ref null {data})) (local $k i32)
    (if (ref.eq (local.get $a) (local.get $b)) (then (return (i32.const 1))))
    (local.set $x (call $copy.{key} (local.get $a)))
    (local.set $y (call $copy.{key} (local.get $b)))
    (loop $next
      (if ({val}.ne ({get} {data} (local.get $x) (local.get $k)) ({get} {data} (local.get $y) (local.get $k)))
        (then (return (i32.const 0))))
      (local.set $k (i32.add (local.get $k) (i32.const 1)))
      (br_if $next (i32.lt_u (local.get $k) (i32.const {size}))))
    (i32.const 1))""",
    ]
    return types, functions


def _datatype_types(sort: smt.DatatypeSortRef) -> list[str]:
    """An abstract struct type for ``sort``, and a final subtype per constructor."""
    name = _type_name(sort)
    lines = [f"(type {name} (sub (struct)))"]
    for i in range(sort.num_constructors()):
        constructor = sort.constructor(i)
        fields = "".join(
            f" (field {wasm_type(constructor.domain(j))})"
            for j in range(constructor.arity())
        )
        lines.append(
            f"(type {_struct(sort, constructor)} (sub final {name} (struct{fields})))"
        )
    return lines


def _array_types(sort: smt.ArraySortRef, lambdas: list["_Lambda"]) -> list[str]:
    """An abstract struct type for a function sort; subtypes for K, Store and each lambda."""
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


class _Module:
    """The wasm functions needed so far, one per defined function symbol."""

    def __init__(self, equations: Sequence[kd.Proof] = ()) -> None:
        self.equations: dict[smt.FuncDeclRef, kd.kernel.Unfolding] = {}
        for pf in equations:
            defn = _equation(pf)
            if defn.decl in self.equations:
                raise ValueError(f"two equations for {defn.decl}")
            self.equations[defn.decl] = defn
        self.names: dict[smt.FuncDeclRef, str] = {}
        self.pending: list[smt.FuncDeclRef] = []
        self.functions: list[str] = []
        # A Stepper's array variables: id -> the code reading index $i of it
        self.state_arrays: dict[int, str] = {}
        self.used_names: set[str] = set()
        self.definitions: list[kd.kernel.Unfolding] = []
        self.heap_sorts: dict[str, smt.SortRef] = {}
        self.floats: set[str] = set()  # f32, f64: they need the float helpers
        self.lambdas: dict[tuple[int, tuple[int, ...]], _Lambda] = {}
        self.pending_lambdas: list[_Lambda] = []
        self.strings: dict[tuple[int, ...], str] = {}  # contents -> data segment
        self.sequence_loops: dict[str, str] = {}  # contains, map, foldl: name -> code
        self.datatype_positions: dict[
            tuple[int, smt.DatatypeSortRef], dict[smt.FuncDeclRef, tuple[int, int]]
        ] = {}

    def positions(
        self, sort: smt.DatatypeSortRef
    ) -> dict[smt.FuncDeclRef, tuple[int, int]]:
        """Cache the positions of recognizers and accessors for this compilation."""
        # Z3 AST IDs used by sort equality are local to a context.
        key = (id(sort.ctx), sort)
        if key not in self.datatype_positions:
            positions = {}
            for i in range(sort.num_constructors()):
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

    def function_name(self, decl: smt.FuncDeclRef) -> str:
        """The wasm name of a defined function symbol, queuing it for compilation.

        An operation on flat arrays is a helper that stands for its definition,
        and a SIMD intrinsic is an instruction that does.
        """
        if decl not in self.names and decl in INTRINSICS:
            self.names[decl] = INTRINSICS[decl]
            self.definitions.append(kd.kernel.defns[decl])
        elif decl not in self.names and decl in FLAT_OPS:
            op = FLAT_OPS[decl]
            sort = decl.range() if op == "const" else decl.domain(0)
            self.names[decl] = f"${op}.{_sort_key(sort)}"
            self.definitions.append(kd.kernel.defns[decl])
        elif decl not in self.names:
            self.names[decl] = self.fresh_name(decl.name())
            self.pending.append(decl)
        return self.names[decl]

    def use_sort(self, sort: smt.SortRef) -> None:
        """Record a heap sort, and the sorts it is built from."""
        sort = _held_as(sort)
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

    def add_function(
        self,
        name: str,
        params: list[smt.ExprRef],
        body: smt.ExprRef | list[smt.ExprRef],
        export: str | None = None,
    ) -> None:
        """Compile ``params |-> body`` into the wasm function ``name``. A list of
        bodies is a function with several results, sharing their common subterms."""
        self.functions.append(_Function(self, params).compile(name, body, export))

    def finish(self) -> str:
        """Compile every queued definition and lambda, and return the module text."""
        while self.pending or self.pending_lambdas:
            if self.pending:
                decl = self.pending.pop()
                definition = self.equations.get(decl) or kd.kernel.defns[decl]
                self.definitions.append(definition)
                self.add_function(self.names[decl], definition.args, definition.body)
            else:
                lam = self.pending_lambdas.pop()
                variables, body = kd.utils.open_binder(lam.term)
                self.add_function(lam.function, lam.captured + variables, body)
        runtime = _runtime("i32") + _runtime("i64") + _INT_RUNTIME
        runtime += "".join(_float_runtime(typ) for typ in sorted(self.floats))
        types: list[str] = []
        functions: list[str] = []
        for sort in self.heap_sorts.values():
            if sort in FLAT_SORTS:
                flat_types, flat_functions = _flat(sort)
                types += flat_types
                functions += flat_functions
            elif isinstance(sort, smt.DatatypeSortRef):
                types += _datatype_types(sort)
                functions.append(_equality(sort))
            elif isinstance(sort, smt.SeqSortRef):
                types += _sequence_types(sort)
                functions += _sequence_functions(sort)
            elif isinstance(sort, smt.ArraySortRef):
                lams = [lam for lam in self.lambdas.values() if lam.term.sort() == sort]
                types += _array_types(sort, lams)
                functions += [_apply(sort, lams), _function_equality(sort)]
        if any(isinstance(sort, smt.SeqSortRef) for sort in self.heap_sorts.values()):
            types.append(MARK_TYPE)
            functions.append(_MARK_RUNTIME)
        # One recursive group, so heap types may mention each other.
        rec = "\n  (rec\n    " + "\n    ".join(types) + ")" if types else ""
        functions += self.sequence_loops.values()
        functions += self.functions
        functions += [_data(name, chars) for chars, name in self.strings.items()]
        return (
            "(module" + rec + _reachable(runtime + "\n" + "\n".join(functions)) + ")\n"
        )


class _Function:
    """Compiles the body of one wasm function."""

    def __init__(self, module: _Module, params: list[smt.ExprRef]) -> None:
        self.module = module
        self.params = params
        self.env: dict[int, str] = {}  # term id -> the local holding its value
        self.uses: dict[int, int] = {}  # term id -> number of parents
        self.locals: list[tuple[str, str]] = []
        # Locals holding a value now, and ones free again after a branch, by type
        self.live: list[tuple[str, str]] = []
        self.free: dict[str, list[str]] = {}
        self.counter = 0
        for index, param in enumerate(params):
            assert smt.is_const(param), f"parameter {param} is not a constant"
            module.use_sort(param.sort())
            self.env[param.get_id()] = (
                f"$p{index}_{_identifier(param.decl().name())[1:]}"
            )

    def compile(
        self, name: str, body: smt.ExprRef | list[smt.ExprRef], export: str | None
    ) -> str:
        """The text of the whole function."""
        bodies = body if isinstance(body, list) else [body]
        for b in bodies:
            self.count_uses(b)
        # Computed in order, so a subterm shared between results is computed once
        result = " ".join(self.expr(b, tail=len(bodies) == 1) for b in bodies)
        results = " ".join(wasm_type(b.sort()) for b in bodies)
        params = " ".join(
            f"(param {self.env[param.get_id()]} {wasm_type(param.sort())})"
            for param in self.params
        )
        locals_ = " ".join(f"(local {local} {typ})" for local, typ in self.locals)
        exported = f' (export "{export}")' if export is not None else ""
        lines = [
            f"  (func {name}{exported} {params} (result {results}) {locals_}",
            f"    {result})",
        ]
        return "\n".join(lines)

    def fresh_local(self, typ: str, hint: str = "t") -> str:
        """A local of type ``typ`` not holding a value."""
        if self.free.get(typ):
            local = self.free[typ].pop()
        else:
            self.counter += 1
            local = f"${hint}{self.counter}"
            self.locals.append((local, typ))
        self.live.append((local, typ))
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
        saved, mark = dict(self.env), len(self.live)
        code = self.expr(term, tail)
        self.env = saved
        # The locals the branch set are free for the next one
        for local, typ in self.live[mark:]:
            self.free.setdefault(typ, []).append(local)
        del self.live[mark:]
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
        if kind == z3.Z3_OP_UNINTERPRETED and decl in INTRINSICS:
            name = self.module.function_name(decl)
            return f"({name} {' '.join(self.expr(arg) for arg in args)})"
        if kind == z3.Z3_OP_UNINTERPRETED:
            if decl not in kd.kernel.defns and decl not in self.module.equations:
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
        if kind in _DATATYPE_OPS:
            return self.datatype(term, kind, args)
        if kind in _SEQUENCE_OPS:
            return self.sequence(term, kind, args)
        if isinstance(term, smt.SeqRef) and term.is_string_value():
            chars = _string_chars(term)
            if max(chars, default=0) > MAX_CHAR:
                raise NotImplementedError(f"{term} has a character that is not a Char")
            segment = self.module.string(chars)
            size = f"(i32.const {len(chars)})"
            data = f"(array.new_data {_buffer(term.sort())} {segment} (i32.const 0) {size})"
            return data
        # simplify turns s[i] into If(in range, seq.nth_i(s, i), seq.nth_u(s, i)).
        if kind == z3.Z3_OP_INTERNAL and decl.name() == "seq.nth_i":
            return self.sequence(term, z3.Z3_OP_SEQ_NTH, args)
        if kind == z3.Z3_OP_INTERNAL and decl.name() == "seq.nth_u":
            return "(unreachable)"
        if kind == z3.Z3_OP_SELECT and args[0].get_id() in self.module.state_arrays:
            read = self.module.state_arrays[args[0].get_id()]
            return read.replace("(local.get $i)", self.expr(args[1]))
        if kind == z3.Z3_OP_SELECT:
            op = "return_call" if tail else "call"
            codes = " ".join(self.expr(arg) for arg in args)
            return f"({op} {_apply_name(args[0].sort())} {codes})"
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
        if kind in _BV_COMPARE and wasm_type(args[0].sort()) == "v128":
            raise NotImplementedError(
                f"cannot compile {term}: only lanewise intrinsics on 128 bits"
            )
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
        # The datatype this builds or takes apart
        own = term.sort() if kind == z3.Z3_OP_DT_CONSTRUCTOR else args[0].sort()
        if own in FLAT_SORTS:
            raise NotImplementedError(
                f"cannot compile {term}: flat arrays are used through const, get, set and =="
            )
        if _is_newtype(own):
            # held as its field: the constructor and accessor are the identity
            if kind in (z3.Z3_OP_DT_IS, z3.Z3_OP_DT_RECOGNISER):
                return "(i32.const 1)"
            return self.expr(args[-1])
        if kind == z3.Z3_OP_DT_CONSTRUCTOR:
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
        if j < 0:
            return f"(ref.test (ref {struct}) {self.expr(args[0])})"
        return (
            f"(struct.get {struct} {j} (ref.cast (ref {struct}) {self.expr(args[0])}))"
        )

    def literal(self, term: smt.ExprRef) -> list[smt.ExprRef] | None:
        """The elements of a ``Concat`` with only ``Unit`` leaves, else ``None``.

        z3 nests ``Concat(Unit(a), Unit(b), Unit(c))`` as binary nodes. A shared
        inner ``Concat`` counts as a leaf: it is compiled once, into a local.
        """
        elements, todo = [], term.children()[::-1]
        while todo:
            part = todo.pop()
            shared = self.uses.get(part.get_id(), 0) > 1
            if smt.is_app_of(part, z3.Z3_OP_SEQ_UNIT):
                if shared:  # as in [e, e], where both Units are one term
                    self.keep(part.arg(0))
                elements.append(part.arg(0))
            elif smt.is_app_of(part, z3.Z3_OP_SEQ_CONCAT) and not shared:
                todo.extend(part.children()[::-1])
            else:
                return None
        return elements

    def sequence(self, term: smt.ExprRef, kind: int, args: list[smt.ExprRef]) -> str:
        """Compile a sequence operation. ``Nth`` out of range traps (z3 leaves it unspecified)."""
        if kind == z3.Z3_OP_SEQ_CONCAT:
            elements = self.literal(term)
            if elements is not None:
                values = " ".join(self.expr(element) for element in elements)
                array = (
                    f"(array.new_fixed {_buffer(term.sort())} {len(elements)} {values})"
                )
                return array

            def unit(arg: smt.ExprRef) -> bool:
                """Is ``arg`` a ``Unit`` with no other use?"""
                return (
                    smt.is_app_of(arg, z3.Z3_OP_SEQ_UNIT)
                    and self.uses[arg.get_id()] < 2
                )

            key, rest = _sort_key(term.sort()), args[1:]
            if unit(args[0]):
                code = f"(call $push_front.{key} {self.expr(args[0].arg(0))} {self.expr(args[1])})"
                rest = args[2:]
            else:
                code = self.expr(args[0])
            for arg in rest:
                if unit(arg):
                    code = f"(call $push.{key} {code} {self.expr(arg.arg(0))})"
                else:
                    code = f"(call $concat.{key} {code} {self.expr(arg)})"
            return code
        codes = [self.expr(arg) for arg in args]
        if kind == z3.Z3_OP_SEQ_LENGTH:
            return f"(i64.extend_i32_u (call $length.{_sort_key(args[0].sort())} {codes[0]}))"
        if kind == z3.Z3_OP_SEQ_NTH:
            return f"(call $nth.{_sort_key(args[0].sort())} {codes[0]} {codes[1]})"
        if kind in _SEQUENCE_LOOPS:
            op, function = _SEQUENCE_LOOPS[kind]
            name = f"${op}.{_sort_key(args[0].sort())}"
            self.module.sequence_loops[name] = function(args[0].sort())
            return f"(call {name} {' '.join(codes)})"
        sort, key = term.sort(), _sort_key(term.sort())
        if kind == z3.Z3_OP_SEQ_EMPTY:
            return f"(array.new_fixed {_buffer(sort)} 0)"
        if kind == z3.Z3_OP_SEQ_UNIT:
            return f"(array.new_fixed {_buffer(sort)} 1 {codes[0]})"
        if kind == z3.Z3_OP_SEQ_AT:
            return f"(call $extract.{key} {codes[0]} {codes[1]} (i64.const 1))"
        if kind == z3.Z3_OP_SEQ_EXTRACT:
            return f"(call $extract.{key} {' '.join(codes)})"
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
            return f"(call $int.neg {self.expr(args[0])})"
        if kind == z3.Z3_OP_CHAR_TO_INT:
            return f"(i64.extend_i32_u {self.expr(args[0])})"
        if (
            kind in (z3.Z3_OP_BV2INT, z3.Z3_OP_SBV2INT)
            and bit_width(args[0].sort()) > 64
        ):
            raise NotImplementedError(f"cannot compile {term}")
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


def _equation(pf: kd.Proof) -> kd.kernel.Unfolding:
    """``pf`` as an unfolding, if it proves ``ForAll(xs, f(xs) == e)``."""
    if not isinstance(pf, kd.Proof):
        raise TypeError(f"{pf} is not a proof")
    try:
        defn = kd.kernel.make_unfolding(pf)
    except AssertionError:
        defn = None
    if defn is None or not smt.is_uninterp(defn.decl):
        raise ValueError(f"not an equation ForAll(xs, f(xs) == e): {pf}")
    return defn


def compile_module(
    entries: dict[str, tuple[list[smt.ExprRef], smt.ExprRef]],
    equations: Sequence[kd.Proof] = (),
) -> tuple[str, list[kd.kernel.Unfolding]]:
    """WAT for a module exporting ``name`` as ``params |-> body`` for each entry,
    and the definitions and equations whose bodies it compiled."""
    module = _Module(equations)
    for export, (params, body) in entries.items():
        module.add_function(
            module.fresh_name("entry_" + export), list(params), body, export
        )
    return module.finish(), module.definitions


# Op tables and runtime helpers.

_V128_OPS = {z3.Z3_OP_BAND: "and", z3.Z3_OP_BOR: "or", z3.Z3_OP_BXOR: "xor"}


def _reachable(items: str) -> str:
    """The top-level ``items`` without the functions nothing calls: the
    runtime and per-sort helpers a module does not use. Exported functions
    and everything other than a function are kept."""
    parts = re.split(r"\n  (?=\()", items)
    named: dict[str, int] = {}
    for k, part in enumerate(parts):
        match = re.match(r"\(func (\$[^\s()]+)", part)
        if match and "(export" not in part.split("\n", 1)[0]:
            named[match.group(1)] = k
    live = set(range(len(parts))) - set(named.values())
    todo = list(live)
    while todo:
        for name in re.findall(
            r"(?:call|ref\.func|func) (\$[^\s()]+)", parts[todo.pop()]
        ):
            if name in named and named[name] not in live:
                live.add(named[name])
                todo.append(named[name])
    return "\n  ".join(part for k, part in enumerate(parts) if k in live)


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
