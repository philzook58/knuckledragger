"""Arrays written in place, for the sorts passed as ``mutable=``.

``_compile`` asks ``is_mutable`` and calls three functions for a sort named ``$T``:
``$T.K``, ``$T.Store`` and ``$apply.T``. Elsewhere it builds structs and walks them.

A value of the sort is a handle, an ``i64`` holding ``version << 20 | page``. From that
page on, linear memory has the array's current handle, the default (the argument of
``K``), a log of the last ``LOG`` writes, and the elements.

- ``Store`` on the current version logs the old element, writes in place, and returns
  the next version.
- ``Select`` on the current version is a load. On an older one it searches the writes
  made since: the first to that slot logged what the version held.
- ``Store`` on an older version copies the array first. Version 0 has only the default,
  so there is nothing to copy: ``{}`` can start many dicts.
- A version more than ``LOG`` writes old is lost: using it traps.

After Kumar, Blelloch and Harper, "Parallel Functional Arrays" (POPL 2017). They copy
the array when the log fills, so nothing is lost.

Keys of up to 24 bits are the index of their element. Wider ones, and ``Int``, use a
hash table with linear probing, which traps when it is full. A slot keeps its key for
good, also when an older version is read, so only elements need the log.

Elements are stored by value, as the scalars in them: a datatype is the number of its
constructor, if it has several, and then the fields of every constructor. They are
XORed with the default, so memory that was never written, which is zero, holds the
default. The operating system only provides the pages that are used.

Reading a field, as in ``d[k].val.left``, only loads the scalars (``read_part``), and
storing ``Some(Node(a, b))`` only computes them (``element``). Neither builds a struct.

Nothing is freed during a call, so many copies of a big array run out of memory, which
traps too. A version has 44 bits: they would wrap after hours of writing to one array.
"""

from __future__ import annotations

from collections.abc import Generator, Iterable, Iterator, Mapping
from contextlib import contextmanager
from contextvars import ContextVar

import z3

import kdrag.smt as smt
from kdrag.contrib.wasm import _compile  # it imports this module: use only in functions

LOG = 256  # a power of 2
PAGE = 4096  # bytes: arrays start at multiples of it
MAX_PAGES = 1 << 20  # 4 GiB in all
DIRECT_BITS = 24  # keys up to this wide are used as the index
HASH_BITS = 16  # the default table size for wider ones

# The array sorts this compilation holds in place, by their key, and the log2 of their
# number of slots. A context variable because wasm_type, called everywhere, needs it.
_sorts: ContextVar[dict[str, int]] = ContextVar("mutable", default={})


def is_mutable(sort: smt.SortRef) -> bool:
    """Is ``sort`` an array sort held in place?"""
    return (
        isinstance(sort, smt.ArraySortRef) and _compile._sort_key(sort) in _sorts.get()
    )


@contextmanager
def using(
    mutable: Iterable[smt.SortRef] | Mapping[smt.SortRef, int],
) -> Generator[None]:
    """Hold these sorts in place, after checking that this is possible."""
    sizes = {}
    for sort in mutable:
        if not (isinstance(sort, smt.ArraySortRef) and _has_scalar_key(sort)):
            raise NotImplementedError(
                f"mutable: {sort} is not an array from one Bool, BitVec, Int or Char"
            )
        if not _is_flat(sort.range()):
            raise NotImplementedError(
                f"mutable: {sort.range()} does not have a fixed size, so {sort} can't store it in place"
            )
        width = _compile.bit_width(sort.domain())
        bits = width if width <= DIRECT_BITS else HASH_BITS
        if isinstance(mutable, Mapping):
            bits = min(width, mutable[sort])
        sizes[_compile._sort_key(sort)] = bits
    token = _sorts.set(sizes)
    try:
        yield
    finally:
        _sorts.reset(token)


def _has_scalar_key(sort: smt.ArraySortRef) -> bool:
    domains = smt.domains(sort)
    return (
        len(domains) == 1
        and not isinstance(domains[0], smt.FPSortRef)
        and not _compile._is_heap(domains[0])
    )


def _is_flat(sort: smt.SortRef, inside: tuple[smt.SortRef, ...] = ()) -> bool:
    """Is a value of ``sort`` a fixed number of scalars?"""
    if isinstance(sort, smt.DatatypeSortRef):
        return sort not in inside and all(
            _is_flat(part, (*inside, sort)) for part in _compile._parts(sort)
        )
    return not _compile._is_heap(sort)


# A scalar of an element: its wasm type, its size in bytes, and code for its value.
Scalar = tuple[str, int, str]


def _scalars(sort: smt.SortRef, x: str) -> list[Scalar]:
    """The scalars in the value ``x``. Fields of the other constructors are zero."""
    if not isinstance(sort, smt.DatatypeSortRef):
        typ = _compile.wasm_type(sort)
        if isinstance(sort, smt.FPSortRef):
            bits = _compile._bits_type(typ)
            return [(bits, int(typ[1:]) // 8, f"({bits}.reinterpret_{typ} {x})")]
        width = next(w for w in (1, 2, 4, 8) if _compile.bit_width(sort) <= 8 * w)
        return [(typ, width, x)]
    number, fields = "(i32.const 0)", []
    for i in range(sort.num_constructors()):
        constructor = sort.constructor(i)
        struct = _compile._struct(sort, constructor)
        built = f"(ref.test (ref {struct}) {x})"
        if constructor.arity() == 0:
            built = f"(ref.eq {x} {_compile._constant(i)})"
        if i > 0:
            number = f"(if (result i32) {built} (then (i32.const {i})) (else {number}))"
        for j in range(constructor.arity()):
            field = f"(struct.get {struct} {j} (ref.cast (ref {struct}) {x}))"
            for typ, width, code in _scalars(constructor.domain(j), field):
                code = (
                    f"(if (result {typ}) {built} (then {code}) (else ({typ}.const 0)))"
                )
                fields.append((typ, width, code))
    if sort.num_constructors() == 1:
        return fields
    return [("i32", 4, number), *fields]


def _value(sort: smt.SortRef, scalars: Iterator[str]) -> str:
    """The value of ``sort`` with these scalars: the inverse of ``_scalars``."""
    if isinstance(sort, smt.FPSortRef):
        typ = _compile.wasm_type(sort)
        return f"({typ}.reinterpret_{_compile._bits_type(typ)} {next(scalars)})"
    if not isinstance(sort, smt.DatatypeSortRef):
        return next(scalars)
    number = next(scalars) if sort.num_constructors() > 1 else ""
    values = []
    for i in range(sort.num_constructors()):
        constructor = sort.constructor(i)
        fields = [
            _value(constructor.domain(j), scalars) for j in range(constructor.arity())
        ]
        struct = _compile._struct(sort, constructor)
        values.append(
            f"(struct.new {struct} {' '.join(fields)})"
            if fields
            else _compile._constant(i)
        )
    code, typ = values[0], _compile.wasm_type(sort)
    for i, value in enumerate(values[1:], 1):
        code = f"(if (result {typ}) (i32.eq {number} (i32.const {i})) (then {value}) (else {code}))"
    return code


def read_part(function: _compile._Function, term: smt.ExprRef) -> str | None:
    """Code for accessors and recognizers applied to an element, without building it.

    None if ``term`` is something else, or if a value on the way was already built.
    """
    path, read = [], term
    while smt.is_app(read) and read.decl().kind() in _PARTS:
        path.append(read.decl())
        read = read.arg(0)
        if read.get_id() in function.env:
            return None
    if not path or not (smt.is_app(read) and read.decl().kind() == z3.Z3_OP_SELECT):
        return None
    array, sort = read.arg(0).sort(), read.sort()
    if not is_mutable(array):
        return None

    # The scalars of the element are in locals from its first read on.
    key, scalars = read.get_id(), _scalars(sort, "")
    load = ""
    if (key, 0) not in function.env:
        codes = " ".join(function.expr(arg) for arg in read.children())
        load = f"(call {_compile._type_name(array)}.load {codes})"
        for n, (typ, _, _) in enumerate(scalars):
            function.env[key, n] = function.fresh_local(typ)
        for n in reversed(range(len(scalars))):
            load += f" (local.set {function.env[key, n]})"
    values = [f"(local.get {function.env[key, n]})" for n in range(len(scalars))]

    # Follow the path. An accessor of another constructor's field traps.
    checks, code = [], None
    for decl in reversed(path):
        assert isinstance(sort, smt.DatatypeSortRef)
        i, j = function.module.positions(sort)[decl]
        several = sort.num_constructors() > 1
        is_i = f"(i32.eq {values[0]} (i32.const {i}))" if several else "(i32.const 1)"
        if j < 0:
            code = is_i
            continue
        if several:
            checks.append(is_i)
        fields = [
            (a, b)
            for a in range(sort.num_constructors())
            for b in range(sort.constructor(a).arity())
        ]
        sizes = [len(_scalars(sort.constructor(a).domain(b), "")) for a, b in fields]
        n = fields.index((i, j))
        start = int(several) + sum(sizes[:n])
        values = values[start : start + sizes[n]]
        sort = sort.constructor(i).domain(j)
    if code is None:
        code = _value(sort, iter(values))
    typ = _compile.wasm_type(term.sort())
    for check in reversed(checks):
        code = f"(if (result {typ}) {check} (then {code}) (else unreachable))"
    # Not in a block: a reference set in one counts as unset after it.
    return f"{load} {code}"


_PARTS = {z3.Z3_OP_DT_ACCESSOR, z3.Z3_OP_DT_IS, z3.Z3_OP_DT_RECOGNISER}


def element(
    function: _compile._Function, array: smt.ArraySortRef, term: smt.ExprRef
) -> str:
    """Code that leaves the scalars of ``term`` on the stack, to store them."""
    if not isinstance(term.sort(), smt.DatatypeSortRef):
        return " ".join(
            code for _, _, code in _scalars(term.sort(), function.expr(term))
        )
    if _is_built(function, term):
        return " ".join(_built(function, term))
    return f"(call {_compile._type_name(array)}.split {function.expr(term)})"


def _is_built(function: _compile._Function, term: smt.ExprRef) -> bool:
    """Is ``term`` constructors applied to scalars, and used only here?"""
    if not isinstance(term.sort(), smt.DatatypeSortRef):
        return True
    return (
        term.decl().kind() == z3.Z3_OP_DT_CONSTRUCTOR
        and term.get_id() not in function.env
        and (function.uses.get(term.get_id(), 0) < 2 or term.num_args() == 0)
        and all(_is_built(function, arg) for arg in term.children())
    )


def _built(function: _compile._Function, term: smt.ExprRef) -> list[str]:
    """The scalars of a ``term`` that ``_is_built``."""
    sort = term.sort()
    if not isinstance(sort, smt.DatatypeSortRef):
        return [code for _, _, code in _scalars(sort, function.expr(term))]
    i, _ = function.module.positions(sort)[term.decl()]
    codes = [f"(i32.const {i})"] if sort.num_constructors() > 1 else []
    for a in range(sort.num_constructors()):
        for b in range(sort.constructor(a).arity()):
            if a == i:
                codes += _built(function, term.arg(b))
            else:
                other = _scalars(sort.constructor(a).domain(b), "")
                codes += [f"({typ}.const 0)" for typ, _, _ in other]
    return codes


RUNTIME = f"""
  (memory $mutable {MAX_PAGES * PAGE >> 16})
  (global $mutable.next (mut i32) (i32.const 0))
  (func $mutable.new (param $pages i32) (result i64) (local $page i32) (local $h i64)
    (local.set $page (global.get $mutable.next))
    (global.set $mutable.next (i32.add (local.get $page) (local.get $pages)))
    (if (i32.gt_u (global.get $mutable.next) (i32.const {MAX_PAGES})) (then unreachable))
    (local.set $h (i64.extend_i32_u (local.get $page)))
    (i64.store $mutable (i32.shl (local.get $page) (i32.const 12)) (local.get $h))
    (local.get $h))"""


def functions(sort: smt.ArraySortRef) -> list[str]:
    """``K``, ``Store``, ``Select`` and their helpers for a mutable ``sort``."""
    name, apply = _compile._type_name(sort), _compile._apply_name(sort)
    key, value = _compile.wasm_type(sort.domain()), _compile.wasm_type(sort.range())
    bits = _sorts.get()[_compile._sort_key(sort)]
    hashed = bits < _compile.bit_width(sort.domain())
    scalars = _scalars(sort.range(), "(local.get $x)")
    types = [typ for typ, _, _ in scalars]
    x = " ".join(f"(param $x{n} {typ})" for n, typ in enumerate(types))

    # Sizes in bytes. An element in a hash table comes after its key.
    offsets = [sum(width for _, width, _ in scalars[:n]) for n in range(len(scalars))]
    element = sum(width for _, width, _ in scalars)
    padded = -(-element // 8) * 8
    entry, stride = 8 + padded, element + (8 if hashed else 0)
    default, log = 16, 16 + padded
    data = log + LOG * entry
    pages = -(-(data + (stride << bits)) // PAGE)
    if pages > MAX_PAGES:
        raise NotImplementedError(f"mutable: {sort} with 2**{bits} slots exceeds 4 GiB")

    def load(n: int, at: str, start: int = 0) -> str:
        """Scalar ``n`` of the element at the address in local ``at``, plus ``start``."""
        typ, width, _ = scalars[n]
        part = "" if 8 * width == int(typ[1:]) else f"{8 * width}_u"
        return (
            f"({typ}.load{part} $mutable offset={start + offsets[n]} (local.get {at}))"
        )

    def store(n: int, at: str, code: str, start: int = 0) -> str:
        """Write scalar ``n`` of an element."""
        typ, width, _ = scalars[n]
        part = "" if 8 * width == int(typ[1:]) else str(8 * width)
        return f"({typ}.store{part} $mutable offset={start + offsets[n]} (local.get {at}) {code})"

    def each(line) -> str:
        """A line of code for each scalar."""
        return "\n    ".join(line(n) for n in range(len(scalars)))

    def xor(n: int, code: str) -> str:
        """Encode or decode scalar ``n`` with the default of the array at ``$b``."""
        return f"({scalars[n][0]}.xor {code} {load(n, '$b', default)})"

    def base(h: str) -> str:
        """The address of the array of a handle: the shift drops the version."""
        return f"(i32.shl (i32.wrap_i64 (local.get {h})) (i32.const 12))"

    def address(b: str, slot: str) -> str:
        """The address of an element."""
        start = data + stride - element
        return f"(i32.add (i32.add (local.get {b}) (i32.const {start})) (i32.mul {slot} (i32.const {stride})))"

    # The address of the log entry of the write that replaced version $h: slot, element.
    logged = (
        f"(i32.add (i32.add (local.get $b) (i32.const {log})) (i32.mul (i32.const {entry})"
        f" (i32.and (i32.wrap_i64 (i64.shr_u (local.get $h) (i64.const 20))) (i32.const {LOG - 1}))))"
    )
    one = f"(i64.const {1 << 20})"  # one version
    lost = (
        f"(i64.gt_u (i64.sub (local.get $now) (local.get $h)) (i64.const {LOG << 20}))"
    )
    is_old = "(i64.ne (i64.load $mutable (local.get $b)) (local.get $h))"

    slot = "(local.get $k)" if key == "i32" else "(i32.wrap_i64 (local.get $k))"
    keep_key = ""
    code = []
    if hashed:
        wide = "(local.get $k)" if key == "i64" else "(i64.extend_i32_u (local.get $k))"
        slot = f"(call {name}.slot (local.get $b) {wide})"
        # A free slot has key 0, so keys are stored with the top bit flipped. That
        # leaves one key that cannot be stored, 2**63.
        flipped = f"(i64.xor {wide} (i64.const {hex(1 << 63)}))"
        keep_key = (
            f"(if (i64.eqz {flipped}) (then unreachable))"
            f"\n    (i64.store $mutable (i32.sub (local.get $a) (i32.const 8)) {flipped})"
        )
        # Hash only the bits above the index, so keys next to each other stay together.
        code.append(
            f"""  (func {name}.slot (param $b i32) (param $k i64) (result i32) (local $s i32) (local $first i32) (local $found i64)
    (local.set $s (i32.and (i32.const {(1 << bits) - 1}) (i32.add (i32.wrap_i64 (local.get $k))
      (i32.wrap_i64 (i64.shr_u (i64.mul (i64.shr_u (local.get $k) (i64.const {bits})) (i64.const 0x9E3779B97F4A7C15)) (i64.const {64 - bits}))))))
    (local.set $first (local.get $s))
    (local.set $k (i64.xor (local.get $k) (i64.const {hex(1 << 63)})))
    (loop $next
      (local.set $found (i64.load $mutable (i32.sub {address("$b", "(local.get $s)")} (i32.const 8))))
      (if (i32.or (i64.eqz (local.get $found)) (i64.eq (local.get $found) (local.get $k))) (then (return (local.get $s))))
      (local.set $s (i32.and (i32.add (local.get $s) (i32.const 1)) (i32.const {(1 << bits) - 1})))
      (br_if $next (i32.ne (local.get $s) (local.get $first))))
    unreachable)"""
        )
    if isinstance(sort.range(), smt.DatatypeSortRef):
        # Select loads the scalars and builds the element.
        got = " ".join(f"(local $w{n} {typ})" for n, typ in enumerate(types))
        sets = " ".join(f"(local.set $w{n})" for n in reversed(range(len(types))))
        built = _value(
            sort.range(), iter(f"(local.get $w{n})" for n in range(len(types)))
        )
        code.append(
            f"""  (func {apply} (param $h i64) (param $k {key}) (result {value}) {got}
    (call {name}.load (local.get $h) (local.get $k)) {sets}
    {built})"""
        )
        splits = "\n    ".join(code for _, _, code in scalars)
        code.append(
            f"""  (func {name}.split (param $x {value}) (result {" ".join(types)})
    {splits})"""
        )
        select, result = f"{name}.load", f"(result {' '.join(types)})"
    else:
        select, result = apply, f"(result {value})"

    def decode(scalar: str) -> str:
        """Only a float is not its scalar."""
        if isinstance(sort.range(), smt.FPSortRef):
            return _value(sort.range(), iter([scalar]))
        return scalar

    return code + [
        f"""  (func {name}.K {x} (result i64) (local $h i64) (local $b i32)
    (local.set $h (call $mutable.new (i32.const {pages})))
    (local.set $b {base("$h")})
    {each(lambda n: store(n, "$b", f"(local.get $x{n})", default))}
    (local.get $h))""",
        f"""  (func {select} (param $h i64) (param $k {key}) {result} (local $b i32) (local $s i32) (local $a i32)
    (local.set $b {base("$h")})
    (local.set $s {slot})
    (local.set $a {address("$b", "(local.get $s)")})
    (if {is_old} (then (local.set $a (call {name}.old (local.get $h) (local.get $s) (local.get $a)))))
    {each(lambda n: decode(xor(n, load(n, "$a"))))})""",
        f"""  ;; where to find what version $h has in slot $s, whose address is $a
  (func {name}.old (param $h i64) (param $s i32) (param $a i32) (result i32) (local $b i32) (local $now i64)
    (local.set $now (i64.load $mutable (local.tee $b {base("$h")})))
    (if {lost} (then unreachable))
    (loop $next
      (if (i32.eq (i32.load $mutable {logged}) (local.get $s))
        (then (return (i32.add {logged} (i32.const 8)))))
      (br_if $next (i64.ne (local.tee $h (i64.add (local.get $h) {one})) (local.get $now))))
    (local.get $a))""",
        f"""  (func {name}.Store (param $h i64) (param $k {key}) {x} (result i64) (local $b i32) (local $s i32) (local $a i32) (local $e i32)
    (local.set $b {base("$h")})
    (if {is_old}
      (then
        (local.set $h (call {name}.copy (local.get $h)))
        (local.set $b {base("$h")})))
    (local.set $s {slot})
    (local.set $a {address("$b", "(local.get $s)")})
    {keep_key}
    (local.set $e {logged})
    (i32.store $mutable (local.get $e) (local.get $s))
    {each(lambda n: store(n, "$e", load(n, "$a"), 8))}
    {each(lambda n: store(n, "$a", xor(n, f"(local.get $x{n})")))}
    (local.set $h (i64.add (local.get $h) {one}))
    (i64.store $mutable (local.get $b) (local.get $h))
    (local.get $h))""",
        f"""  (func {name}.copy (param $old i64) (result i64) (local $h i64) (local $now i64) (local $b i32) (local $c i32) (local $new i64) (local $a i32) (local $e i32)
    (local.set $h (local.get $old))
    (local.set $now (i64.load $mutable (local.tee $b {base("$old")})))
    (local.set $new (call $mutable.new (i32.const {pages})))
    (local.set $c {base("$new")})
    (memory.copy $mutable $mutable (i32.add (local.get $c) (i32.const {default})) (i32.add (local.get $b) (i32.const {default})) (i32.const {padded}))
    ;; version 0 is always from K: Store writes to a copy before anyone sees it
    (if (i64.lt_u (local.get $old) {one}) (then (return (local.get $new))))
    (if {lost} (then unreachable))
    (memory.copy $mutable $mutable (i32.add (local.get $c) (i32.const {data})) (i32.add (local.get $b) (i32.const {data})) (i32.const {stride << bits}))
    ;; undo the writes since, newest first
    (local.set $h (local.get $now))
    (loop $next
      (local.set $h (i64.sub (local.get $h) {one}))
      (local.set $e {logged})
      (local.set $a {address("$c", "(i32.load $mutable (local.get $e))")})
      {each(lambda n: store(n, "$a", load(n, "$e", 8)))}
      (br_if $next (i64.ne (local.get $h) (local.get $old))))
    (local.get $new))""",
    ]
