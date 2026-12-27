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

Keys of up to 24 bits are the index of their element. Others use a hash table with
linear probing, which traps when it is full. A slot keeps its key for good, also when an
older version is read, so only elements need the log. A key can be a datatype, stored by
value too. Keys are compared scalar by scalar, which is z3's equality since fields of the
other constructors are zero. That fails for the many NaNs, so floats can't be in keys.

Elements are stored by value, as the scalars in them: a datatype is the number of its
constructor, if it has several, and then the fields of every constructor. They are
XORed with the default, so memory that was never written, which is zero, holds the
default. The operating system only provides the pages that are used.

Reading a field, as in ``d[k].val.left``, only loads the scalars (``read_part``), and
storing ``Some(Node(a, b))`` only computes them (``flatten``). Neither builds a struct.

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
        if not (isinstance(sort, smt.ArraySortRef) and _has_flat_key(sort)):
            raise NotImplementedError(
                f"mutable: {sort} is not an array from one Bool, BitVec, Int or Char, or a datatype of them"
            )
        if not _is_flat(sort.range()):
            raise NotImplementedError(
                f"mutable: {sort.range()} does not have a fixed size, so {sort} can't store it in place"
            )
        width = _key_width(sort.domain())
        bits = width if width <= DIRECT_BITS else HASH_BITS
        if isinstance(mutable, Mapping):
            bits = min(width, mutable[sort])
        sizes[_compile._sort_key(sort)] = bits
    token = _sorts.set(sizes)
    try:
        yield
    finally:
        _sorts.reset(token)


def _has_flat_key(sort: smt.ArraySortRef) -> bool:
    domains = smt.domains(sort)
    return len(domains) == 1 and _is_flat(domains[0]) and not _has_float(domains[0])


def _has_float(sort: smt.SortRef) -> bool:
    """Is there a float in the flat ``sort``?"""
    if isinstance(sort, smt.DatatypeSortRef):
        return any(_has_float(part) for part in _compile._parts(sort))
    return isinstance(sort, smt.FPSortRef)


def _key_width(sort: smt.SortRef) -> int:
    """How many bits a key has. Datatypes always use a hash table."""
    return 64 if isinstance(sort, smt.DatatypeSortRef) else _compile.bit_width(sort)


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

    Or for a constructor that ``flatten`` evaluated before, from its scalars. None if ``term`` is something else, or if a value on the way was already built.
    """
    if (term.get_id(), 0) in function.env and _is_constructor(term):
        return _value(term.sort(), iter(_locals(function, term)))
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
    load = ""
    if (read.get_id(), 0) not in function.env:
        code = f"(call {_compile._type_name(array)}.load {_place(function, read)})"
        load = _to_locals(function, read, code)
    values = _locals(function, read)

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


def select(function: _compile._Function, term: smt.ExprRef) -> str:
    """Code for ``a[k]``."""
    return (
        f"(call {_compile._type_name(term.arg(0).sort())}.get {_place(function, term)})"
    )


def store(function: _compile._Function, term: smt.ExprRef) -> str:
    """Code for ``Store(a, k, x)`` or ``K(sort, x)``."""
    name = _compile._type_name(term.sort())
    # In the order they run, since a later one reads the locals that an earlier one sets.
    place = _place(function, term) if term.num_args() > 1 else ""
    x = flatten(function, term.arg(term.num_args() - 1), f"{name}.split")
    return f"(call {name}.{'Store' if place else 'K'} {place} {x})"


def _place(function: _compile._Function, term: smt.ExprRef) -> str:
    """The array and the scalars of the key of a ``Select`` or ``Store``."""
    array, key = term.arg(0), term.arg(1)
    split = f"{_compile._type_name(array.sort())}.split_key"
    return f"{function.expr(array)} {flatten(function, key, split)}"


def flatten(function: _compile._Function, term: smt.ExprRef, split: str) -> str:
    """Code that leaves the scalars of ``term`` on the stack.

    ``split`` is the function for values of a datatype that have to be built.
    """
    if not isinstance(term.sort(), smt.DatatypeSortRef):
        return " ".join(
            code for _, _, code in _scalars(term.sort(), function.expr(term))
        )
    if (term.get_id(), 0) in function.env:
        return " ".join(_locals(function, term))
    if not _is_built(function, term):
        return f"(call {split} {function.expr(term)})"
    code = " ".join(_built(function, term))
    if function.uses.get(term.get_id(), 0) < 2:
        return code
    return " ".join([_to_locals(function, term, code), *_locals(function, term)])


def _to_locals(function: _compile._Function, term: smt.ExprRef, code: str) -> str:
    """Set new locals to the scalars of ``term``, which ``code`` leaves on the stack."""
    types = [typ for typ, _, _ in _scalars(term.sort(), "")]
    for n, typ in enumerate(types):
        function.env[term.get_id(), n] = function.fresh_local(typ)
    sets = [
        f"(local.set {function.env[term.get_id(), n]})"
        for n in reversed(range(len(types)))
    ]
    return " ".join([code, *sets])


def _locals(function: _compile._Function, term: smt.ExprRef) -> list[str]:
    """The scalars of ``term`` after ``_to_locals``."""
    return [
        f"(local.get {function.env[term.get_id(), n]})"
        for n in range(len(_scalars(term.sort(), "")))
    ]


def _is_constructor(term: smt.ExprRef) -> bool:
    return smt.is_app(term) and term.decl().kind() == z3.Z3_OP_DT_CONSTRUCTOR


def _is_built(function: _compile._Function, term: smt.ExprRef) -> bool:
    """Is ``term`` constructors applied to scalars, and not in a local as a value?

    A constructor inside must not be used elsewhere, unless it is in locals already:
    what it is applied to would run again there.
    """
    if not isinstance(term.sort(), smt.DatatypeSortRef):
        return True
    return (
        _is_constructor(term)
        and term.get_id() not in function.env
        and all(
            _is_built(function, arg)
            and (
                not isinstance(arg.sort(), smt.DatatypeSortRef)
                or arg.num_args() == 0
                or function.uses.get(arg.get_id(), 0) < 2
                or (arg.get_id(), 0) in function.env
            )
            for arg in term.children()
        )
    )


def _built(function: _compile._Function, term: smt.ExprRef) -> list[str]:
    """The scalars of a ``term`` that ``_is_built``."""
    sort = term.sort()
    if not isinstance(sort, smt.DatatypeSortRef):
        return [code for _, _, code in _scalars(sort, function.expr(term))]
    if (term.get_id(), 0) in function.env:
        return _locals(function, term)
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
    hashed = bits < _key_width(sort.domain())
    keys = _scalars(sort.domain(), "(local.get $k)")
    k = " ".join(f"(param $k{n} {typ})" for n, (typ, _, _) in enumerate(keys))
    get_k = " ".join(f"(local.get $k{n})" for n in range(len(keys)))
    scalars = _scalars(sort.range(), "(local.get $x)")
    types = [typ for typ, _, _ in scalars]
    x = " ".join(f"(param $x{n} {typ})" for n, typ in enumerate(types))

    # Sizes in bytes. An element in a hash table comes after its key, and a datatype
    # after a mark that the slot is used.
    marked = isinstance(sort.domain(), smt.DatatypeSortRef)
    key_offsets = [
        4 * marked + sum(width for _, width, _ in keys[:n]) for n in range(len(keys))
    ]
    key_size = 4 + sum(width for _, width, _ in keys) if marked else 8
    offsets = [sum(width for _, width, _ in scalars[:n]) for n in range(len(scalars))]
    element = sum(width for _, width, _ in scalars)
    padded = -(-element // 8) * 8
    entry, stride = 8 + padded, element + (key_size if hashed else 0)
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

    slot = "(local.get $k0)" if key == "i32" else "(i32.wrap_i64 (local.get $k0))"
    keep_key = ""
    code = []
    if hashed:
        slot = f"(call {name}.slot (local.get $b) {get_k})"
        wide = [
            f"(local.get $k{n})"
            if typ == "i64"
            else f"(i64.extend_i32_u (local.get $k{n}))"
            for n, (typ, _, _) in enumerate(keys)
        ]
        at = f"(i32.sub {address('$b', '(local.get $s)')} (i32.const {key_size}))"

        def key_op(op: str, n: int, where: str, code: str = "") -> str:
            """Load or store scalar ``n`` of the key in a slot."""
            typ, width, _ = keys[n]
            part = "" if 8 * width == int(typ[1:]) else str(8 * width)
            part += "_u" if part and op == "load" else ""
            return f"({typ}.{op}{part} $mutable offset={key_offsets[n]} {where} {code})"

        slot_at = f"(i32.sub (local.get $a) (i32.const {key_size}))"
        if marked:
            is_free = "(i32.eqz (i32.load $mutable (local.get $at)))"
            is_found = "(i32.const 1)"
            for n, (typ, _, _) in enumerate(keys):
                same = f"({typ}.eq {key_op('load', n, '(local.get $at)')} (local.get $k{n}))"
                is_found = same if n == 0 else f"(i32.and {is_found} {same})"
            keep_key = "\n    ".join(
                [
                    f"(i32.store $mutable {slot_at} (i32.const 1))",
                    *(
                        key_op("store", n, slot_at, f"(local.get $k{n})")
                        for n in range(len(keys))
                    ),
                ]
            )
        else:
            # A free slot has key 0, so keys are stored with the top bit flipped. That
            # leaves one key that cannot be stored, 2**63.
            flipped = f"(i64.xor {wide[0]} (i64.const {hex(1 << 63)}))"
            is_free = "(i64.eqz (i64.load $mutable (local.get $at)))"
            is_found = f"(i64.eq (i64.load $mutable (local.get $at)) {flipped})"
            keep_key = (
                f"(if (i64.eqz {flipped}) (then unreachable))"
                f"\n    (i64.store $mutable {slot_at} {flipped})"
            )
        # Add the last scalar to a hash of the rest, and of the bits of it above the
        # index, so keys next to each other stay together.
        golden = "(i64.const 0x9E3779B97F4A7C15)"
        last = wide[-1] if wide else "(i64.const 0)"
        hashes = "(i64.const 0)"
        for scalar in wide[:-1]:
            hashes = f"(i64.mul (i64.xor {hashes} {scalar}) {golden})"
        hashes = f"(i64.mul (i64.xor {hashes} (i64.shr_u {last} (i64.const {bits}))) {golden})"
        code.append(
            f"""  (func {name}.slot (param $b i32) {k} (result i32) (local $s i32) (local $first i32) (local $at i32)
    (local.set $s (i32.and (i32.const {(1 << bits) - 1}) (i32.add (i32.wrap_i64 {last})
      (i32.wrap_i64 (i64.shr_u {hashes} (i64.const {64 - bits}))))))
    (local.set $first (local.get $s))
    (loop $next
      (local.set $at {at})
      (if (i32.or {is_free} {is_found}) (then (return (local.get $s))))
      (local.set $s (i32.and (i32.add (local.get $s) (i32.const 1)) (i32.const {(1 << bits) - 1})))
      (br_if $next (i32.ne (local.get $s) (local.get $first))))
    unreachable)"""
        )
    if marked:
        splits = "\n    ".join(code for _, _, code in keys)
        results = " ".join(typ for typ, _, _ in keys)
        code.append(
            f"""  (func {name}.split_key (param $k {key}) (result {results})
    {splits})"""
        )
    split_k = f"(call {name}.split_key (local.get $k))" if marked else "(local.get $k)"
    code.append(
        f"""  (func {apply} (param $h i64) (param $k {key}) (result {value})
    (call {name}.get (local.get $h) {split_k}))"""
    )
    if isinstance(sort.range(), smt.DatatypeSortRef):
        # Select loads the scalars and builds the element.
        got = " ".join(f"(local $w{n} {typ})" for n, typ in enumerate(types))
        sets = " ".join(f"(local.set $w{n})" for n in reversed(range(len(types))))
        built = _value(
            sort.range(), iter(f"(local.get $w{n})" for n in range(len(types)))
        )
        code.append(
            f"""  (func {name}.get (param $h i64) {k} (result {value}) {got}
    (call {name}.load (local.get $h) {get_k}) {sets}
    {built})"""
        )
        splits = "\n    ".join(code for _, _, code in scalars)
        code.append(
            f"""  (func {name}.split (param $x {value}) (result {" ".join(types)})
    {splits})"""
        )
        select, result = f"{name}.load", f"(result {' '.join(types)})"
    else:
        select, result = f"{name}.get", f"(result {value})"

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
        f"""  (func {select} (param $h i64) {k} {result} (local $b i32) (local $s i32) (local $a i32)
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
        f"""  (func {name}.Store (param $h i64) {k} {x} (result i64) (local $b i32) (local $s i32) (local $a i32) (local $e i32)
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
