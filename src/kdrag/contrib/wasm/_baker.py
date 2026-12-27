"""Function values that were stored to: a hash table shared by all versions.

What ``Store(f, k, v)`` builds is a ``$T.Map``. All the maps stored from one ``K`` or lambda
share one ``$T.table``, which has that function for the keys that are not in it. This is
Baker's trick. A map is either

- current: it has the table, or
- old: it is the same as another map, ``next``, except at one key. It has the value there,
  if any. Following ``next`` leads to the current map.

``Store`` writes to the table. The new map is current and the one stored to is old. Using
an old map makes it current first: ``$reroot`` applies the differences on the way, and
turns each around. So using the newest version is fast, and going back and forth between
versions costs their distance each time.

The table has open addressing with linear probing. A slot is EMPTY, PRESENT, or ABSENT: it
had a key that the current map does not. Differences name keys, not slots, so the table
can grow.

The hash only affects speed: ``_same`` compares the keys. If a key has a function in it,
comparing can trap, so for those sorts a map is only the difference from what it was stored
to, and ``Select`` walks the chain.
"""

from __future__ import annotations

import kdrag.smt as smt
from kdrag.contrib.wasm import _compile  # it imports this module: use only in functions

EMPTY, ABSENT, PRESENT = 0, 1, 2
SIZE = 8  # slots of a new table, a power of two

STATES_TYPE = "(type $states (array (mut i8)))"


def _hashable(sort: smt.ArraySortRef) -> bool:
    return not any(_has_function(d) for d in smt.domains(sort))


def _slot_type(sort: smt.SortRef) -> str:
    """The type of ``sort`` in a table, where references can be null."""
    return _compile.wasm_type(sort).replace("(ref ", "(ref null ", 1)


def _zero(sort: smt.SortRef) -> str:
    typ = _slot_type(sort)
    if _compile._is_heap(sort):
        return f"(ref.null {typ.removeprefix('(ref null ').removesuffix(')')})"
    return f"({typ}.const 0)"


def _load(sort: smt.SortRef, x: str) -> str:
    return f"(ref.as_non_null {x})" if _compile._is_heap(sort) else x


def types(sort: smt.ArraySortRef) -> list[str]:
    """The types of a map and of its table."""
    name, domains = _compile._type_name(sort), smt.domains(sort)
    if not _hashable(sort):
        fields = "".join(
            f" (field {_compile.wasm_type(s)})" for s in [*domains, sort.range()]
        )
        return [
            f"(type {name}.Map (sub final {name} (struct (field $next (ref {name})){fields})))"
        ]
    columns = [(f"$k{k}", d) for k, d in enumerate(domains)] + [("$v", sort.range())]
    fields = "".join(f" (field {c} (mut {_slot_type(s)}))" for c, s in columns)
    arrays = "".join(f" (field {c} (mut (ref {name}.{c[1:]})))" for c, _ in columns)
    return [
        f"(type {name}.Map (sub final {name} (struct (field $table (mut (ref null {name}.table)))"
        f" (field $next (mut (ref null {name}.Map))) (field $state (mut i32)){fields})))",
        f"(type {name}.table (struct (field $default (ref {name})) (field $used (mut i32))"
        f" (field $states (mut (ref $states))){arrays}))",
        *(f"(type {name}.{c[1:]} (array (mut {_slot_type(s)})))" for c, s in columns),
    ]


def functions(sort: smt.ArraySortRef) -> list[str]:
    """``Store``, and ``get`` for ``Select`` on a map."""
    name, value = _compile._type_name(sort), _compile.wasm_type(sort.range())
    domains, apply = smt.domains(sort), _compile._apply_name(sort)
    n = range(len(domains))
    params = "".join(
        f" (param $a{k} {_compile.wasm_type(d)})" for k, d in enumerate(domains)
    )
    args = [f"(local.get $a{k})" for k in n]
    indices = " ".join(args)
    f = "(local.get $f)"

    def same_key(keys: list[str]) -> str:
        """Compare left to right and stop at the first that differs: _same may be a
        call (datatypes, floats) or trap (functions)."""
        code = "(i32.const 1)"
        for k, domain in reversed(list(enumerate(domains))):
            same = _compile._same(domain, keys[k], args[k])
            code = f"(if (result i32) {same} (then {code}) (else (i32.const 0)))"
        return code

    if not _hashable(sort):
        field = f"(struct.get {name}.Map {{}} {f})"
        return [
            f"""  (func {name}.Store (param $f (ref {name})){params} (param $x {value}) (result (ref {name}))
    (struct.new {name}.Map {f} {indices} (local.get $x)))""",
            f"""  (func {name}.get (param $f (ref {name}.Map)){params} (result {value})
    (if {same_key([field.format(k + 1) for k in n])} (then (return {field.format(len(domains) + 1)})))
    (return_call {apply} {field.format("$next")} {indices}))""",
        ]

    table, box = f"{name}.table", f"{name}.Map"
    t, i = "(local.get $t)", "(local.get $i)"
    states = f"(struct.get {table} $states {t})"
    state = f"(array.get_u $states {states} {i})"
    size = f"(array.len {states})"

    def cell(column: str) -> str:
        return f"{name}.{column} (struct.get {table} ${column} {t}) {i}"

    h = ""
    for domain, arg in zip(domains, args):
        h = fold_hash(domain, arg, h)
    keys = [_load(d, f"(array.get {cell(f'k{k}')})") for k, d in enumerate(domains)]
    zeros = " ".join(_zero(s) for s in [*domains, sort.range()])
    columns = [*(f"k{k}" for k in n), "v"]
    new_arrays = " ".join(
        f"(array.new_default {name}.{c} (local.get $size))" for c in columns
    )
    old_arrays = "".join(f" (local $old_{c} (ref {name}.{c}))" for c in columns)
    save = "\n    ".join(
        f"(local.set $old_{c} (struct.get {table} ${c} {t}))" for c in columns
    )
    replace = "\n    ".join(
        f"(struct.set {table} ${c} {t} (array.new_default {name}.{c} (local.get $size)))"
        for c in columns
    )
    old_keys = " ".join(
        _load(d, f"(array.get {name}.k{k} (local.get $old_k{k}) (local.get $j))")
        for k, d in enumerate(domains)
    )
    move = "\n            ".join(
        f"(array.set {cell(c)} (array.get {name}.{c} (local.get $old_{c}) (local.get $j)))"
        for c in columns
    )
    set_keys = " ".join(f"(array.set {cell(f'k{k}')} {args[k]})" for k in n)
    note_keys = " ".join(
        f"(struct.set {box} $k{k} (local.get $old) {args[k]})" for k in n
    )
    b_keys = " ".join(
        _load(d, f"(struct.get {box} $k{k} (local.get $b))")
        for k, d in enumerate(domains)
    )
    clear = " ".join(
        f"(struct.set {box} ${c} (local.get $m) {_zero(s)})"
        for c, s in zip(columns, [*domains, sort.range()])
    )
    slot_value = _slot_type(sort.range())
    return [
        f"""  ;; The slot with the key, or the EMPTY one where it goes.
  (func {name}.find (param $t (ref {table})){params} (result i32) (local $i i32) (local $h i64) (local $mask i32)
    (local.set $mask (i32.sub {size} (i32.const 1)))
    (local.set $h {h})
    (local.set $i (i32.and (local.get $mask) (i32.wrap_i64 (i64.shr_u (i64.mul
      (i64.xor (local.get $h) (i64.shr_u (local.get $h) (i64.const 32))) (i64.const 0x9E3779B97F4A7C15)) (i64.const 32)))))
    (loop $next
      (if (i32.eqz {state}) (then (return {i})))
      (if {same_key(keys)} (then (return {i})))
      (local.set $i (i32.and (local.get $mask) (i32.add {i} (i32.const 1))))
      (br $next))
    unreachable)""",
        f"""  ;; Move the PRESENT keys to new arrays, twice as large if a quarter of the slots is PRESENT.
  (func {name}.grow (param $t (ref {table})) (local $old (ref $states)) (local $size i32) (local $i i32) (local $j i32) (local $n i32){old_arrays}
    (local.set $old {states})
    {save}
    (local.set $size (array.len (local.get $old)))
    (loop $next
      (local.set $n (i32.add (local.get $n) (i32.eq (array.get_u $states (local.get $old) (local.get $j)) (i32.const {PRESENT}))))
      (local.set $j (i32.add (local.get $j) (i32.const 1)))
      (br_if $next (i32.lt_u (local.get $j) (local.get $size))))
    (if (i32.ge_u (i32.mul (local.get $n) (i32.const 4)) (local.get $size))
      (then (local.set $size (i32.mul (local.get $size) (i32.const 2)))))
    (struct.set {table} $used {t} (local.get $n))
    (struct.set {table} $states {t} (array.new_default $states (local.get $size)))
    {replace}
    (local.set $j (i32.const 0))
    (loop $next
      (if (i32.eq (array.get_u $states (local.get $old) (local.get $j)) (i32.const {PRESENT}))
        (then
            (local.set $i (call {name}.find {t} {old_keys}))
            (array.set $states {states} {i} (i32.const {PRESENT}))
            {move}))
      (local.set $j (i32.add (local.get $j) (i32.const 1)))
      (br_if $next (i32.lt_u (local.get $j) (array.len (local.get $old))))))""",
        f"""  ;; Write to the table, and what was there to $old.
  (func {name}.put (param $t (ref {table})) (param $old (ref {box})){params} (param $x {slot_value}) (param $state i32) (local $i i32)
    (if (i32.ge_u (i32.mul (struct.get {table} $used {t}) (i32.const 2)) {size})
      (then (call {name}.grow {t})))
    (local.set $i (call {name}.find {t} {indices}))
    {note_keys}
    (struct.set {box} $v (local.get $old) (array.get {cell("v")}))
    ;; ABSENT, not EMPTY: undoing an insert must not cut the probes of other keys short.
    (struct.set {box} $state (local.get $old) (i32.add (i32.const {ABSENT}) (i32.eq {state} (i32.const {PRESENT}))))
    (if (i32.eqz {state})
      (then
        (struct.set {table} $used {t} (i32.add (struct.get {table} $used {t}) (i32.const 1)))
        {set_keys}))
    (array.set {cell("v")} (local.get $x))
    (array.set $states {states} {i} (local.get $state)))""",
        f"""  ;; Make the old map $f current.
  (func {name}.reroot (param $f (ref {box})) (result (ref {table})) (local $m (ref {box})) (local $b (ref {box})) (local $back (ref null {box})) (local $next (ref {box})) (local $t (ref {table}))
    ;; Turn the path to the current map around.
    (local.set $m {f})
    (loop $walk
      (if (ref.is_null (struct.get {box} $table (local.get $m)))
        (then
          (local.set $next (ref.as_non_null (struct.get {box} $next (local.get $m))))
          (struct.set {box} $next (local.get $m) (local.get $back))
          (local.set $back (local.get $m))
          (local.set $m (local.get $next))
          (br $walk))))
    (local.set $t (ref.as_non_null (struct.get {box} $table (local.get $m))))
    (struct.set {box} $table (local.get $m) (ref.null {table}))
    ;; Go back. $m is what the table has now, and $b differs from it at one key.
    (loop $walk
      (local.set $b (ref.as_non_null (local.get $back)))
      (local.set $back (struct.get {box} $next (local.get $b)))
      (call {name}.put {t} (local.get $m) {b_keys} (struct.get {box} $v (local.get $b)) (struct.get {box} $state (local.get $b)))
      (struct.set {box} $next (local.get $m) (local.get $b))
      (local.set $m (local.get $b))
      (br_if $walk (i32.eqz (ref.is_null (local.get $back)))))
    (struct.set {box} $table (local.get $m) {t})
    (struct.set {box} $next (local.get $m) (ref.null {box}))
    {clear}
    {t})""",
        f"""  (func {name}.current (param $f (ref {box})) (result (ref {table}))
    (block $old
      (return (br_on_null $old (struct.get {box} $table {f}))))
    (return_call {name}.reroot {f}))""",
        f"""  (func {name}.get (param $f (ref {box})){params} (result {value}) (local $t (ref {table})) (local $i i32)
    (local.set $t (call {name}.current {f}))
    (local.set $i (call {name}.find {t} {indices}))
    (if (i32.eq {state} (i32.const {PRESENT}))
      (then (return {_load(sort.range(), f"(array.get {cell('v')})")})))
    (return_call {apply} (struct.get {table} $default {t}) {indices}))""",
        f"""  (func {name}.Store (param $f (ref {name})){params} (param $x {value}) (result (ref {name})) (local $t (ref {table})) (local $old (ref {box})) (local $new (ref {box})) (local $size i32)
    (local.set $size (i32.const {SIZE}))
    (local.set $old (if (result (ref {box})) (ref.test (ref {box}) {f})
      (then (ref.cast (ref {box}) {f}))
      (else (struct.new {box}
        (struct.new {table} {f} (i32.const 0) (array.new_default $states (local.get $size)) {new_arrays})
        (ref.null {box}) (i32.const 0) {zeros}))))
    (local.set $t (call {name}.current (local.get $old)))
    (call {name}.put {t} (local.get $old) {indices} (local.get $x) (i32.const {PRESENT}))
    (local.set $new (struct.new {box} {t} (ref.null {box}) (i32.const 0) {zeros}))
    (struct.set {box} $table (local.get $old) (ref.null {table}))
    (struct.set {box} $next (local.get $old) (local.get $new))
    (local.get $new))""",
    ]


def _has_function(sort: smt.SortRef, seen: tuple[smt.SortRef, ...] = ()) -> bool:
    """Can a value of ``sort`` have a function in it?"""
    if isinstance(sort, smt.ArraySortRef):
        return True
    if not _compile._is_heap(sort) or sort in seen:
        return False
    return any(_has_function(part, (*seen, sort)) for part in _compile._parts(sort))


def fold_hash(sort: smt.SortRef, x: str, h: str, tail: bool = False) -> str:
    """Code to combine the hash ``h``, empty for none, with the value ``x``."""
    if _compile._is_heap(sort):
        call = "return_call" if tail else "call"
        name = f"$hash.{_compile._sort_key(sort)}"
        return f"({call} {name} {x} {h or '(i64.const 0)'})"
    typ = _compile.wasm_type(sort)
    if isinstance(sort, smt.FPSortRef):  # every NaN is the same key
        bits = _compile._bits_type(typ)
        x = f"(if (result {bits}) ({typ}.eq {x} {x}) (then ({bits}.reinterpret_{typ} {x})) (else ({bits}.const 1)))"
        typ = bits
    if typ == "i32":
        x = f"(i64.extend_i32_u {x})"
    return f"(i64.xor (i64.mul {h} (i64.const 0x9E3779B97F4A7C15)) {x})" if h else x


def hash_function(sort: smt.SortRef) -> str:
    """``$hash`` of a datatype or sequence: ``$h`` combined with everything in ``$x``.

    The last field is a tail call, as in equality, so long lists do not overflow.
    """
    name, typ = _compile._type_name(sort), _compile.wasm_type(sort)
    number = smt.IntSort(sort.ctx)
    if isinstance(sort, smt.SeqSortRef):
        item = fold_hash(
            sort.basis(),
            f"(array.get {name} (local.get $x) (local.get $i))",
            "(local.get $h)",
        )
        size = "(i64.extend_i32_u (array.len (local.get $x)))"
        code = f"""(local $i i32)
    (local.set $h {fold_hash(number, size, "(local.get $h)")})
    (block $done
      (loop $next
        (br_if $done (i32.ge_u (local.get $i) (array.len (local.get $x))))
        (local.set $h {item})
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $next)))
    (local.get $h)"""
    else:
        assert isinstance(sort, smt.DatatypeSortRef)
        code = "unreachable"
        for i in reversed(range(sort.num_constructors())):
            constructor = sort.constructor(i)
            struct, arity = _compile._struct(sort, constructor), constructor.arity()
            h = "(local.get $h)"
            if sort.num_constructors() > 1:
                h = fold_hash(number, f"(i64.const {i})", h)
            for j in range(arity):
                field = f"(struct.get {struct} {j} (ref.cast (ref {struct}) (local.get $x)))"
                h = fold_hash(constructor.domain(j), field, h, tail=j == arity - 1)
            is_i = (
                f"(ref.test (ref {struct}) (local.get $x))"
                if arity
                else f"(ref.eq (local.get $x) {_compile._constant(i)})"
            )
            code = f"(if (result i64) {is_i} (then {h}) (else {code}))"
    return f"  (func $hash.{_compile._sort_key(sort)} (param $x {typ}) (param $h i64) (result i64) {code})"


def hashed_sorts(sorts: list[smt.SortRef]) -> list[smt.SortRef]:
    """The heap sorts in the keys of the function sorts in ``sorts`` that have a table."""
    found: list[smt.SortRef] = []
    todo = [
        d
        for s in sorts
        if isinstance(s, smt.ArraySortRef) and _hashable(s)
        for d in smt.domains(s)
    ]
    while todo:
        sort = todo.pop()
        if _compile._is_heap(sort) and sort not in found:
            found.append(sort)
            todo += _compile._parts(sort)
    return found
