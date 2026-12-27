"""Function values that were stored to: a persistent hash map over a default.

``Store(f, k, v)`` is a ``$T.Map``: a function for the keys that are not in it, which is a
``K`` or a lambda, and a hash trie (Bagwell's HAMT, without the bitmaps). A node is

- null, if there are no keys;
- a ``$T.leaf``: a key, its value, and the next leaf whose key has the same hash;
- a ``$branch``: ``WIDTH`` nodes, indexed by the next ``BITS`` bits of the hash, low bits
  first. A key is as high up as it can be, so small maps are shallow.

Storing copies the path to the key and shares the rest, so older versions stay valid.

The hash only affects speed: ``$eq`` compares the keys. A single scalar is its own hash,
so it has no collisions and small numbers fill the trie evenly. A function in a key
hashes to 0. Then all keys with the same other parts are in one list, newest first.
"""

from __future__ import annotations

import kdrag.smt as smt
from kdrag.contrib.wasm import _compile  # it imports this module: use only in functions

BITS = 4
WIDTH = 1 << BITS

BRANCH_TYPE = "(type $branch (array (mut eqref)))"  # mutable only to fill a copy


def types(sort: smt.ArraySortRef) -> list[str]:
    """The types of a map and of its leaves."""
    name, value = _compile._type_name(sort), _compile.wasm_type(sort.range())
    keys = "".join(f" (field {_compile.wasm_type(d)})" for d in smt.domains(sort))
    return [
        f"(type {name}.Map (sub final {name} (struct (field (ref {name})) (field (ref eq)))))",
        f"(type {name}.leaf (struct{keys} (field {value}) (field (mut (ref null {name}.leaf)))))",
    ]


def functions(sort: smt.ArraySortRef) -> list[str]:
    """``Store``, and ``get`` for ``Select`` on a map."""
    name, value = _compile._type_name(sort), _compile.wasm_type(sort.range())
    domains = smt.domains(sort)
    params = "".join(
        f" (param $a{k} {_compile.wasm_type(d)})" for k, d in enumerate(domains)
    )
    indices = " ".join(f"(local.get $a{k})" for k in range(len(domains)))
    last = len(domains) + 1  # the field with the next leaf

    def key_hash(keys: list[str]) -> str:
        h = ""
        for domain, key in zip(domains, keys):
            h = fold_hash(domain, key, h)
        return h

    def same_key(leaf: str, keys: list[str]) -> str:
        """Compare left to right and stop at the first that differs: _same may be a
        call (datatypes, floats) or trap (functions)."""
        code = "(i32.const 1)"
        for k, domain in reversed(list(enumerate(domains))):
            field = f"(struct.get {name}.leaf {k} (local.get {leaf}))"
            same = _compile._same(domain, field, keys[k])
            code = f"(if (result i32) {same} (then {code}) (else (i32.const 0)))"
        return code

    new = [
        f"(struct.get {name}.leaf {k} (local.get $new))" for k in range(len(domains))
    ]
    old = [
        f"(struct.get {name}.leaf {k} (local.get $old))" for k in range(len(domains))
    ]
    old_next = f"(struct.get {name}.leaf {last} (local.get $old))"
    # Replace the old leaf if it has the same key. If that is not known without comparing
    # functions, which can trap, keep it: the newest is found first.
    rest = "(local.get $old)"
    if not any(_has_function(d) for d in domains):
        rest = f"(if (result (ref null {name}.leaf)) {same_key('$old', new)} (then {old_next}) (else (local.get $old)))"
    slot = f"(i32.and (i32.wrap_i64 (i64.shr_u (local.get {{h}}) (i64.extend_i32_u (local.get $shift)))) (i32.const {WIDTH - 1}))"
    copy = " ".join(
        f"(array.get $branch (local.get $branch) (i32.const {i}))" for i in range(WIDTH)
    )
    return [
        f"""  (func {name}.get (param $f (ref {name}.Map)){params} (result {value}) (local $h i64) (local $node eqref) (local $leaf (ref null {name}.leaf))
    (local.set $h {key_hash([f"(local.get $a{k})" for k in range(len(domains))])})
    (local.set $node (struct.get {name}.Map 1 (local.get $f)))
    (block $done
      (loop $next
        (if (ref.test (ref $branch) (local.get $node))
          (then
            (local.set $node (array.get $branch (ref.cast (ref $branch) (local.get $node)) (i32.and (i32.wrap_i64 (local.get $h)) (i32.const {WIDTH - 1}))))
            (local.set $h (i64.shr_u (local.get $h) (i64.const {BITS})))
            (br $next))))
      (local.set $leaf (ref.cast (ref null {name}.leaf) (local.get $node)))
      (loop $next
        (br_if $done (ref.is_null (local.get $leaf)))
        (if {same_key("$leaf", [f"(local.get $a{k})" for k in range(len(domains))])}
          (then (return (struct.get {name}.leaf {last - 1} (local.get $leaf)))))
        (local.set $leaf (struct.get {name}.leaf {last} (local.get $leaf)))
        (br $next)))
    (return_call {_compile._apply_name(sort)} (struct.get {name}.Map 0 (local.get $f)) {indices}))""",
        f"""  (func {name}.Store (param $f (ref {name})){params} (param $x {value}) (result (ref {name})) (local $new (ref {name}.leaf)) (local $map (ref {name}.Map))
    (local.set $new (struct.new {name}.leaf {indices} (local.get $x) (ref.null {name}.leaf)))
    (if (ref.test (ref {name}.Map) (local.get $f))
      (then
        (local.set $map (ref.cast (ref {name}.Map) (local.get $f)))
        (return (struct.new {name}.Map (struct.get {name}.Map 0 (local.get $map))
          (call {name}.insert (struct.get {name}.Map 1 (local.get $map)) (local.get $new) {key_hash(new)} (i32.const 0))))))
    (struct.new {name}.Map (local.get $f) (local.get $new)))""",
        f"""  ;; $node with the leaf $new, which has hash $h. The node is $shift bits deep.
  (func {name}.insert (param $node eqref) (param $new (ref {name}.leaf)) (param $h i64) (param $shift i32) (result (ref eq)) (local $old (ref {name}.leaf)) (local $old_h i64) (local $branch (ref $branch)) (local $slot i32)
    (if (ref.is_null (local.get $node)) (then (return (local.get $new))))
    (if (ref.test (ref {name}.leaf) (local.get $node))
      (then
        (local.set $old (ref.cast (ref {name}.leaf) (local.get $node)))
        (local.set $old_h {key_hash(old)})
        (if (i64.eq (local.get $old_h) (local.get $h))
          (then
            (struct.set {name}.leaf {last} (local.get $new) {rest})
            (return (local.get $new))))
        (local.set $branch (array.new_default $branch (i32.const {WIDTH})))
        (array.set $branch (local.get $branch) {slot.format(h="$old_h")} (local.get $old))
        (local.set $node (local.get $branch)))
      (else
        (local.set $branch (ref.cast (ref $branch) (local.get $node)))
        (local.set $node (array.new_fixed $branch {WIDTH} {copy}))))
    (local.set $branch (ref.cast (ref $branch) (local.get $node)))
    (local.set $slot {slot.format(h="$h")})
    (array.set $branch (local.get $branch) (local.get $slot)
      (call {name}.insert (array.get $branch (local.get $branch) (local.get $slot)) (local.get $new) (local.get $h) (i32.add (local.get $shift) (i32.const {BITS}))))
    (local.get $branch))""",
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
    if isinstance(sort, smt.ArraySortRef):
        return h or "(i64.const 0)"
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
    """The heap sorts, but functions, in the keys of the function sorts in ``sorts``."""
    found: list[smt.SortRef] = []
    todo = [d for s in sorts if isinstance(s, smt.ArraySortRef) for d in smt.domains(s)]
    while todo:
        sort = todo.pop()
        is_function = isinstance(sort, smt.ArraySortRef)
        if _compile._is_heap(sort) and not is_function and sort not in found:
            found.append(sort)
            todo += _compile._parts(sort)
    return found
