"""Python values as arguments and results of compiled functions.

A value crosses in the memory of the module, as i64 words in preorder. A scalar
is one word. A list or string is its length and then its elements. A datatype is
the number of its constructor and then its fields. With ``type Tm = Num | Add``,
``Add(Num(1), Num(2))`` is ``1 0 1 0 2``. A dict is the number of its entries and
then their keys and ``T | None`` values. The sort says how to read the words.

``codec`` makes the Python functions that write and read them, ``wat`` those in
Wasm. Both recurse, so Python's recursion limit bounds how deep a value can be.
"""

import dataclasses
import struct
from collections.abc import Callable
from typing import Any

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm._compile import (
    MAX_CHAR,
    _constant,
    _is_heap,
    _parts,
    _sort_key,
    _struct,
    _type_name,
    bit_width,
    wasm_type,
)


class WasmTrap(Exception):
    """Compiled code trapped: a case z3 leaves unspecified (``Int`` division by
    zero, extracting the bits of NaN), ``Int`` overflow, stack exhaustion,
    or timeout."""


Dump = Callable[[Any, list[int]], None]  # appends the words of a value
Load = Callable[[Callable[[], int]], Any]  # reads a value, given how to get a word
Codecs = dict[smt.SortRef, tuple[Dump, Load]]


def codec(sort: smt.SortRef, codecs: Codecs) -> tuple[Dump, Load]:
    """The functions that write and read values of ``sort``. They look at the sort
    only here, since asking z3 about it for each value would be slow."""
    if sort not in codecs:
        # A recursive sort meets itself before its functions are made
        codecs[sort] = lambda v, out: made[0](v, out), lambda word: made[1](word)
        made = _codec(sort, codecs)
        codecs[sort] = made
    return codecs[sort]


def _codec(sort: smt.SortRef, codecs: Codecs) -> tuple[Dump, Load]:
    if isinstance(sort, smt.SeqSortRef):
        return _sequence(sort, codecs)
    if isinstance(sort, smt.DatatypeSortRef):
        return _datatype(sort, codecs)
    if isinstance(sort, smt.ArraySortRef):
        return _dict(sort, codecs)
    encode, decode = _scalar(sort)
    return lambda v, out: out.append(encode(v)), lambda word: decode(word())


def _sequence(sort: smt.SeqSortRef, codecs: Codecs) -> tuple[Dump, Load]:
    typ, make = (str, "".join) if sort.is_string() else (list, list)
    dump_element, load_element = codec(sort.basis(), codecs)

    def dump(v: Any, out: list[int]) -> None:
        if not isinstance(v, typ):
            raise TypeError(f"{v!r} is not a {sort}")
        out.append(len(v))
        for x in v:
            dump_element(x, out)

    def load(word: Callable[[], int]) -> Any:
        return make([load_element(word) for _ in range(word())])

    return dump, load


def _datatype(sort: smt.DatatypeSortRef, codecs: Codecs) -> tuple[Dump, Load]:
    constructors = [sort.constructor(i) for i in range(sort.num_constructors())]
    fields = [
        [codec(mk.domain(j), codecs) for j in range(mk.arity())] for mk in constructors
    ]
    if smt._option(sort) is not None:
        ((dump_value, load_value),) = fields[1]

        def dump_option(v: Any, out: list[int]) -> None:
            out.append(int(v is not None))
            if v is not None:
                dump_value(v, out)

        return dump_option, lambda word: load_value(word) if word() else None

    is_tuple = sort == kd.Unit or kd.is_tuple_sort(sort)
    classes: list[Any] = [tuple]
    if not is_tuple:
        made_by = {mk: cls for cls, mk in smt._constructors.items()}
        if any(mk not in made_by for mk in constructors):
            raise NotImplementedError(
                f"{sort} values cannot cross the wasm boundary: {sort} is not made from a Python type"
            )
        classes = [made_by[mk] for mk in constructors]
    numbers = {cls: i for i, cls in enumerate(classes)}
    names = [
        [] if is_tuple else [field.name for field in dataclasses.fields(cls)]
        for cls in classes
    ]

    def dump(v: Any, out: list[int]) -> None:
        i = numbers.get(type(v))
        if i is None:
            raise TypeError(f"{v!r} is not a {sort}")
        out.append(i)
        parts = v if is_tuple else [getattr(v, name) for name in names[i]]
        if len(parts) != len(fields[i]):
            raise TypeError(f"{v!r} is not a {sort}")
        for (dump_field, _), x in zip(fields[i], parts):
            dump_field(x, out)

    def load(word: Callable[[], int]) -> Any:
        i = word()
        parts = [load_field(word) for _, load_field in fields[i]]
        return tuple(parts) if is_tuple else classes[i](*parts)

    return dump, load


def _is_key(sort: smt.SortRef, seen: tuple[smt.SortRef, ...] = ()) -> bool:
    """Whether a Python dict tells keys of ``sort`` apart as z3 does. It can't hold
    lists or functions, and ``0.0 == -0.0``."""
    if isinstance(sort, smt.DatatypeSortRef) and sort not in seen:
        return all(_is_key(part, (*seen, sort)) for part in _parts(sort))
    if isinstance(sort, smt.SeqSortRef):
        return sort.is_string()
    return not isinstance(sort, (smt.ArraySortRef, smt.FPSortRef))


def _dict(sort: smt.ArraySortRef, codecs: Codecs) -> tuple[Dump, Load]:
    """A dict is an array to options, made by ``Store`` over a constant ``None_``."""
    option = smt._option(sort.range())
    if option is None or len(smt.domains(sort)) != 1:
        raise NotImplementedError(
            f"{sort} values cannot cross the wasm boundary: they are functions"
        )
    if not _is_key(sort.domain()):
        raise NotImplementedError(
            f"{sort} values cannot cross the wasm boundary: {sort.domain()} cannot be the key of a dict"
        )
    dump_key, load_key = codec(sort.domain(), codecs)
    dump_value, load_value = codec(option.constructor(1).domain(0), codecs)
    codec(option, codecs)  # which Wasm reads and writes

    def dump(v: Any, out: list[int]) -> None:
        if type(v) is not dict:  # a defaultdict has values at all keys
            raise TypeError(f"{v!r} is not a dict, for {sort}")
        out.append(len(v))
        for k, x in v.items():
            dump_key(k, out)
            out.append(1)
            dump_value(x, out)

    def load(word: Callable[[], int]) -> Any:
        n = word()
        if n < 0:
            raise NotImplementedError(
                f"this {sort} cannot cross the wasm boundary: it is made with a lambda, so its keys are not known"
            )
        # The last `Store` comes first. A `Store` of `None_` deletes
        entries = [
            (load_key(word), [load_value(word)] if word() else []) for _ in range(n)
        ]
        d: dict[Any, Any] = {}
        for k, value in reversed(entries):
            if value:
                d[k] = value[0]
            else:
                d.pop(k, None)
        return d

    return dump, load


def _scalar(sort: smt.SortRef) -> tuple[Callable[[Any], int], Callable[[int], Any]]:
    """The functions from a scalar to its word and back."""
    if isinstance(sort, smt.FPSortRef):
        return _float(sort)
    if isinstance(sort, smt.CharSortRef):

        def encode_char(v: Any) -> int:
            if not isinstance(v, str) or len(v) != 1:
                raise TypeError(f"{v!r} is not a {sort}")
            if ord(v) > MAX_CHAR:
                raise ValueError(f"{v!r} is above z3's largest Char, {MAX_CHAR:#x}")
            return ord(v)

        return encode_char, chr
    if sort == smt.BoolSort(sort.ctx):

        def encode_bool(v: Any) -> int:
            if not isinstance(v, bool):
                raise TypeError(f"{v!r} is not a {sort}")
            return int(v)

        return encode_bool, bool
    top = 1 << (bit_width(sort) - 1)
    is_int = sort == smt.IntSort(sort.ctx)

    def encode(v: Any) -> int:
        if not isinstance(v, int):
            raise TypeError(f"{sort} requires an int, got {type(v).__name__}")
        if not -top <= v < top:
            if is_int:
                raise WasmTrap(f"{v} does not fit in i64")
            raise OverflowError(f"{v} does not fit in {sort}, from {-top} to {top - 1}")
        # A narrow bitvector is kept in the low bits, with zeros above
        return v if top == 1 << 63 else v % (2 * top)

    return encode, lambda w: (w + top) % (2 * top) - top


def _float(sort: smt.FPSortRef) -> tuple[Callable[[Any], int], Callable[[int], Any]]:
    """Both formats cross as the bits of an f64."""
    single = wasm_type(sort) == "f32"
    name = "Float32" if single else "Float64"

    def encode(v: Any) -> int:
        if not isinstance(v, (int, float)):
            raise TypeError(f"{v!r} is not a {name}")
        try:
            x = float(v)
            exact = v != v or x == v
            if single and exact and x == x:
                exact = struct.unpack("f", struct.pack("f", x))[0] == x
        except OverflowError:
            exact = False
        if not exact:
            raise ValueError(f"{v} is not a {name}")
        return struct.unpack("q", struct.pack("d", x))[0]

    return encode, lambda w: struct.unpack("d", struct.pack("q", w))[0]


def wat(codecs: Codecs, params: list[smt.SortRef], result: smt.SortRef) -> str:
    """An export ``call``, which reads the arguments from the start of memory, runs
    ``$entry_main``, writes the result over them, and returns where it ends."""
    arguments = " ".join(map(_get, params))
    functions = "".join(_functions(sort) for sort in codecs if _is_heap(sort))
    return f"""
  (memory (export "memory") 1)
  (global $io.next (mut i32) (i32.const 0))
  (func $io.get (result i64)
    (global.set $io.next (i32.add (global.get $io.next) (i32.const 8)))
    (i64.load (i32.sub (global.get $io.next) (i32.const 8))))
  (func $io.put (param $w i64)
    (if (i32.eq (global.get $io.next) (i32.shl (memory.size) (i32.const 16)))
      (then (if (i32.eq (memory.grow (memory.size)) (i32.const -1)) (then (unreachable)))))
    (i64.store (global.get $io.next) (local.get $w))
    (global.set $io.next (i32.add (global.get $io.next) (i32.const 8)))){functions}
  (func (export "call") (result i32) (local $r {wasm_type(result)})
    (global.set $io.next (i32.const 0))
    (local.set $r (call $entry_main {arguments}))
    (global.set $io.next (i32.const 0))
    {_put(result, "(local.get $r)")}
    (global.get $io.next))
"""


def _get(sort: smt.SortRef) -> str:
    """Code that reads a value of ``sort``."""
    if _is_heap(sort):
        return f"(call $get.{_sort_key(sort)})"
    return {
        "i32": "(i32.wrap_i64 (call $io.get))",
        "i64": "(call $io.get)",
        "f32": "(f32.demote_f64 (f64.reinterpret_i64 (call $io.get)))",
        "f64": "(f64.reinterpret_i64 (call $io.get))",
    }[wasm_type(sort)]


def _put(sort: smt.SortRef, code: str, tail: bool = False) -> str:
    """Code that writes a value of ``sort``."""
    if _is_heap(sort):
        return f"({'return_call' if tail else 'call'} $put.{_sort_key(sort)} {code})"
    word = {
        "i32": f"(i64.extend_i32_u {code})",
        "i64": code,
        "f32": f"(i64.reinterpret_f64 (f64.promote_f32 {code}))",
        "f64": f"(i64.reinterpret_f64 {code})",
    }[wasm_type(sort)]
    return f"(call $io.put {word})"


def _functions(sort: smt.SortRef) -> str:
    """The functions that read and write a datatype, sequence or dict."""
    key, name, typ = _sort_key(sort), _type_name(sort), wasm_type(sort)
    if isinstance(sort, smt.SeqSortRef):
        element = _get(sort.basis())
        put = _put(sort.basis(), f"(array.get {name} (local.get $s) (local.get $i))")
        # array.new needs an initial element: the first one
        return f"""
  (func $get.{key} (result {typ}) (local $n i32) (local $i i32) (local $r {typ})
    (if (i32.eqz (local.tee $n (i32.wrap_i64 (call $io.get))))
      (then (return (array.new_fixed {name} 0))))
    (local.set $r (array.new {name} {element} (local.get $n)))
    (loop $next
      (if (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (local.get $n)) (then
        (array.set {name} (local.get $r) (local.get $i) {element})
        (br $next))))
    (local.get $r))
  (func $put.{key} (param $s {typ}) (local $i i32)
    (call $io.put (i64.extend_i32_u (array.len (local.get $s))))
    (loop $next
      (if (i32.lt_u (local.get $i) (array.len (local.get $s))) (then
        {put}
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $next)))))"""
    if isinstance(sort, smt.ArraySortRef):
        const, store = f"{name}.K", f"{name}.Store"
        none = _constant(0)
        old, k, v = (
            f"(struct.get {store} {i} (ref.cast (ref {store}) (local.get $d)))"
            for i in range(3)
        )
        return f"""
  (func $get.{key} (result {typ}) (local $n i32) (local $d {typ})
    (local.set $n (i32.wrap_i64 (call $io.get)))
    (local.set $d (struct.new {const} {none}))
    (loop $next
      (if (local.get $n) (then
        (local.set $d (struct.new {store} (local.get $d) {_get(sort.domain())} {_get(sort.range())}))
        (local.set $n (i32.sub (local.get $n) (i32.const 1)))
        (br $next))))
    (local.get $d))
  (func $put.{key} (param $top {typ}) (local $n i64) (local $d {typ})
    (local.set $d (local.get $top))
    (loop $next
      (if (ref.test (ref {store}) (local.get $d)) (then
        (local.set $n (i64.add (local.get $n) (i64.const 1)))
        (local.set $d {old})
        (br $next))))
    (if (ref.test (ref {const}) (local.get $d))
      (then (if (ref.eq (struct.get {const} 0 (ref.cast (ref {const}) (local.get $d))) {none})
        (then
          (call $io.put (local.get $n))
          (local.set $d (local.get $top))
          (loop $next
            (if (ref.test (ref {store}) (local.get $d)) (then
              {_put(sort.domain(), k)}
              {_put(sort.range(), v)}
              (local.set $d {old})
              (br $next))))
          (return)))))
    (call $io.put (i64.const -1)))"""
    assert isinstance(sort, smt.DatatypeSortRef)
    gets = puts = "(unreachable)"
    for i in range(sort.num_constructors()):
        mk = sort.constructor(i)
        struct_, sorts = _struct(sort, mk), [mk.domain(j) for j in range(mk.arity())]
        if sorts:
            make = f"(struct.new {struct_} {' '.join(map(_get, sorts))})"
            test = f"(ref.test (ref {struct_}) (local.get $v))"
        else:
            make = _constant(i)
            test = f"(ref.eq (local.get $v) {make})"
        fields = " ".join(
            _put(
                s,
                f"(struct.get {struct_} {j} (ref.cast (ref {struct_}) (local.get $v)))",
                tail=j == len(sorts) - 1,
            )
            for j, s in enumerate(sorts)
        )
        gets = f"""(if (result {typ}) (i32.eq (local.get $i) (i32.const {i})) (then {make})
    (else {gets}))"""
        puts = f"""(if {test} (then (call $io.put (i64.const {i})) {fields})
    (else {puts}))"""
    return f"""
  (func $get.{key} (result {typ}) (local $i i32)
    (local.set $i (i32.wrap_i64 (call $io.get)))
    {gets})
  (func $put.{key} (param $v {typ})
    {puts})"""
