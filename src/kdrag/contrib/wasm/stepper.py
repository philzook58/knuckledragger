"""Run a transition system in wasm, writing its arrays in place: ``Stepper``."""

from functools import cache, partial
from graphlib import CycleError, TopologicalSorter
from itertools import zip_longest
from time import perf_counter

import wasmtime
import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import (
    WasmTrap,
    _call,
    _new_store,
    _of_wasm,
    _to_wasm,
    new_engine,
)
from kdrag.contrib.wasm._compile import _is_heap, _Module, bit_width, wasm_type

__all__ = ["Stepper"]

MAX_TABLE_BITS = 20  # the most cases a dispatch table spans
MAX_DIRECT_BITS = 40  # the most bytes, as bits, of an array held unpaged
MAX_FILL_BITS = 24  # the most index bits of an array whose init is not K(c)
PAGE_BITS = 12
SLICE_SECONDS = 0.01  # between looks at the clock in run
WORDS = CHAIN = True
PAGE_SLOTS = 1 << 24  # of a paged array's hash table, at most half used: 32 GiB


class Stepper:
    """A transition system run in wasm, writing its arrays in place.

    The state is some variables. ``init`` gives each a closed term. ``step``
    gives some of them their value after one step, a term in the old values of
    all of them, all at once as in TLA+ or Verilog's ``<=``; the rest keep
    theirs. ``halt``, a term in the variables, stops ``run``.

    A variable is a scalar (``Bool``, ``BitVec(w <= 64)``, ``Int``), an array
    from ``BitVec(w <= 64)`` to a scalar, or a record (a one-constructor
    datatype) of these, which stands for one variable per field. An array's
    next value must be writes to it: ``Store``, ``If`` and definitions built
    from them. Definitions taking a record or an array variable are unfolded.
    An array's ``init`` is stores into ``K(c)``, or any term if its index has
    at most 24 bits; ``load`` fills large parts quickly.

    An array lives in a linear memory, each entry stored xor its default, so
    the zero pages wasmtime maps lazily read as ``K(c)``: a 64-bit address
    space costs only the pages written. Arrays of up to 2^40 bytes are indexed
    directly, larger ones through a page table.

    With ``on``, a scalar variable, ``cases`` replaces ``step``: it maps values
    of ``on`` to the step taken there, as for the program counter of a machine,
    and ``run`` also stops where ``on`` has a value without a case.

    Writing in place is safe because only the stepper's wasm globals hold the
    arrays, and code reads them only as ``a[i]``: a read of a value being
    written, ``Store(a, j, v)[i]``, is first rewritten to ``If(i == j, v, a[i])``.
    Each case is one function, which first computes every write's guard, index and
    value and every scalar's next value from the old values, then writes. The
    branches of an ``If`` share write ports: the k-th write of each. It ends by
    calling the next case, if ``on`` is then a constant or an ``If`` of two.

    A definition that reads or writes 2, 4 or 8 consecutive bytes, little-endian, is
    one load or store: see ``_word``. Where such a word wraps around the end of an
    array held directly, with an index of at least 16 bits, the step traps, though
    the term has a value. After a trap the state may be part of a step: ``reset``.

    ``timeout`` raises ``WasmTrap``. Where every step ends by itself, ``run`` looks
    at the clock only between slices of steps, so the state is then a whole number
    of steps on, and ``run`` can go on from it. Otherwise, see ``_steps_end``, wasm
    checks for the timeout at each call, which can cost a third of the speed.

    >>> a, i = smt.Array("a", smt.BitVecSort(4), smt.IntSort()), smt.BitVec("i", 4)
    >>> m = Stepper({a: smt.K(smt.BitVecSort(4), smt.IntVal(0)), i: smt.BitVecVal(0, 4)},
    ...     {a: smt.Store(a, i, a[i - 1] + 1), i: i + 1}, halt=i == 15)
    >>> m.run(100)
    15
    >>> m.read(a, 14)
    15
    """

    def __init__(
        self,
        init: dict[smt.ExprRef, smt.ExprRef],
        step: dict[smt.ExprRef, smt.ExprRef] | None = None,
        halt: smt.BoolRef | None = None,
        *,
        on: smt.ExprRef | None = None,
        cases: dict[int, dict[smt.ExprRef, smt.ExprRef]] | None = None,
    ) -> None:
        if (step is None) == (on is None) or (on is None) != (cases is None):
            raise TypeError("give step, or on and cases")
        steps = [step] if step is not None else list(cases.values())  # type: ignore
        for v, term in list(init.items()) + [kv for st in steps for kv in st.items()]:
            if not any(v.eq(w) for w in init) or not term.sort().eq(v.sort()):
                raise TypeError(f"{v} := {term}: not a variable of the same sort")
        self.vars, init, steps, halt, self._fields = _split_records(init, steps, halt)
        for v in self.vars:
            sort = v.sort()
            ok = (
                isinstance(sort.domain(), smt.BitVecSortRef)
                and _is_scalar(sort.domain())
                and _is_scalar(sort.range())
                if isinstance(sort, smt.ArraySortRef)
                else _is_scalar(sort)
            )
            if not smt.is_const(v) or not ok:
                raise TypeError(
                    f"{v} is not a constant of a scalar, record or array sort"
                    " (arrays from BitVec(w <= 64) to scalars)"
                )
        arrays = [v for v in self.vars if isinstance(v.sort(), smt.ArraySortRef)]
        scalars = [v for v in self.vars if not isinstance(v.sort(), smt.ArraySortRef)]
        ids = {a.get_id() for a in arrays}
        if on is not None:
            on = self._resolve(on)
            if not isinstance(on.sort(), smt.BitVecSortRef) or not any(
                on.eq(v) for v in scalars
            ):
                raise TypeError(f"on={on}: not a BitVec variable")
        self.init, self.halt = init, halt

        # Each case's writes, and the scalars it changes: arrays only read
        actions: list[tuple[list[tuple[int, _Port]], list[smt.ExprRef]]] = []
        for st in steps:
            ports = [
                (a.get_id(), port)
                for a in arrays
                if a.get_id() in st
                for port in _writes(a, st[a.get_id()])
            ]
            changed = [v for v in scalars if not st.get(v.get_id(), v).eq(v)]
            terms = [t for _, port in ports for t in port]
            terms = _reads(terms + [st[v.get_id()] for v in changed], ids)
            # The safety argument: what is computed before writing is not a reference
            assert not any(_is_heap(t.sort()) for t in terms)
            n = 3 * len(ports)
            ports = [
                (a, (terms[3 * k], terms[3 * k + 1], terms[3 * k + 2]))
                for k, (a, _) in enumerate(ports)
            ]
            actions.append((ports, changed))
            st.update((v.get_id(), t) for v, t in zip(changed, terms[n:]))

        module = _Module()
        g = {v.get_id(): f"$var{k}" for k, v in enumerate(self.vars)}
        pos = {v.get_id(): k for k, v in enumerate(self.vars)}
        # each array's stores into its base, applied by init after the base
        stores: dict[int, list[tuple[smt.ExprRef, smt.ExprRef]]] = {}
        self._mems: dict[int, _Mem] = {}
        for k, v in enumerate(self.vars):
            if v.get_id() in ids:
                base, stores[k] = _stores(init[v.get_id()])
                default = _value(smt.Select(base, smt.FreshConst(v.sort().domain())))
                sort = v.sort()
                assert isinstance(sort, smt.ArraySortRef)
                if default is None and sort.domain().size() > MAX_FILL_BITS:
                    raise TypeError(
                        f"init {v} := {base}: not K(value) under stores, and the index"
                        f" has more than {MAX_FILL_BITS} bits"
                    )
                mem = _Mem(k, sort, default)
                self._mems[k] = mem
                module.functions.append(mem.decls())
                module.state_arrays[v.get_id()] = mem.read("(local.get $i)")
            else:
                typ = wasm_type(v.sort())
                module.functions.append(
                    f"  (global $var{k} (mut {typ}) ({typ}.const 0))"
                )
                module.state_scalars[v.get_id()] = f"(global.get $var{k})"
        # the steps still to take
        module.functions.append("  (global $fuel (mut i64) (i64.const 0))")

        def unpack(prefix: str, terms: list[smt.ExprRef]) -> tuple[list[str], str, str]:
            """Locals for the results of a call, their declarations, and the code
            popping the results into them (the last result is on top)."""
            locs = [f"${prefix}{k}" for k in range(len(terms))]
            decls = " ".join(
                f"(local {loc} {wasm_type(t.sort())})" for loc, t in zip(locs, terms)
            )
            return locs, decls, " ".join(f"(local.set {loc})" for loc in reversed(locs))

        # init: arrays not K(c) filled entry by entry, then the scalars and
        # the stores from one function
        reset = []
        for k, mem in self._mems.items():
            if mem.fill:
                v = self.vars[k]
                index = smt.Const("i", v.sort().domain())
                fill = module.fresh_name("stepper.fill")
                base, _ = _stores(init[v.get_id()])
                module.add_function(fill, [index], smt.Select(base, index))
                reset.append(
                    f"(local.set $i (i32.const 0)) (loop $fill{k}"
                    f" {mem.write('(local.get $i)', f'(call {fill} (local.get $i))')}"
                    f" (local.set $i (i32.add (local.get $i) (i32.const 1)))"
                    f" (br_if $fill{k} (i32.lt_u (local.get $i) (i32.const {1 << mem.index_bits}))))"
                )
        inits = [init[v.get_id()] for v in scalars]
        inits += [t for ws in stores.values() for w in ws for t in w]
        decls = ""
        if inits:
            init_fn = module.fresh_name("stepper.init")
            module.add_function(init_fn, [], inits)
            locs, decls, pop = unpack("x", inits)
            it = iter(locs)
            sets = [
                f"(global.set {g[v.get_id()]} (local.get {next(it)}))" for v in scalars
            ]
            for k, ws in stores.items():
                for _ in ws:
                    i, x = next(it), next(it)
                    sets.append(
                        self._mems[k].write(f"(local.get {i})", f"(local.get {x})")
                    )
            reset.append(f"(call {init_fn}) {pop} " + " ".join(sets))
        init_at = len(module.functions)

        if halt is not None:
            (halt,) = _reads([halt], ids)  # type: ignore
            self._use_loads(module, halt, pos)  # type: ignore
        fns = [module.fresh_name("stepper.case") for _ in steps]
        case_of: dict[int, str] = {}
        if on is not None:
            assert cases is not None
            keys = [int(k) % (1 << on.sort().size()) for k in cases]
            if len(set(keys)) != len(keys):
                raise ValueError("two cases for one value of on")
            case_of = dict(zip(keys, fns))
        for fn, st, (ports, changed) in zip(fns, steps, actions):
            terms = [t for _, port in ports for t in port]
            terms += [st[v.get_id()] for v in changed]
            for t in terms:
                self._use_loads(module, t, pos)
            on_next = None if on is None else st.get(on.get_id(), on)
            chain_if = None
            if CHAIN and halt is None and on_next is not None:
                chain_if = _targets(on_next, case_of)
            if chain_if is not None:
                terms.append(chain_if[0])

            def then(
                held: list[str], ports=ports, changed=changed, chain_if=chain_if
            ) -> str:
                it = iter(f"(local.get {x})" for x in held)
                code = []
                for a, port in ports:
                    cond, i, x = next(it), next(it), next(it)
                    write = self._mems[pos[a]].write(i, x, port[2].sort())
                    code.append(f"(if {cond} (then {write}))")
                code += [f"(global.set {g[v.get_id()]} {next(it)})" for v in changed]
                code.append(
                    "(global.set $fuel (i64.sub (global.get $fuel) (i64.const 1)))"
                )
                if chain_if is not None:
                    c, yes, no = chain_if
                    code.append(
                        "(if (i64.eqz (global.get $fuel)) (then (return)))"
                        f" (if {next(it)} (then {yes}) (else {no}))"
                    )
                return "\n    ".join(code)

            module.add_function(fn, [], terms, then=then)
        stop = ""
        run_locals = ""
        if on is None:
            next_call = f"(call {fns[0]})"
        else:
            typ = wasm_type(on.sort())
            keys = sorted(case_of)
            on_get = f"(global.get {g[on.get_id()]})"
            lo, span = keys[0], keys[-1] - keys[0] + 1
            if span <= 1 << MAX_TABLE_BITS:
                # a table of the cases, indexed by `on` - lo
                module.functions.append(
                    "  (type $case (func))\n"
                    f"  (table $cases {span} funcref)\n"
                    + "\n".join(
                        f"  (elem (table $cases) (i32.const {k - lo}) func {case_of[k]})"
                        for k in keys
                    )
                )
                at = (
                    "(local.get $at)"
                    if typ == "i32"
                    else "(i32.wrap_i64 (local.get $at))"
                )
                next_call = f"(call_indirect $cases (type $case) {at})"
                run_locals = f"(local $at {typ})"
                # wasmtime fills a fresh instance's table lazily, a slow path
                # on each entry's first use: take it in init, not in run
                reset.append(
                    "(local.set $i (i32.const 0)) (loop $table"
                    " (drop (table.get $cases (local.get $i)))"
                    " (local.set $i (i32.add (local.get $i) (i32.const 1)))"
                    f" (br_if $table (i32.lt_u (local.get $i) (i32.const {span}))))"
                )
                stop += (
                    f"\n      (local.set $at ({typ}.sub {on_get} ({typ}.const {lo})))"
                    f"\n      (br_if $done ({typ}.ge_u (local.get $at) ({typ}.const {span})))"
                    f"\n      (br_if $done (ref.is_null (table.get $cases {at})))"
                )
            else:

                def tree(ks: list[int], result: str, leaf) -> str:
                    """A balanced tree over the values of `on`."""
                    if len(ks) == 1:
                        return leaf(ks[0])
                    mid = len(ks) // 2
                    return (
                        f"(if{result} ({typ}.lt_u {on_get} ({typ}.const {ks[mid]}))"
                        f" (then {tree(ks[:mid], result, leaf)})"
                        f" (else {tree(ks[mid:], result, leaf)}))"
                    )

                next_call = tree(keys, "", lambda k: f"(call {case_of[k]})")
                known = tree(
                    keys,
                    " (result i32)",
                    lambda k: f"({typ}.eq {on_get} ({typ}.const {k}))",
                )
                stop += f"\n      (br_if $done (i32.eqz {known}))"
        module.functions.insert(
            init_at,
            f'  (func (export "init") (local $i i32) {decls}\n    '
            + "\n    ".join(reset)
            + ")",
        )
        if halt is not None:
            halt_fn = module.fresh_name("stepper.halt")
            module.add_function(halt_fn, [], halt)
            stop += f"\n      (br_if $done (call {halt_fn}))"
        module.functions.append(
            f'  (func (export "run") (param $n i64) (result i64) {run_locals}\n'
            f"    (global.set $fuel (local.get $n))\n"
            f"    (block $done (loop $step\n"
            f"      (br_if $done (i64.eqz (global.get $fuel))){stop}\n"
            f"      {next_call}\n"
            "      (br $step)))\n    (i64.sub (local.get $n) (global.get $fuel)))"
        )
        for k, v in enumerate(self.vars):
            sort = v.sort()
            if isinstance(sort, smt.ArraySortRef):
                mem = self._mems[k]
                read = mem.read("(local.get $i)")
                write = mem.write("(local.get $i)", "(local.get $x)")
                module.functions.append(
                    f'  (func (export "read{k}") (param $i {mem.itype}) (result {mem.vtype}) {read})\n'
                    f'  (func (export "write{k}") (param $i {mem.itype}) (param $x {mem.vtype}) {write})'
                )
            else:
                typ = wasm_type(sort)
                module.functions.append(
                    f'  (func (export "read{k}") (result {typ}) (global.get $var{k}))\n'
                    f'  (func (export "write{k}") (param $x {typ}) (global.set $var{k} (local.get $x)))'
                )
        self.wat = module.finish()
        self.definitions = module.definitions
        self._sliced = _steps_end(module)
        self._slice = 1024
        self._engine = new_engine(epochs=not self._sliced)
        self._module = wasmtime.Module(self._engine, self.wat)
        self.reset()

    def _use_loads(self, module: _Module, t: smt.ExprRef, pos: dict[int, int]) -> None:
        """Tell the compiler about the loads of words in ``t``."""
        for u in kd.utils.subterms(t):
            if not smt.is_app(u) or u.num_args() != 2 or u.arg(0).get_id() not in pos:
                continue
            word = _word(u.decl())
            if word is not None:
                a = u.arg(0).get_id()
                mem = self._mems[pos[a]]
                module.state_loads[a, u.decl()] = partial(mem.read_word, word[1])

    def _run_export(self, name: str, args: list[int], timeout: float):
        """Call an export. One that ends by itself is not timed."""
        limit = None if self._sliced else timeout
        return _call(self._engine, self._store, self._export(name), args, limit)

    def _export(self, name: str) -> wasmtime.Func:
        func = self._exports[name]
        assert isinstance(func, wasmtime.Func)
        return func

    def reset(self, timeout: float = 60.0) -> None:
        """Set every variable to its ``init`` value, in a fresh instance: its
        memories are again untouched pages."""
        self._store = _new_store(self._engine)
        # Initializing the globals already checks the epoch deadline
        self._store.set_epoch_deadline(1)
        instance = wasmtime.Instance(self._store, self._module, [])
        self._exports = instance.exports(self._store)
        self._run_export("init", [], timeout)

    def run(self, n: int, timeout: float = 60.0) -> int:
        """Take up to ``n`` steps, stopping where ``halt`` holds; the number taken."""
        if not self._sliced:
            return self._run_export("run", [n], timeout)
        start = now = perf_counter()
        done = 0
        while done < n:
            if now - start >= timeout:
                raise WasmTrap(f"timeout after {done} steps")
            size = min(n - done, self._slice)
            taken = self._run_export("run", [size], timeout)
            done += taken
            if taken < size:
                break
            before, now = now, perf_counter()
            if size == self._slice:
                growth = min(2, SLICE_SECONDS / max(now - before, 1e-9))
                self._slice = max(1, int(size * growth))
        return done

    def load(self, var: smt.ExprRef, start: int, values: bytes | list[int]) -> None:
        """Write ``values`` into array variable ``var`` from index ``start``, as
        ``write`` would one by one, but copying straight into its memory."""
        k, sorts = self._var(var)
        mem = self._mems.get(k)
        if mem is None:
            raise TypeError(f"{var} is not an array variable")
        if not 0 <= start <= start + len(values) <= 1 << mem.index_bits:
            raise IndexError(f"{var}: [{start}, {start + len(values)}) is out of range")
        mask = (1 << bit_width(sorts[1])) - 1
        default = mem.default & mask
        data = (
            bytes(values)
            if mem.size == 1 and default == 0
            else b"".join(
                ((int(x) & mask) ^ default).to_bytes(mem.size, "little") for x in values
            )
        )
        memory = self._exports[f"mem{k}"]
        assert isinstance(memory, wasmtime.Memory)
        if not mem.paged:
            memory.write(self._store, data, start << mem.shift)
            return
        # page by page, each to the frame the page table gives it
        per_page = 1 << (PAGE_BITS - mem.shift)
        i = start
        while i < start + len(values):
            n = min(per_page - i % per_page, start + len(values) - i)
            page = i // per_page
            frame = self._export(f"frame{k}")(self._store, page, 1)
            assert isinstance(frame, int)
            chunk = data[(i - start) << mem.shift : (i - start + n) << mem.shift]
            memory.write(self._store, chunk, frame + ((i % per_page) << mem.shift))
            i += n

    def _var(self, var: smt.ExprRef) -> tuple[int, list[smt.SortRef]]:
        """The index of ``var`` (a variable or a field of one), and the sorts
        of its index and value."""
        var = self._resolve(var)
        k = next((k for k, v in enumerate(self.vars) if v.eq(var)), None)
        if k is None:
            raise KeyError(f"{var} is not a variable of this stepper")
        sort = var.sort()
        if isinstance(sort, smt.ArraySortRef):
            return k, [sort.domain(), sort.range()]
        return k, [sort]

    def _resolve(self, term: smt.ExprRef) -> smt.ExprRef:
        """The variable standing for ``term``, a variable or a field of one."""
        if smt.is_app(term) and term.num_args() == 1:
            inner = self._resolve(term.arg(0))
            hit = self._fields.get((inner.get_id(), term.decl().name()))
            if hit is not None:
                return hit[1]
        return term

    def read(self, var: smt.ExprRef, *index: int, timeout: float = 60.0) -> int | bool:
        """The value of a scalar variable, or of an array variable at ``index``."""
        k, sorts = self._var(var)
        args = [_to_wasm(i, s) for i, s in zip(index, sorts)]
        result = self._run_export(f"read{k}", args, timeout)
        assert isinstance(result, int)
        return _of_wasm(result, sorts[-1])

    def write(self, var: smt.ExprRef, *args: int | bool, timeout: float = 60.0) -> None:
        """Set a scalar variable, or an array variable at an index: ``write(a, i, x)``."""
        k, sorts = self._var(var)
        if len(args) != len(sorts):
            raise TypeError(f"write({var}, ...) takes {len(sorts)} arguments")
        wasm_args = [_to_wasm(x, s) for x, s in zip(args, sorts)]
        self._run_export(f"write{k}", wasm_args, timeout)


def _steps_end(module: _Module) -> bool:
    """Whether no step can run forever: no definition it calls is recursive. Values on
    the heap count as if they were, since comparing them can take exponential time.
    Arrays do not, without lambdas: a step makes only the few stores in its terms."""
    heap = module.heap_sorts.values()
    if module.lambdas or not all(isinstance(s, smt.ArraySortRef) for s in heap):
        return False
    calls = {
        d.decl: [u.decl() for u in kd.utils.subterms(d.body) if smt.is_app(u)]
        for d in module.definitions
    }
    try:
        TopologicalSorter(calls).prepare()
    except CycleError:
        return False
    return True


def _is_scalar(sort: smt.SortRef) -> bool:
    return (
        sort == smt.BoolSort(sort.ctx)
        or sort == smt.IntSort(sort.ctx)
        or isinstance(sort, smt.BitVecSortRef)
        and sort.size() <= 64
    )


def _stores(
    t: smt.ExprRef,
) -> tuple[smt.ExprRef, list[tuple[smt.ExprRef, smt.ExprRef]]]:
    """``t`` as stores into a base array: the base, and the stores in order."""
    ws = []
    while smt.is_store(t):
        t, i, x = t.children()
        ws.append((i, x))
    return t, ws[::-1]


def _value(t: smt.ExprRef) -> int | None:
    """The wasm value of ``t`` if it simplifies to a value."""
    t = smt.simplify(t)
    if smt.is_true(t) or smt.is_false(t):
        return int(smt.is_true(t))
    if smt.is_bv_value(t) or smt.is_int_value(t):
        return _to_wasm(t.as_long(), t.sort())
    return None


class _Mem:
    """How the array variable ``$var{k}`` is held: in the linear memory
    ``$mem{k}``, each entry xor ``default``, so untouched (zero) memory reads
    as ``default``. Up to 2^40 bytes directly, beyond that through a page
    table: a hash table ``$pt{k}`` from page to frame of ``$mem{k}``, with a
    direct-mapped TLB ``$tlb{k}`` in front."""

    def __init__(self, k: int, sort: smt.ArraySortRef, default: int | None) -> None:
        key = sort.domain()
        assert isinstance(key, smt.BitVecSortRef)
        self.k, self.index_bits = k, key.size()
        self.itype, self.vtype = wasm_type(key), wasm_type(sort.range())
        self.fill, self.default = default is None, default or 0
        width = bit_width(sort.range())
        self.size = 1 if width <= 8 else 2 if width <= 16 else 4 if width <= 32 else 8
        self.shift = self.size.bit_length() - 1
        suffix = {1: "8", 2: "16"}.get(self.size, "")
        self.load_op = f"{self.vtype}.load{suffix}{'_u' if suffix else ''}"
        self.store_op = f"{self.vtype}.store{suffix}"
        bits = self.index_bits + self.shift
        self.paged = bits > MAX_DIRECT_BITS
        self.atype = "i64" if bits > 32 else "i32"
        self.pages = 1 << max(0, min(bits, MAX_DIRECT_BITS) - 16)
        self.words = sort.range() == smt.BitVecSort(8, sort.ctx)
        # The memory ends where the index does, so a word wrapping around traps
        self.inline = self.words and not self.paged and bits >= 16

    def xor(self, x: str) -> str:
        return (
            f"({self.vtype}.xor {x} ({self.vtype}.const {self.default}))"
            if self.default
            else x
        )

    def addr(self, i: str) -> str:
        """The address of entry ``i`` of a directly held array."""
        if self.itype != self.atype:
            i = f"(i64.extend_i32_u {i})"
        return (
            f"({self.atype}.shl {i} ({self.atype}.const {self.shift}))"
            if self.shift
            else i
        )

    def read(self, i: str) -> str:
        if self.paged:
            return f"(call $load{self.k} {i})"
        return self.xor(f"({self.load_op} $mem{self.k} {self.addr(i)})")

    def write(self, i: str, x: str, sort: smt.SortRef | None = None) -> str:
        """Set entry ``i``, or the bytes from ``i`` on if ``sort`` is a word's."""
        if isinstance(sort, smt.BitVecSortRef) and self.words and sort.size() > 8:
            return self.write_word(sort.size() // 8, i, x)
        if self.paged:
            return f"(call $store{self.k} {i} {x})"
        return f"({self.store_op} $mem{self.k} {self.addr(i)} {self.xor(x)})"

    def decls(self) -> str:
        k, typ = self.k, "i64 " if self.atype == "i64" else ""
        memory = f'  (memory $mem{k} (export "mem{k}") {typ}{self.pages})'
        words = (
            "".join(self.word(n) for n in (2, 4, 8))
            if self.words and not self.inline
            else ""
        )
        if not self.paged:
            return memory + words
        per_page = PAGE_BITS - self.shift
        offset = (
            f"(i64.shl (i64.and (local.get $i) (i64.const {(1 << per_page) - 1}))"
            f" (i64.const {self.shift}))"
        )
        page = f"(i64.shr_u (local.get $i) (i64.const {per_page}))"
        # a slot or TLB entry is (page + 1, frame), 0 when empty
        slot = "(i64.shl (local.get $slot) (i64.const 4))"
        remember = (
            f"(i64.store $tlb{k} (local.get $t) (local.get $key))"
            f" (i64.store $tlb{k} offset=8 (local.get $t) (local.get $f))"
        )
        return f"""{memory}
  (memory $pt{k} i64 {PAGE_SLOTS * 16 >> 16})
  (memory $tlb{k} 1)
  (global $frames{k} (mut i64) (i64.const 0))
  (func $frame{k} (export "frame{k}") (param $page i64) (param $alloc i32) (result i64)
    ;; the frame of $page, made if $alloc, else -1 if there is none
    (local $key i64) (local $slot i64) (local $t i32) (local $f i64)
    (local.set $key (i64.add (local.get $page) (i64.const 1)))
    (local.set $t (i32.shl (i32.and (i32.wrap_i64 (local.get $page)) (i32.const 255)) (i32.const 4)))
    (if (i64.eq (i64.load $tlb{k} (local.get $t)) (local.get $key))
      (then (return (i64.load $tlb{k} offset=8 (local.get $t)))))
    (local.set $slot (i64.and (i64.mul (local.get $page) (i64.const 0x9E3779B97F4A7C15)) (i64.const {PAGE_SLOTS - 1})))
    (loop $probe
      (if (i64.eq (i64.load $pt{k} {slot}) (local.get $key))
        (then
          (local.set $f (i64.load $pt{k} offset=8 {slot}))
          {remember}
          (return (local.get $f))))
      (if (i64.eqz (i64.load $pt{k} {slot}))
        (then
          (if (i32.eqz (local.get $alloc)) (then (return (i64.const -1))))
          (local.set $f (global.get $frames{k}))
          ;; the table at most half full, so probes stay short
          (if (i64.ge_u (local.get $f) (i64.const {PAGE_SLOTS // 2 << PAGE_BITS})) (then (unreachable)))
          (global.set $frames{k} (i64.add (local.get $f) (i64.const {1 << PAGE_BITS})))
          (i64.store $pt{k} {slot} (local.get $key))
          (i64.store $pt{k} offset=8 {slot} (local.get $f))
          {remember}
          (return (local.get $f))))
      (local.set $slot (i64.and (i64.add (local.get $slot) (i64.const 1)) (i64.const {PAGE_SLOTS - 1})))
      (br $probe))
    (unreachable))
  (func $load{k} (param $i i64) (result {self.vtype}) (local $f i64)
    (local.set $f (call $frame{k} {page} (i32.const 0)))
    (if (result {self.vtype}) (i64.lt_s (local.get $f) (i64.const 0))
      (then ({self.vtype}.const {self.default}))
      (else {self.xor(f"({self.load_op} $mem{k} (i64.or (local.get $f) {offset}))")})))
  (func $store{k} (param $i i64) (param $x {self.vtype})
    ({self.store_op} $mem{k} (i64.or (call $frame{k} {page} (i32.const 1)) {offset}) {self.xor("(local.get $x)")})){words}"""

    def word_ops(self, n: int) -> tuple[str, str, str, str]:
        """The wasm type, load, store and default of ``n`` bytes."""
        typ, suffix = ("i64", "") if n == 8 else ("i32", "16" if n == 2 else "")
        default = int.from_bytes(bytes([self.default]) * n, "little")
        code = f"({typ}.const {default})" if default else ""
        return typ, f"{typ}.load{suffix and '16_u'}", f"{typ}.store{suffix}", code

    def read_word(self, n: int, i: str) -> str:
        """The ``n`` bytes from ``i`` on."""
        if not self.inline:
            return f"(call $load{self.k}_{n} {i})"
        typ, load, _, default = self.word_ops(n)
        code = f"({load} $mem{self.k} {i})"
        return f"({typ}.xor {code} {default})" if default else code

    def write_word(self, n: int, i: str, x: str) -> str:
        """Set the ``n`` bytes from ``i`` on."""
        if not self.inline:
            return f"(call $store{self.k}_{n} {i} {x})"
        typ, _, store, default = self.word_ops(n)
        x = f"({typ}.xor {x} {default})" if default else x
        return f"({store} $mem{self.k} {i} {x})"

    def word(self, n: int) -> str:
        """Load and store ``n`` bytes, one by one where they are not adjacent: at the
        end of a page, or of the index range."""
        k, bits = self.k, self.index_bits
        typ, load, store, default = self.word_ops(n)

        def xor(x: str) -> str:
            return f"({typ}.xor {x} {default})" if default else x

        def at(j: int) -> str:
            i = f"({self.itype}.add (local.get $i) ({self.itype}.const {j}))"
            if bits == (64 if self.itype == "i64" else 32):
                return i
            return f"({self.itype}.and {i} ({self.itype}.const {(1 << bits) - 1}))"

        def byte(j: int) -> str:
            x = self.read(at(j))
            x = f"(i64.extend_i32_u {x})" if n == 8 else x
            return f"({typ}.shl {x} ({typ}.const {8 * j}))"

        apart = byte(0)
        for j in range(1, n):
            apart = f"({typ}.or {apart} {byte(j)})"
        stores = []
        for j in range(n):
            x = f"({typ}.shr_u (local.get $x) ({typ}.const {8 * j}))"
            x = f"(i32.wrap_i64 {x})" if n == 8 else x
            stores.append(self.write(at(j), f"(i32.and {x} (i32.const 255))"))
        i, it = "(local.get $i)", self.itype
        if self.paged:
            low = f"(i64.and {i} (i64.const {(1 << PAGE_BITS) - 1}))"
            split = f"(i64.gt_u {low} (i64.const {(1 << PAGE_BITS) - n}))"
            page = f"(i64.shr_u {i} (i64.const {PAGE_BITS}))"
            found = f"(local.set $f (call $frame{k} {page} (i32.const 0)))"
            missing = f"(if (i64.lt_s (local.get $f) (i64.const 0)) (then (return {default or f'({typ}.const 0)'})))"
            read = f"{found} {missing} {xor(f'({load} $mem{k} (i64.or (local.get $f) {low}))')}"
            addr = f"(i64.or (call $frame{k} {page} (i32.const 1)) {low})"
        else:
            split = f"({it}.gt_u {i} ({it}.const {(1 << bits) - n}))"
            addr = self.addr(i)
            read = xor(f"({load} $mem{k} {addr})")
        return f"""
  (func $load{k}_{n} (param $i {it}) (result {typ}) (local $f i64)
    (if {split} (then (return {apart})))
    {read})
  (func $store{k}_{n} (param $i {it}) (param $x {typ})
    (if {split} (then {" ".join(stores)} (return)))
    ({store} $mem{k} {addr} {xor("(local.get $x)")}))"""


@cache
def _word(decl: smt.FuncDeclRef) -> tuple[str, int] | None:
    """``("load", n)`` if ``decl(a, i)`` is defined as the ``n`` bytes of ``a`` from ``i``
    on as one number, little-endian, and ``("store", n)`` if ``decl(a, i, x)`` is ``a``
    with ``x`` there. Only if the definition is this term, not an equal one."""
    defn = kd.kernel.defns.get(decl)
    if defn is None or not WORDS or decl.arity() not in (2, 3):
        return None
    a, i, *rest = defn.args
    x = rest[0] if rest else defn.body
    sort = a.sort()
    if not (
        isinstance(sort, smt.ArraySortRef)
        and isinstance(sort.domain(), smt.BitVecSortRef)
        and sort.range() == smt.BitVecSort(8, sort.ctx)
        and i.sort() == sort.domain()
        and isinstance(x, smt.BitVecRef)
        and x.size() in (16, 32, 64)
    ):
        return None
    n = x.size() // 8
    at = [i + j if j else i for j in range(n)]
    if not rest:
        same = smt.Concat(*(smt.Select(a, j) for j in reversed(at))).eq(defn.body)
        return ("load", n) if same else None
    body = a
    for k, j in enumerate(at):
        body = smt.Store(body, j, smt.Extract(8 * k + 7, 8 * k, x))
    return ("store", n) if body.eq(defn.body) else None


def _targets(
    on: smt.ExprRef, case_of: dict[int, str]
) -> tuple[smt.BoolRef, str, str] | None:
    """How to call the next case from the next value of ``on``: a condition, and
    the code if it holds and if not. None if that is not known."""

    def call(t: smt.ExprRef) -> str | None:
        if not isinstance(t, smt.BitVecNumRef):
            return None
        fn = case_of.get(t.as_long())
        return f"(return_call {fn})" if fn else ""  # without a case, run stops

    if smt.is_if(on):
        c, x, y = on.children()
        yes, no = call(x), call(y)
    else:
        c, yes = smt.BoolVal(True, on.ctx), call(on)
        no = yes
    return None if yes is None or no is None else (c, yes, no)


@cache
def _is_record(sort: smt.SortRef) -> bool:
    return (
        isinstance(sort, smt.DatatypeSortRef)
        and sort.num_constructors() == 1
        and all(
            not sort.accessor(0, k).range().eq(sort)
            for k in range(sort.constructor(0).arity())
        )
    )


def _split_records(
    init: dict[smt.ExprRef, smt.ExprRef],
    steps: list[dict[smt.ExprRef, smt.ExprRef]],
    halt: smt.ExprRef | None,
):
    """Replace each record variable by a variable per field. The variables, their
    ``init`` and ``steps`` terms by id, ``halt``, and each field's variable by
    (record variable id, field name), next to the record variable."""
    vars_ = list(init)
    init_ = {v.get_id(): t for v, t in init.items()}
    steps_ = [{v.get_id(): t for v, t in step.items()} for step in steps]
    # holding the record variable, so its id is not reused
    fields: dict[tuple[int, str], tuple[smt.ExprRef, smt.ExprRef]] = {}
    todo = [v for v in vars_ if _is_record(v.sort())]
    while todo:
        v = todo.pop()
        sort = v.sort()
        assert isinstance(sort, smt.DatatypeSortRef)
        accessors = [sort.accessor(0, k) for k in range(sort.constructor(0).arity())]
        parts = [smt.Const(f"{v}.{acc.name()}", acc.range()) for acc in accessors]
        record = sort.constructor(0)(*parts)

        def split(t: smt.ExprRef) -> smt.ExprRef:
            return _reduce(smt.substitute(t, (v, record)))

        def split_fields(t: smt.ExprRef) -> list[smt.ExprRef]:
            """The fields of a record: of the reduced one, to reduce it only once."""
            t = split(t)
            if smt.is_app(t) and t.decl() == sort.constructor(0):
                return t.children()
            return [_reduce(acc(t)) for acc in accessors]

        t0 = init_.pop(v.get_id())
        t1s = [step_.pop(v.get_id(), None) for step_ in steps_]
        init_ = {k: split(t) for k, t in init_.items()}
        steps_ = [{k: split(t) for k, t in step_.items()} for step_ in steps_]
        halt = None if halt is None else split(halt)
        at = next(k for k, w in enumerate(vars_) if w.eq(v))
        vars_[at : at + 1] = parts
        for part, t in zip(parts, split_fields(t0)):
            init_[part.get_id()] = t
        for step_, t1 in zip(steps_, t1s):
            if t1 is not None:
                step_.update((p.get_id(), t) for p, t in zip(parts, split_fields(t1)))
        for acc, part in zip(accessors, parts):
            fields[(v.get_id(), acc.name())] = (v, part)
            if _is_record(part.sort()):
                todo.append(part)
    return vars_, init_, steps_, halt, fields


def _is_recursive(decl: smt.FuncDeclRef) -> bool:
    """Whether unfolding ``decl``, and what its body uses, gets back to ``decl``."""
    seen: set[smt.FuncDeclRef] = set()
    todo = [decl]
    while todo:
        defn = kd.kernel.defns.get(todo.pop())
        if defn is None:
            continue
        for t in kd.utils.subterms(defn.body, into_binder=True):
            if smt.is_app(t) and t.num_args() and t.decl() not in seen:
                if t.decl() == decl:
                    return True
                seen.add(t.decl())
                todo.append(t.decl())
    return False


def _unfold(t: smt.ExprRef) -> smt.ExprRef | None:
    """The body of the definition applied in ``t``, if it is one."""
    decl = t.decl() if smt.is_app(t) else None
    if decl is None or decl not in kd.kernel.defns:
        return None
    if _is_recursive(decl):
        raise ValueError(f"cannot unfold the recursive {decl} over the state")
    defn = kd.kernel.defns[decl]
    return smt.substitute(defn.body, *zip(defn.args, t.children()))


def _rebuild(t: smt.ExprRef, children: list[smt.ExprRef]) -> smt.ExprRef:
    """``t`` with new children, itself if they are the same."""
    if all(c.eq(d) for c, d in zip(children, t.children())):
        return t
    return t.decl()(*children)


def _reduce(t: smt.ExprRef) -> smt.ExprRef:
    """Take the fields of records built in ``t`` directly, unfolding definitions
    of records."""
    # keyed by id, holding the term: a collected term's id is reused
    memo: dict[int, tuple[smt.ExprRef, smt.ExprRef]] = {}

    def go(t: smt.ExprRef) -> smt.ExprRef:
        if t.get_id() not in memo:
            memo[t.get_id()] = (t, rewrite(t))
        return memo[t.get_id()][1]

    def rewrite(t: smt.ExprRef) -> smt.ExprRef:
        if not smt.is_app(t) or t.num_args() == 0:
            return t
        if any(_is_record(c.sort()) for c in t.children()) or _is_record(t.sort()):
            body = _unfold(t)
            if body is not None:
                return _reduce(body)
        t = _rebuild(t, [go(c) for c in t.children()])
        kind = t.decl().kind()
        if kind == z3.Z3_OP_DT_ACCESSOR:
            (r,) = t.children()
            sort = r.sort()
            assert isinstance(sort, smt.DatatypeSortRef)
            if smt.is_app(r) and r.decl() == sort.constructor(0):
                k = next(
                    k for k in range(r.num_args()) if sort.accessor(0, k) == t.decl()
                )
                return r.arg(k)
            if smt.is_if(r):
                c, x, y = r.children()
                return smt.If(c, go(t.decl()(x)), go(t.decl()(y)))
        if kind == z3.Z3_OP_DT_IS and _is_record(t.arg(0).sort()):
            return smt.BoolVal(True, t.ctx)
        return t

    return go(t)


def _reads(terms: list[smt.ExprRef], arrays: set[int]) -> list[smt.ExprRef]:
    """``terms`` with the arrays in ``arrays`` used only as ``a[i]``: reads of a
    store, ``Store(m, j, v)[i]``, become ``If(i == j, v, m[i])``, and definitions
    taking an array are unfolded."""
    # keyed by id, holding the term: a collected term's id is reused
    memo: dict[int, tuple[smt.ExprRef, smt.ExprRef]] = {}
    mentions: dict[int, tuple[smt.ExprRef, bool]] = {}

    def has(t: smt.ExprRef) -> bool:
        """Whether an array in ``arrays`` occurs in ``t``."""
        if t.get_id() not in mentions:
            below = [t.body()] if isinstance(t, smt.QuantifierRef) else t.children()
            mentions[t.get_id()] = (t, t.get_id() in arrays or any(map(has, below)))
        return mentions[t.get_id()][1]

    def go(t: smt.ExprRef) -> smt.ExprRef:
        if t.get_id() not in memo:
            memo[t.get_id()] = (t, rewrite(t))
        return memo[t.get_id()][1]

    def rewrite(t: smt.ExprRef) -> smt.ExprRef:
        if t.get_id() in arrays:
            raise ValueError(f"array {t} is used other than as {t}[i]")
        if not has(t):
            return t
        if isinstance(t, smt.QuantifierRef):
            raise ValueError(f"a state array occurs under a binder: {t}")
        if smt.is_select(t):
            a, i = t.children()
            return read(a, go(i))
        word = _word(t.decl())
        if word is not None and word[0] == "load":
            return read_word(t.arg(0), go(t.arg(1)), t.decl(), word[1])
        body = _unfold(t)
        if body is not None:
            return go(body)
        return _rebuild(t, [go(c) for c in t.children()])

    def read_word(
        a: smt.ExprRef, i: smt.ExprRef, load: smt.FuncDeclRef, n: int
    ) -> smt.ExprRef:
        """``load(a, i)``, of ``n`` bytes, by the lemmas of ``pcode2.memory``: a store
        there gives its value, and one of other bytes does not matter."""
        if a.get_id() in arrays or not has(a):
            return load(a, i)
        if smt.is_if(a):
            c, x, y = a.children()
            return smt.If(go(c), read_word(x, i, load, n), read_word(y, i, load, n))
        word = _word(a.decl()) if smt.is_app(a) else None
        if smt.is_store(a) or word is not None:
            m, j, v = a.children()
            j, k = go(j), 1 if word is None else word[1]
            after, before = smt.simplify(j - i), smt.simplify(i - j)
            if k == n and smt.is_bv_value(after) and after.as_long() == 0:
                return go(v)
            apart = smt.simplify(smt.And(smt.UGE(after, n), smt.UGE(before, k)))
            if smt.is_true(apart):
                return read_word(m, i, load, n)
            each = [read(a, i + q if q else i) for q in reversed(range(n))]
            if smt.is_false(apart):
                return smt.Concat(*each)
            return smt.If(apart, read_word(m, i, load, n), smt.Concat(*each))
        body = _unfold(a)
        if body is None:
            raise ValueError(f"cannot read a word of {a}")
        return read_word(body, i, load, n)

    def read(a: smt.ExprRef, i: smt.ExprRef) -> smt.ExprRef:
        if a.get_id() in arrays:
            return smt.Select(a, i)
        if smt.is_store(a):
            m, j, v = a.children()
            return smt.If(i == go(j), go(v), read(m, i))
        if smt.is_if(a):
            c, x, y = a.children()
            return smt.If(go(c), read(x, i), read(y, i))
        body = _unfold(a) if has(a) else None
        if body is not None:
            return read(body, i)
        return smt.Select(go(a), i)

    return [go(t) for t in terms]


_Port = tuple[smt.ExprRef, smt.ExprRef, smt.ExprRef]


def _writes(a: smt.ExprRef, t: smt.ExprRef) -> list[_Port]:
    """The next value ``t`` of array ``a`` as write ports ``(guard, index, value)``,
    in order. The value is an entry, or a word: see ``_word``. The branches of an
    ``If`` share ports: the k-th write of each."""
    if t.eq(a):
        return []
    word = _word(t.decl()) if smt.is_app(t) else None
    if smt.is_store(t) or word is not None:
        base, i, x = t.children()
        return _writes(a, base) + [(smt.BoolVal(True, t.ctx), i, x)]
    if smt.is_if(t):
        c, x, y = t.children()
        ports: list[_Port] = []
        for w, v in zip_longest(_writes(a, x), _writes(a, y)):
            if w is not None and v is not None and w[2].sort() == v[2].sort():
                ports.append(
                    (_if(c, w[0], v[0]), _if(c, w[1], v[1]), _if(c, w[2], v[2]))
                )
                continue
            if w is not None:
                ports.append((_and(c, w[0]), w[1], w[2]))
            if v is not None:
                ports.append((_and(smt.Not(c), v[0]), v[1], v[2]))
        return ports
    body = _unfold(t)
    if body is not None:
        return _writes(a, body)
    raise ValueError(f"the next value of {a} is not writes to {a}: {t}")


def _and(c: smt.BoolRef, guard: smt.ExprRef) -> smt.BoolRef:
    return c if smt.is_true(guard) else smt.And(c, guard)


def _if(c: smt.BoolRef, x: smt.ExprRef, y: smt.ExprRef) -> smt.ExprRef:
    """``If(c, x, y)``, without the ``If`` where it is not needed."""
    if x.eq(y):
        return x
    if smt.is_true(x) and smt.is_false(y):
        return c
    return smt.If(c, x, y)
