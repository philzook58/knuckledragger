"""Run a transition system in wasm, writing its arrays in place: ``Stepper``."""

import wasmtime
import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import _call, _new_store, _of_wasm, _to_wasm, new_engine
from kdrag.contrib.wasm._compile import _is_heap, _Module, bit_width, wasm_type

__all__ = ["Stepper"]

MAX_TABLE_BITS = 20  # the most cases a dispatch table spans
MAX_DIRECT_BITS = 40  # the most bytes, as bits, of an array held unpaged
MAX_FILL_BITS = 24  # the most index bits of an array whose init is not K(c)
PAGE_BITS = 12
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
    Each step calls one pure function computing every write's guard, index and
    value and every scalar's next value from the old values, then writes. The
    branches of an ``If`` share write ports: the k-th write of each.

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

        # The results of each case's $next: per write port its guard, index and
        # value, then each scalar's next value
        ports = [
            {a.get_id(): _writes(a, st[a.get_id()]) for a in arrays if a.get_id() in st}
            for st in steps
        ]
        width = {
            a.get_id(): max(len(p.get(a.get_id(), [])) for p in ports) for a in arrays
        }
        stepped = [v for v in scalars if any(v.get_id() in st for st in steps)]
        results = []
        for st, p in zip(steps, ports):
            rs: list[smt.ExprRef] = []
            for a in arrays:
                unused = _unused(a)
                ws = p.get(a.get_id(), [])
                for guard, i, x in ws + [unused] * (width[a.get_id()] - len(ws)):
                    rs += [guard, i, x]
            rs += [st.get(v.get_id(), v) for v in stepped]
            rs = _reads(rs, ids)
            # The safety argument: $next cannot return a reference
            assert not any(_is_heap(r.sort()) for r in rs)
            results.append(rs)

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
        state = " ".join(f"(global.get {g[v.get_id()]})" for v in scalars)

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

        fns = []
        for rs in results:
            fns.append(module.fresh_name("stepper.case"))
            module.add_function(fns[-1], scalars, rs)
        stop = ""
        next_call = None
        run_locals = ""
        if on is None:
            next_fn = fns[0]
        else:
            # $next: a balanced tree over the cases' values of `on`, to the case
            typ = wasm_type(on.sort())
            keys = [int(k) % (1 << on.sort().size()) for k in cases]  # type: ignore
            if len(set(keys)) != len(keys):
                raise ValueError("two cases for one value of on")
            fn = dict(zip(keys, fns))
            keys.sort()
            q = {v.get_id(): f"$q{k}" for k, v in enumerate(scalars)}
            params = " ".join(
                f"(param {q[v.get_id()]} {wasm_type(v.sort())})" for v in scalars
            )
            args = " ".join(f"(local.get {q[v.get_id()]})" for v in scalars)

            def tree(ks: list[int], x: str, leaf) -> str:
                if len(ks) == 1:
                    return leaf(ks[0])
                mid = len(ks) // 2
                return (
                    f"(if{leaf(None)} ({typ}.lt_u {x} ({typ}.const {ks[mid]}))"
                    f" (then {tree(ks[:mid], x, leaf)}) (else {tree(ks[mid:], x, leaf)}))"
                )

            types = " ".join(wasm_type(r.sort()) for r in results[0])
            on_get = f"(global.get {g[on.get_id()]})"
            lo, span = keys[0], keys[-1] - keys[0] + 1
            if span <= 1 << MAX_TABLE_BITS:
                # a table of the cases, indexed by `on` - lo
                module.functions.append(
                    f"  (type $case (func {params} (result {types})))\n"
                    f"  (table $cases {span} funcref)\n"
                    + "\n".join(
                        f"  (elem (table $cases) (i32.const {k - lo}) func {fn[k]})"
                        for k in keys
                    )
                )
                at = (
                    "(local.get $at)"
                    if typ == "i32"
                    else "(i32.wrap_i64 (local.get $at))"
                )
                next_call = f"(call_indirect $cases (type $case) {state} {at})"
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
                next_fn = module.fresh_name("stepper.next")
                dispatch = tree(
                    keys,
                    f"(local.get {q[on.get_id()]})",
                    lambda k: "" if k is None else f"(return_call {fn[k]} {args})",
                )
                module.functions.append(
                    f"  (func {next_fn} {params} (result {types})\n    {dispatch}\n    (unreachable))"
                )
                known = tree(
                    keys,
                    on_get,
                    lambda k: " (result i32)"
                    if k is None
                    else f"({typ}.eq {on_get} ({typ}.const {k}))",
                )
                stop += f"\n      (br_if $done (i32.eqz {known}))"
        module.functions.insert(
            init_at,
            f'  (func (export "init") (local $i i32) {decls}\n    '
            + "\n    ".join(reset)
            + ")",
        )
        locs, decls, pop = unpack("r", results[0])
        it = iter(locs)
        body = []
        for a in arrays:
            mem = self._mems[pos[a.get_id()]]
            for _ in range(width[a.get_id()]):
                cond, i, x = next(it), next(it), next(it)
                write = mem.write(f"(local.get {i})", f"(local.get {x})")
                body.append(f"(if (local.get {cond}) (then {write}))")
        body += [
            f"(global.set {g[v.get_id()]} (local.get {next(it)}))" for v in stepped
        ]
        if halt is not None:
            halt_fn = module.fresh_name("stepper.halt")
            module.add_function(halt_fn, scalars, _reads([halt], ids)[0])
            stop += f"\n      (br_if $done (call {halt_fn} {state}))"
        # All of $next's reads happen before any write
        module.functions.append(
            f'  (func (export "run") (param $n i64) (result i64) (local $k i64) {run_locals} {decls}\n'
            f"    (block $done (loop $step\n"
            f"      (br_if $done (i64.ge_u (local.get $k) (local.get $n))){stop}\n"
            f"      {next_call or f'(call {next_fn} {state})'} {pop}"
            + "".join("\n      " + b for b in body)
            + "\n      (local.set $k (i64.add (local.get $k) (i64.const 1)))\n"
            "      (br $step)))\n    (local.get $k))"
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
        self._engine = new_engine()
        self._module = wasmtime.Module(self._engine, self.wat)
        self.reset()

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
        _call(self._engine, self._store, self._export("init"), [], timeout)

    def run(self, n: int, timeout: float = 60.0) -> int:
        """Take up to ``n`` steps, stopping where ``halt`` holds; the number taken."""
        result = _call(self._engine, self._store, self._export("run"), [n], timeout)
        assert isinstance(result, int)
        return result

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
        result = _call(
            self._engine, self._store, self._export(f"read{k}"), args, timeout
        )
        assert isinstance(result, int)
        value = _of_wasm(result, sorts[-1])
        assert isinstance(value, int)
        return value

    def write(self, var: smt.ExprRef, *args: int | bool, timeout: float = 60.0) -> None:
        """Set a scalar variable, or an array variable at an index: ``write(a, i, x)``."""
        k, sorts = self._var(var)
        if len(args) != len(sorts):
            raise TypeError(f"write({var}, ...) takes {len(sorts)} arguments")
        wasm_args = [_to_wasm(x, s) for x, s in zip(args, sorts)]
        _call(self._engine, self._store, self._export(f"write{k}"), wasm_args, timeout)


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
        value = _to_wasm(t.as_long(), t.sort())
        assert isinstance(value, int)
        return value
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

    def write(self, i: str, x: str) -> str:
        if self.paged:
            return f"(call $store{self.k} {i} {x})"
        return f"({self.store_op} $mem{self.k} {self.addr(i)} {self.xor(x)})"

    def decls(self) -> str:
        k, typ = self.k, "i64 " if self.atype == "i64" else ""
        memory = f'  (memory $mem{k} (export "mem{k}") {typ}{self.pages})'
        if not self.paged:
            return memory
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
    ({self.store_op} $mem{k} (i64.or (call $frame{k} {page} (i32.const 1)) {offset}) {self.xor("(local.get $x)")}))"""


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

        t0 = init_.pop(v.get_id())
        t1s = [step_.pop(v.get_id(), None) for step_ in steps_]
        init_ = {k: split(t) for k, t in init_.items()}
        steps_ = [{k: split(t) for k, t in step_.items()} for step_ in steps_]
        halt = None if halt is None else split(halt)
        at = next(k for k, w in enumerate(vars_) if w.eq(v))
        vars_[at : at + 1] = parts
        for acc, part in zip(accessors, parts):
            init_[part.get_id()] = _reduce(acc(t0))
            for step_, t1 in zip(steps_, t1s):
                if t1 is not None:
                    step_[part.get_id()] = _reduce(acc(split(t1)))
            fields[(v.get_id(), acc.name())] = (v, part)
            if _is_record(part.sort()):
                todo.append(part)
    return vars_, init_, steps_, halt, fields


def _unfold(t: smt.ExprRef, unfolding: tuple) -> smt.ExprRef | None:
    """The body of the definition applied in ``t``, if it is one not being unfolded."""
    decl = t.decl() if smt.is_app(t) else None
    if decl is None or decl not in kd.kernel.defns:
        return None
    if decl in unfolding:
        raise ValueError(f"cannot unfold the recursive {decl} over the state")
    defn = kd.kernel.defns[decl]
    return smt.substitute(defn.body, *zip(defn.args, t.children()))


def _rebuild(t: smt.ExprRef, children: list[smt.ExprRef]) -> smt.ExprRef:
    """``t`` with new children, itself if they are the same."""
    if all(c.eq(d) for c, d in zip(children, t.children())):
        return t
    return t.decl()(*children)


def _reduce(t: smt.ExprRef, unfolding: tuple = ()) -> smt.ExprRef:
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
            body = _unfold(t, unfolding)
            if body is not None:
                return _reduce(body, unfolding + (t.decl(),))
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

    def go(t: smt.ExprRef, unfolding: tuple = ()) -> smt.ExprRef:
        if t.get_id() not in memo:
            memo[t.get_id()] = (t, rewrite(t, unfolding))
        return memo[t.get_id()][1]

    def rewrite(t: smt.ExprRef, unfolding: tuple) -> smt.ExprRef:
        if t.get_id() in arrays:
            raise ValueError(f"array {t} is used other than as {t}[i]")
        if not has(t):
            return t
        if isinstance(t, smt.QuantifierRef):
            raise ValueError(f"a state array occurs under a binder: {t}")
        if smt.is_select(t):
            a, i = t.children()
            return read(a, go(i, unfolding), unfolding)
        body = _unfold(t, unfolding)
        if body is not None:
            return go(body, unfolding + (t.decl(),))
        return _rebuild(t, [go(c, unfolding) for c in t.children()])

    def read(a: smt.ExprRef, i: smt.ExprRef, unfolding: tuple) -> smt.ExprRef:
        if a.get_id() in arrays:
            return smt.Select(a, i)
        if smt.is_store(a):
            m, j, v = a.children()
            return smt.If(
                i == go(j, unfolding), go(v, unfolding), read(m, i, unfolding)
            )
        if smt.is_if(a):
            c, x, y = a.children()
            return smt.If(
                go(c, unfolding), read(x, i, unfolding), read(y, i, unfolding)
            )
        body = _unfold(a, unfolding) if has(a) else None
        if body is not None:
            return read(body, i, unfolding + (a.decl(),))
        return smt.Select(go(a, unfolding), i)

    return [go(t) for t in terms]


Port = tuple[smt.ExprRef, smt.ExprRef, smt.ExprRef]


def _unused(a: smt.ExprRef) -> Port:
    """A write port of array ``a`` that writes nothing."""
    sort = a.sort()
    assert isinstance(sort, smt.ArraySortRef)
    return smt.BoolVal(False, a.ctx), _zero(sort.domain()), _zero(sort.range())


def _writes(a: smt.ExprRef, t: smt.ExprRef, unfolding: tuple = ()) -> list[Port]:
    """The next value ``t`` of array ``a`` as write ports ``(guard, index, value)``,
    in order. The branches of an ``If`` share ports: the k-th write of each."""
    if t.eq(a):
        return []
    if smt.is_store(t):
        base, i, x = t.children()
        return _writes(a, base, unfolding) + [(smt.BoolVal(True, t.ctx), i, x)]
    if smt.is_if(t):
        c, x, y = t.children()
        then, else_ = _writes(a, x, unfolding), _writes(a, y, unfolding)
        then += [_unused(a)] * (len(else_) - len(then))
        else_ += [_unused(a)] * (len(then) - len(else_))
        return [
            (_if(c, w[0], v[0]), _if(c, w[1], v[1]), _if(c, w[2], v[2]))
            for w, v in zip(then, else_)
        ]
    body = _unfold(t, unfolding)
    if body is not None:
        return _writes(a, body, unfolding + (t.decl(),))
    raise ValueError(f"the next value of {a} is not writes to {a}: {t}")


def _if(c: smt.BoolRef, x: smt.ExprRef, y: smt.ExprRef) -> smt.ExprRef:
    """``If(c, x, y)``, without the ``If`` where it is not needed."""
    if x.eq(y):
        return x
    if smt.is_true(x) and smt.is_false(y):
        return c
    return smt.If(c, x, y)


def _zero(sort: smt.SortRef) -> smt.ExprRef:
    """Some value of a scalar sort, for an unused port."""
    if sort == smt.BoolSort(sort.ctx):
        return smt.BoolVal(False, sort.ctx)
    if sort == smt.IntSort(sort.ctx):
        return smt.IntVal(0, sort.ctx)
    assert isinstance(sort, smt.BitVecSortRef)
    return smt.BitVecVal(0, sort.size(), sort.ctx)
