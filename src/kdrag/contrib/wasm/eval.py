"""
Small-step semantics: a port of `step` in the reference interpreter's
`exec/eval.ml` (WebAssembly/spec, Apache-2.0).

`step(c)` follows the arms of `eval.ml` in order. The differences:

- The store is threaded through `Config` instead of mutated, and so are the
  locals, which live in the frame.
- Terminal and stuck configurations step to themselves: an empty
  instruction list, a trap, an uncaught exception, a pending host call.
- The call budget is gone, so stack exhaustion is not modeled.
- On ill-typed configurations, which validation rules out, the result is
  unspecified instead of `Crash`.
- `Refer r` is `Plain(Const(r))`, and `memory.init` stores its byte as an
  i32 rather than an i64: both store the same byte.
"""

import kdrag.smt as smt

from ._semantics import build, definition
from .numerics import binary, compare, convert, test, unary
from .syntax import (
    BV64,
    Admin,
    Admins,
    ArrayInst,
    Bool,
    Catch,
    Catches,
    Code,
    Config,
    ElemSegment,
    Frame,
    FuncInst,
    HeapType,
    Instr,
    Instrs,
    Int,
    LoadOp,
    MemInst,
    ModuleInst,
    Outcome,
    RefType,
    Segment,
    Stack,
    StoreOp,
    StructInst,
    TableInst,
    Trap,
    Val,
    WasmStore,
)

If, And, Or, Not = smt.If, smt.And, smt.Or, smt.Not
ExprRef = smt.ExprRef
PAGE_BITS = 16  # 64 KiB pages


def _replace(record: ExprRef, **changes: ExprRef) -> ExprRef:
    """`record` with some fields changed, for a single-constructor datatype."""
    sort = record.sort()
    assert isinstance(sort, smt.DatatypeSortRef) and sort.num_constructors() == 1
    cons = sort.constructor(0)
    fields = []
    for i in range(cons.arity()):
        accessor = sort.accessor(0, i)
        fields.append(changes.pop(accessor.name(), None))
        if fields[-1] is None:
            fields[-1] = accessor(record)
    assert not changes, f"no fields {list(changes)} in {sort}"
    return cons(*fields)


def _next(
    c: ExprRef,
    vs: ExprRef,
    new: list[ExprRef] = [],
    store: ExprRef | None = None,
    frame: ExprRef | None = None,
) -> ExprRef:
    """`{c with code = vs, new @ tl es}`, optionally with a new store or frame."""
    es = Admins.tail(Code.admins(Config.code(c)))
    for a in reversed(new):
        es = Admins.Then(a, es)
    return Config(
        Config.store(c) if store is None else store,
        Config.frame(c) if frame is None else frame,
        Code.Code(vs, es),
    )


def _bool(b: smt.BoolRef) -> ExprRef:
    return Val.I32(If(b, smt.BitVecVal(1, 32), smt.BitVecVal(0, 32)))


def _addr(v: ExprRef) -> ExprRef:
    """`addr_of_num`: an i32 or i64 as a 64-bit address."""
    return If(Val.is_I32(v), smt.ZeroExt(32, Val.i32(v)), Val.i64(v))


def _num_of_addr(wide: smt.BoolRef, a: ExprRef) -> ExprRef:
    """`num_of_addr`: an address as an i64, or as an i32 for 32-bit memories and tables."""
    return If(wide, Val.I64(a), Val.I32(smt.Extract(31, 0, a)))


def _addr_add(v: ExprRef, k: int | ExprRef) -> ExprRef:
    """`addr_add`, in the type of `v`."""
    k64 = smt.BitVecVal(k, 64) if isinstance(k, int) else k
    return If(
        Val.is_I32(v),
        Val.I32(Val.i32(v) + smt.Extract(31, 0, k64)),
        Val.I64(Val.i64(v) + k64),
    )


def _oob(i: ExprRef, n: ExprRef, bound: ExprRef) -> smt.BoolRef:
    """`oob i n bound`: `i + n > bound` without wrapping around."""
    assert isinstance(bound, smt.BitVecRef)
    width = max(64, bound.size()) + 1

    def wide(x):
        return smt.ZeroExt(width - x.size(), x)

    return smt.UGT(wide(i) + wide(n), wide(bound))


def _mem_bound(mem: ExprRef) -> ExprRef:
    """The memory size in bytes, as an 80-bit vector so it cannot wrap."""
    return smt.ZeroExt(16, MemInst.pages(mem)) << PAGE_BITS


def _jumping(a: ExprRef) -> smt.BoolRef:
    """`is_jumping`."""
    return Or(
        Admin.is_Returning(a),
        Admin.is_ReturningInvoke(a),
        Admin.is_Breaking(a),
        Admin.is_Throwing(a),
        Admin.is_Trapping(a),
    )


def _func_type(f: ExprRef) -> ExprRef:
    return If(FuncInst.is_Func(f), FuncInst.func_type(f), FuncInst.host_type(f))


def _func_params(f: ExprRef) -> ExprRef:
    return If(FuncInst.is_Func(f), FuncInst.func_params(f), FuncInst.host_params(f))


# Lists


@definition(Stack, n=Int, s=Stack)
def take(n, s):
    """The top `n` values."""
    return If(n <= 0, Stack.Nil, Stack.Push(Stack.top(s), take(n - 1, Stack.rest(s))))


@definition(Stack, n=Int, s=Stack)
def drop(n, s):
    """All but the top `n` values."""
    return If(n <= 0, s, drop(n - 1, Stack.rest(s)))


@definition(Stack, s=Stack, t=Stack)
def append(s, t):
    """`s @ t`: the values of `s` on top of `t`."""
    return If(Stack.is_Nil(s), t, Stack.Push(Stack.top(s), append(Stack.rest(s), t)))


@definition(Admins, xs=Instrs, tail=Admins)
def plains(xs, tail):
    """`List.map plain xs @ tail`."""
    return If(
        Instrs.is_Done(xs),
        tail,
        Admins.Then(Admin.Plain(Instrs.first(xs)), plains(Instrs.then(xs), tail)),
    )


@definition(smt.ArraySort(Int, Val), locals=smt.ArraySort(Int, Val), n=Int, s=Stack)
def bind_args(locals, n, s):
    """Locals `0..n-1` set from the top `n` values, the top being local `n-1`."""
    return If(
        n <= 0,
        locals,
        bind_args(smt.Store(locals, n - 1, Stack.top(s)), n - 1, Stack.rest(s)),
    )


@definition(smt.ArraySort(Int, Val), locals=smt.ArraySort(Int, Val), i=Int, s=Stack)
def bind_locals(locals, i, s):
    """Locals from `i` on set from the values of `s`, top first."""
    return If(
        Stack.is_Nil(s),
        locals,
        bind_locals(smt.Store(locals, i, Stack.top(s)), i + 1, Stack.rest(s)),
    )


@definition(
    smt.ArraySort(BV64, Val), slots=smt.ArraySort(BV64, Val), k=BV64, n=BV64, r=Val
)
def fill_slots(slots, k, n, r):
    """`slots` with `n` slots from `k` on set to `r`."""
    return If(n == 0, slots, fill_slots(smt.Store(slots, k, r), k + 1, n - 1, r))


# Memory


@definition(Bool, mem=MemInst, a=BV64, offset=BV64, n=BV64)
def in_bounds(mem, a, offset, n):
    """Bytes `a + offset` up to `a + offset + n` lie in `mem`, with no wrap-around."""
    return Not(_oob(smt.ZeroExt(16, a) + smt.ZeroExt(16, offset), n, _mem_bound(mem)))


def _read(mem: ExprRef, ea: ExprRef, n: int) -> ExprRef:
    """`n` bytes at `ea`, little-endian."""
    data = MemInst.bytes(mem)
    if n == 1:
        return data[ea]
    return smt.Concat(*[data[ea + k] for k in reversed(range(n))])


def _write(mem: ExprRef, ea: ExprRef, x: ExprRef, n: int) -> ExprRef:
    """`mem` with the low `n` bytes of `x` stored at `ea`, little-endian."""
    data = MemInst.bytes(mem)
    for k in range(n):
        data = smt.Store(data, ea + k, smt.Extract(8 * k + 7, 8 * k, x))
    return _replace(mem, bytes=data)


_LOAD = {  # op: (bytes, result)
    "i32_load": (4, lambda b: Val.I32(b)),
    "i64_load": (8, lambda b: Val.I64(b)),
    "f32_load": (4, lambda b: Val.F32(b)),
    "f64_load": (8, lambda b: Val.F64(b)),
    "i32_load8_s": (1, lambda b: Val.I32(smt.SignExt(24, b))),
    "i32_load8_u": (1, lambda b: Val.I32(smt.ZeroExt(24, b))),
    "i32_load16_s": (2, lambda b: Val.I32(smt.SignExt(16, b))),
    "i32_load16_u": (2, lambda b: Val.I32(smt.ZeroExt(16, b))),
    "i64_load8_s": (1, lambda b: Val.I64(smt.SignExt(56, b))),
    "i64_load8_u": (1, lambda b: Val.I64(smt.ZeroExt(56, b))),
    "i64_load16_s": (2, lambda b: Val.I64(smt.SignExt(48, b))),
    "i64_load16_u": (2, lambda b: Val.I64(smt.ZeroExt(48, b))),
    "i64_load32_s": (4, lambda b: Val.I64(smt.SignExt(32, b))),
    "i64_load32_u": (4, lambda b: Val.I64(smt.ZeroExt(32, b))),
}
_STORE = {  # op: (bytes, bits of the operand)
    "i32_store": (4, Val.i32),
    "i64_store": (8, Val.i64),
    "f32_store": (4, Val.f32),
    "f64_store": (8, Val.f64),
    "i32_store8": (1, Val.i32),
    "i32_store16": (2, Val.i32),
    "i64_store8": (1, Val.i64),
    "i64_store16": (2, Val.i64),
    "i64_store32": (4, Val.i64),
}


def _by_op(op: ExprRef, enum, cases: dict[str, ExprRef]) -> ExprRef:
    items = list(cases.items())
    out = items[-1][1]
    for name, value in reversed(items[:-1]):
        out = If(op == getattr(enum, name), value, out)
    return out


@definition(BV64, op=LoadOp)
def load_size(op):
    """The bytes a load reads."""
    return _by_op(op, LoadOp, {k: smt.BitVecVal(n, 64) for k, (n, _) in _LOAD.items()})


@definition(BV64, op=StoreOp)
def store_size(op):
    """The bytes a store writes."""
    return _by_op(
        op, StoreOp, {k: smt.BitVecVal(n, 64) for k, (n, _) in _STORE.items()}
    )


@definition(Val, mem=MemInst, op=LoadOp, ea=BV64)
def load_value(mem, op, ea):
    """`Memory.load_num` and `load_num_packed` at an address in bounds."""
    return _by_op(op, LoadOp, {k: f(_read(mem, ea, n)) for k, (n, f) in _LOAD.items()})


@definition(MemInst, mem=MemInst, op=StoreOp, ea=BV64, v=Val)
def store_value(mem, op, ea, v):
    """`Memory.store_num` and `store_num_packed` at an address in bounds."""
    return _by_op(
        op, StoreOp, {k: _write(mem, ea, bits(v), n) for k, (n, bits) in _STORE.items()}
    )


# Aggregates

BV32 = smt.BitVecSort(32)
Fields = smt.ArraySort(Int, Val)
Slots = smt.ArraySort(BV32, Val)


def _packed(pack: ExprRef, v: ExprRef) -> ExprRef:
    """`Aggr.write_field`: a value for a field of the given packing."""
    x = Val.i32(v)
    return If(pack == 8, Val.I32(x & 0xFF), If(pack == 16, Val.I32(x & 0xFFFF), v))


def _unpacked(pack: ExprRef, signed: ExprRef, v: ExprRef) -> ExprRef:
    """`Aggr.read_field`: a field's value, extended if packed."""
    x = Val.i32(v)

    def extend(bits):
        low = smt.Extract(bits - 1, 0, x)
        return Val.I32(
            If(signed, smt.SignExt(32 - bits, low), smt.ZeroExt(32 - bits, low))
        )

    return If(pack == 8, extend(8), If(pack == 16, extend(16), v))


@definition(Fields, packs=smt.SeqSort(Int), k=Int, s=Stack)
def struct_fields(packs, k, s):
    """The first `k` fields, popped from `s` with the last on top."""
    return If(
        k <= 0,
        smt.K(Int, Val.NullRef),
        smt.Store(
            struct_fields(packs, k - 1, Stack.rest(s)),
            k - 1,
            _packed(packs[k - 1], Stack.top(s)),
        ),
    )


@definition(Fields, s=Stack, i=Int)
def listed_fields(s, i):
    """Fields from `i` on, from a list with the first on top."""
    return If(
        Stack.is_Nil(s),
        smt.K(Int, Val.NullRef),
        smt.Store(listed_fields(Stack.rest(s), i + 1), i, Stack.top(s)),
    )


@definition(Slots, pack=Int, k=BV32, s=Stack)
def stack_slots(pack, k, s):
    """The first `k` slots, popped from `s` with the last on top."""
    return If(
        k == 0,
        smt.K(BV32, Val.NullRef),
        smt.Store(
            stack_slots(pack, k - 1, Stack.rest(s)), k - 1, _packed(pack, Stack.top(s))
        ),
    )


@definition(Slots, refs=smt.ArraySort(BV64, Val), start=BV64, k=BV32)
def elem_slots(refs, start, k):
    """The first `k` slots, read from `refs` at `start`."""
    return If(
        k == 0,
        smt.K(BV32, Val.NullRef),
        smt.Store(
            elem_slots(refs, start, k - 1), k - 1, refs[start + smt.ZeroExt(32, k - 1)]
        ),
    )


@definition(Slots, mem=MemInst, op=LoadOp, size=BV64, start=BV64, k=BV32)
def data_slots(mem, op, size, start, k):
    """The first `k` slots, loaded from the bytes of `mem` at `start`, `size` bytes apart."""
    return If(
        k == 0,
        smt.K(BV32, Val.NullRef),
        smt.Store(
            data_slots(mem, op, size, start, k - 1),
            k - 1,
            load_value(mem, op, start + smt.ZeroExt(32, k - 1) * size),
        ),
    )


# References


@definition(Bool, s=WasmStore, m=ModuleInst, v=Val, rt=RefType)
def ref_matches(s, m, v, rt):
    """`Match.match_reftype (type_of_ref v) rt`, with `rt`'s type indices relative to `m`."""
    h = RefType.heap(rt)

    def heap(*names):
        return Or(*(h == getattr(HeapType, f"{n}HT") for n in names))

    def deftype(t):
        expected = ModuleInst.type_ids(m)[HeapType.deftype(h)]
        return And(HeapType.is_DefHT(h), WasmStore.subtype(s)[t, expected])

    struct = WasmStore.structs(s)[Val.struct_addr(v)]
    array = WasmStore.arrays(s)[Val.array_addr(v)]
    func = WasmStore.funcs(s)[Val.func_addr(v)]
    return If(
        Val.is_NullRef(v),
        RefType.nullable(rt),
        If(
            Val.is_I31Ref(v),
            heap("I31", "Eq", "Any"),
            If(
                Val.is_StructRef(v),
                Or(
                    heap("Struct", "Eq", "Any"), deftype(StructInst.struct_type(struct))
                ),
                If(
                    Val.is_ArrayRef(v),
                    Or(
                        heap("Array", "Eq", "Any"), deftype(ArrayInst.array_type(array))
                    ),
                    If(
                        Val.is_FuncRef(v),
                        Or(heap("Func"), deftype(_func_type(func))),
                        If(
                            Val.is_ExnRef(v),
                            heap("Exn"),
                            If(Val.is_HostRef(v), heap("Any"), heap("Extern")),
                        ),
                    ),
                ),
            ),
        ),
    )


@definition(Admin, s=WasmStore, m=ModuleInst, x=Int, y=Int, i=Val)
def call_indirect(s, m, x, y, i):
    """The `Invoke` or `Trapping` that `call_indirect x y` at index `i` becomes."""
    table = WasmStore.tables(s)[ModuleInst.table_addrs(m)[x]]
    r = TableInst.elements(table)[_addr(i)]
    actual = _func_type(WasmStore.funcs(s)[Val.func_addr(r)])
    expected = ModuleInst.type_ids(m)[y]
    return If(
        smt.UGE(_addr(i), TableInst.size(table)),
        Admin.Trapping(Trap.undefined_element),
        If(
            Val.is_NullRef(r),
            Admin.Trapping(Trap.uninitialized_element),
            If(
                Or(actual == expected, WasmStore.subtype(s)[actual, expected]),
                Admin.Invoke(Val.func_addr(r)),
                Admin.Trapping(Trap.indirect_call_type_mismatch),
            ),
        ),
    )


# Steps


@definition(Config, c=Config)
def step(c):
    """One step of `eval.ml`'s `step`; terminal and stuck configurations stay put."""
    es = Code.admins(Config.code(c))
    e = Admins.head(es)
    return If(
        Admins.is_End(es),
        c,
        If(
            Admin.is_Plain(e),
            step_plain(c),
            If(
                Admin.is_Label(e),
                step_label(c),
                If(
                    Admin.is_Activation(e),
                    step_activation(c),
                    If(
                        Admin.is_Handler(e),
                        step_handler(c),
                        If(Admin.is_Invoke(e), step_invoke(c), c),
                    ),
                ),
            ),
        ),
    )


@definition(Config, c=Config)
def step_label(c):
    """The `Label` arms."""
    vs = Code.values(Config.code(c))
    e = Admins.head(Code.admins(Config.code(c)))
    rest = Admins.tail(Code.admins(Config.code(c)))
    n, cont, inner = Admin.label_arity(e), Admin.label_cont(e), Admin.label_code(e)
    h = Admins.head(Code.admins(inner))
    after = step(Config(Config.store(c), Config.frame(c), inner))
    return If(
        Admins.is_End(Code.admins(inner)),
        _next(c, append(Code.values(inner), vs)),
        If(
            And(Admin.is_Breaking(h), Admin.break_depth(h) == 0),
            Config(
                Config.store(c),
                Config.frame(c),
                Code.Code(
                    append(take(n, Admin.break_values(h)), vs),
                    plains(cont, rest),
                ),
            ),
            If(
                Admin.is_Breaking(h),
                _next(
                    c,
                    vs,
                    [Admin.Breaking(Admin.break_depth(h) - 1, Admin.break_values(h))],
                ),
                If(
                    _jumping(h),
                    _next(c, vs, [h]),
                    Config(
                        Config.store(after),
                        Config.frame(after),
                        Code.Code(
                            vs,
                            Admins.Then(Admin.Label(n, cont, Config.code(after)), rest),
                        ),
                    ),
                ),
            ),
        ),
    )


@definition(Config, c=Config)
def step_activation(c):
    """The `Frame` arms."""
    vs = Code.values(Config.code(c))
    e = Admins.head(Code.admins(Config.code(c)))
    rest = Admins.tail(Code.admins(Config.code(c)))
    n, frame, inner = (
        Admin.frame_arity(e),
        Admin.activation_frame(e),
        Admin.frame_code(e),
    )
    h = Admins.head(Code.admins(inner))
    callee = WasmStore.funcs(Config.store(c))[Admin.tail_func(h)]
    after = step(Config(Config.store(c), frame, inner))
    return If(
        Admins.is_End(Code.admins(inner)),
        _next(c, append(Code.values(inner), vs)),
        If(
            Admin.is_Returning(h),
            _next(c, append(take(n, Admin.return_values(h)), vs)),
            If(
                Admin.is_ReturningInvoke(h),
                _next(
                    c,
                    append(take(_func_params(callee), Admin.tail_values(h)), vs),
                    [Admin.Invoke(Admin.tail_func(h))],
                ),
                If(
                    _jumping(h),
                    _next(c, vs, [h]),
                    Config(
                        Config.store(after),
                        Config.frame(c),
                        Code.Code(
                            vs,
                            Admins.Then(
                                Admin.Activation(
                                    n, Config.frame(after), Config.code(after)
                                ),
                                rest,
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )


@definition(Config, c=Config)
def step_handler(c):
    """The `Handler` arms."""
    vs = Code.values(Config.code(c))
    e = Admins.head(Code.admins(Config.code(c)))
    rest = Admins.tail(Code.admins(Config.code(c)))
    n, cs, inner = (
        Admin.handler_arity(e),
        Admin.handler_catches(e),
        Admin.handler_code(e),
    )
    h = Admins.head(Code.admins(inner))
    module = WasmStore.modules(Config.store(c))[Frame.module(Config.frame(c))]

    def tag(x):
        return ModuleInst.tag_addrs(module)[x]

    def br(x):
        return Admin.Plain(Instr.Br(x))

    clause = Catches.catch(cs)
    a, payload = Admin.throw_tag_addr(h), Admin.throw_values(h)
    exn = Val.ExnRef(a, payload)
    skip = _next(c, vs, [Admin.Handler(n, Catches.more(cs), inner)])
    after = step(Config(Config.store(c), Config.frame(c), inner))
    throwing = Admin.is_Throwing(h)
    return If(
        Admins.is_End(Code.admins(inner)),
        _next(c, append(Code.values(inner), vs)),
        If(
            And(throwing, Catches.is_NoCatch(cs)),
            _next(c, vs, [h]),
            If(
                And(throwing, Catch.is_Catch(clause)),
                If(
                    a == tag(Catch.catch_tag(clause)),
                    _next(c, append(payload, vs), [br(Catch.catch_label(clause))]),
                    skip,
                ),
                If(
                    And(throwing, Catch.is_CatchRef(clause)),
                    If(
                        a == tag(Catch.catch_ref_tag(clause)),
                        _next(
                            c,
                            Stack.Push(exn, append(payload, vs)),
                            [br(Catch.catch_ref_label(clause))],
                        ),
                        skip,
                    ),
                    If(
                        And(throwing, Catch.is_CatchAll(clause)),
                        _next(c, vs, [br(Catch.catch_all_label(clause))]),
                        If(
                            throwing,  # CatchAllRef
                            _next(
                                c,
                                Stack.Push(exn, vs),
                                [br(Catch.catch_all_ref_label(clause))],
                            ),
                            If(
                                _jumping(h),
                                _next(c, vs, [h]),
                                Config(
                                    Config.store(after),
                                    Config.frame(after),
                                    Code.Code(
                                        vs,
                                        Admins.Then(
                                            Admin.Handler(n, cs, Config.code(after)),
                                            rest,
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )


@definition(Config, c=Config)
def step_invoke(c):
    """The `Invoke` arm: enter a function, or stop at a host call."""
    vs = Code.values(Config.code(c))
    e = Admins.head(Code.admins(Config.code(c)))
    f = Admin.invoke_func(e)
    func = WasmStore.funcs(Config.store(c))[f]
    params = _func_params(func)
    results = FuncInst.func_results(func)
    locals = bind_locals(
        bind_args(smt.K(Int, Val.NullRef), params, vs),
        params,
        FuncInst.func_locals(func),
    )
    body = Admin.Label(
        results,
        Instrs.Done,
        Code.Code(Stack.Nil, plains(FuncInst.func_body(func), Admins.End)),
    )
    frame = Frame(FuncInst.func_module(func), locals)
    return If(
        FuncInst.is_Func(func),
        _next(
            c,
            drop(params, vs),
            [
                Admin.Activation(
                    results, frame, Code.Code(Stack.Nil, Admins.Then(body, Admins.End))
                )
            ],
        ),
        _next(c, drop(params, vs), [Admin.CallingHost(f, take(params, vs))]),
    )


def _outcome(c: ExprRef, r: ExprRef, vs: ExprRef) -> ExprRef:
    """Push the value of `r` on `vs`, or trap."""
    return If(
        Outcome.is_Value(r),
        _next(c, Stack.Push(Outcome.value(r), vs)),
        _next(c, vs, [Admin.Trapping(Outcome.trapped(r))]),
    )


def _plain_cases(c: ExprRef) -> dict[str, ExprRef]:
    """The `Plain` arms of `step`, by instruction constructor."""
    store, frame = Config.store(c), Config.frame(c)
    vs = Code.values(Config.code(c))
    i = Admin.instr(Admins.head(Code.admins(Config.code(c))))
    v1, vs1 = Stack.top(vs), Stack.rest(vs)
    v2, vs2 = Stack.top(vs1), Stack.rest(vs1)
    v3, vs3 = Stack.top(vs2), Stack.rest(vs2)
    v4, vs4 = Stack.top(vs3), Stack.rest(vs3)
    v5, vs5 = Stack.top(vs4), Stack.rest(vs4)
    module = WasmStore.modules(store)[Frame.module(frame)]
    locals = Frame.locals(frame)

    def trap(reason, vs):
        return _next(c, vs, [Admin.Trapping(getattr(Trap, reason))])

    def plain(i):
        return Admin.Plain(i)

    def const(v):
        return plain(Instr.Const(v))

    def with_store(vs, **changes):
        return _next(c, vs, store=_replace(store, **changes))

    def label(arity, cont, args, body):
        return Admin.Label(arity, cont, Code.Code(args, plains(body, Admins.End)))

    # Instance lookups.
    func_addr = ModuleInst.func_addrs(module)
    global_addr = ModuleInst.global_addrs(module)
    tables, mems = WasmStore.tables(store), WasmStore.mems(store)
    elems, datas = WasmStore.elems(store), WasmStore.datas(store)

    def table(x):
        return tables[ModuleInst.table_addrs(module)[x]]

    def set_table(x, tab):
        return smt.Store(tables, ModuleInst.table_addrs(module)[x], tab)

    def mem(x):
        return mems[ModuleInst.mem_addrs(module)[x]]

    def set_mem(x, m):
        return smt.Store(mems, ModuleInst.mem_addrs(module)[x], m)

    def elem(y):
        return elems[ModuleInst.elem_addrs(module)[y]]

    def data(y):
        return datas[ModuleInst.data_addrs(module)[y]]

    cases = {}  # constructor name: next configuration

    cases["Unreachable"] = trap("unreachable", vs)
    cases["Nop"] = _next(c, vs)
    cases["Drop"] = _next(c, vs1)
    cases["Select"] = _next(c, Stack.Push(If(Val.i32(v1) == 0, v2, v3), vs3))

    n1, n2 = Instr.block_params(i), Instr.block_results(i)
    cases["Block"] = _next(
        c, drop(n1, vs), [label(n2, Instrs.Done, take(n1, vs), Instr.block_body(i))]
    )
    n1 = Instr.loop_params(i)
    cases["Loop"] = _next(
        c,
        drop(n1, vs),
        [label(n1, Instrs.Seq(i, Instrs.Done), take(n1, vs), Instr.loop_body(i))],
    )
    block = Instr.Block(
        Instr.if_params(i),
        Instr.if_results(i),
        If(Val.i32(v1) == 0, Instr.else_body(i), Instr.then_body(i)),
    )
    cases["If"] = _next(c, vs1, [plain(block)])
    cases["Br"] = _next(c, Stack.Nil, [Admin.Breaking(Instr.br_label(i), vs)])
    cases["BrIf"] = If(
        Val.i32(v1) == 0,
        _next(c, vs1),
        _next(c, vs1, [plain(Instr.Br(Instr.br_if_label(i)))]),
    )
    labels = Instr.br_table_labels(i)
    index = smt.BV2Int(Val.i32(v1))
    cases["BrTable"] = If(
        index >= smt.Length(labels),
        _next(c, vs1, [plain(Instr.Br(Instr.br_table_default(i)))]),
        _next(c, vs1, [plain(Instr.Br(labels[index]))]),
    )
    cases["BrOnNull"] = If(
        Val.is_NullRef(v1),
        _next(c, vs1, [plain(Instr.Br(Instr.br_on_null_label(i)))]),
        _next(c, vs),
    )
    cases["BrOnNonNull"] = If(
        Val.is_NullRef(v1),
        _next(c, vs1),
        _next(c, vs, [plain(Instr.Br(Instr.br_on_non_null_label(i)))]),
    )
    cases["BrOnCast"] = If(
        ref_matches(store, module, v1, Instr.br_on_cast_type(i)),
        _next(c, vs, [plain(Instr.Br(Instr.br_on_cast_label(i)))]),
        _next(c, vs),
    )
    cases["BrOnCastFail"] = If(
        ref_matches(store, module, v1, Instr.br_on_cast_fail_type(i)),
        _next(c, vs),
        _next(c, vs, [plain(Instr.Br(Instr.br_on_cast_fail_label(i)))]),
    )
    cases["Return"] = _next(c, Stack.Nil, [Admin.Returning(vs)])
    cases["Call"] = _next(c, vs, [Admin.Invoke(func_addr[Instr.call_func(i)])])
    cases["CallRef"] = If(
        Val.is_NullRef(v1),
        trap("null_function_reference", vs1),
        _next(c, vs1, [Admin.Invoke(Val.func_addr(v1))]),
    )
    cases["CallIndirect"] = _next(
        c,
        vs1,
        [
            call_indirect(
                store,
                module,
                Instr.call_indirect_table(i),
                Instr.call_indirect_type(i),
                v1,
            )
        ],
    )
    cases["ReturnCall"] = _next(
        c, vs, [Admin.ReturningInvoke(vs, func_addr[Instr.return_call_func(i)])]
    )
    cases["ReturnCallRef"] = If(
        Val.is_NullRef(v1),
        trap("null_function_reference", vs1),
        _next(c, vs1, [Admin.ReturningInvoke(vs1, Val.func_addr(v1))]),
    )
    target = call_indirect(
        store,
        module,
        Instr.return_call_indirect_table(i),
        Instr.return_call_indirect_type(i),
        v1,
    )
    cases["ReturnCallIndirect"] = If(
        Admin.is_Invoke(target),
        _next(c, vs1, [Admin.ReturningInvoke(vs1, Admin.invoke_func(target))]),
        _next(c, vs1, [target]),
    )
    n = Instr.throw_arity(i)
    tag = ModuleInst.tag_addrs(module)[Instr.throw_tag(i)]
    cases["Throw"] = _next(c, drop(n, vs), [Admin.Throwing(tag, take(n, vs))])
    cases["ThrowRef"] = If(
        Val.is_NullRef(v1),
        trap("null_exception_reference", vs1),
        _next(c, vs1, [Admin.Throwing(Val.exn_tag(v1), Val.exn_payload(v1))]),
    )
    n1, n2 = Instr.try_params(i), Instr.try_results(i)
    body = label(n2, Instrs.Done, take(n1, vs), Instr.try_body(i))
    cases["TryTable"] = _next(
        c,
        drop(n1, vs),
        [
            Admin.Handler(
                n2,
                Instr.try_catches(i),
                Code.Code(Stack.Nil, Admins.Then(body, Admins.End)),
            )
        ],
    )

    # Variables
    cases["LocalGet"] = _next(c, Stack.Push(locals[Instr.local_get(i)], vs))
    cases["LocalSet"] = _next(
        c, vs1, frame=_replace(frame, locals=smt.Store(locals, Instr.local_set(i), v1))
    )
    cases["LocalTee"] = _next(
        c, vs, frame=_replace(frame, locals=smt.Store(locals, Instr.local_tee(i), v1))
    )
    globals = WasmStore.globals(store)
    cases["GlobalGet"] = _next(
        c, Stack.Push(globals[global_addr[Instr.global_get(i)]], vs)
    )
    cases["GlobalSet"] = with_store(
        vs1, globals=smt.Store(globals, global_addr[Instr.global_set(i)], v1)
    )

    # Tables
    tab = table(Instr.table_get(i))
    cases["TableGet"] = If(
        smt.ULT(_addr(v1), TableInst.size(tab)),
        _next(c, Stack.Push(TableInst.elements(tab)[_addr(v1)], vs1)),
        trap("out_of_bounds_table_access", vs1),
    )
    x = Instr.table_set(i)
    tab = table(x)
    cases["TableSet"] = If(
        smt.ULT(_addr(v2), TableInst.size(tab)),
        with_store(
            vs2,
            tables=set_table(
                x,
                _replace(
                    tab, elements=smt.Store(TableInst.elements(tab), _addr(v2), v1)
                ),
            ),
        ),
        trap("out_of_bounds_table_access", vs2),
    )
    tab = table(Instr.table_size(i))
    cases["TableSize"] = _next(
        c, Stack.Push(_num_of_addr(TableInst.table64(tab), TableInst.size(tab)), vs)
    )
    x = Instr.table_grow(i)
    tab = table(x)
    old, delta = TableInst.size(tab), _addr(v1)
    new = old + delta
    grown = fill_slots(TableInst.elements(tab), old, delta, v2)
    cases["TableGrow"] = If(
        # OCaml's `Array.make` refuses more than 2^54 - 1 elements (the reference's OutOfMemory)
        And(
            smt.UGE(new, old), smt.ULE(new, TableInst.max(tab)), smt.ULE(new, 2**54 - 1)
        ),
        with_store(
            Stack.Push(_num_of_addr(TableInst.table64(tab), old), vs2),
            tables=set_table(x, _replace(tab, elements=grown, size=new)),
        ),
        _next(
            c,
            Stack.Push(
                _num_of_addr(TableInst.table64(tab), smt.BitVecVal(-1, 64)), vs2
            ),
        ),
    )
    x = Instr.table_fill(i)
    cases["TableFill"] = If(
        _oob(_addr(v3), _addr(v1), TableInst.size(table(x))),
        trap("out_of_bounds_table_access", vs3),
        If(
            _addr(v1) == 0,
            _next(c, vs3),
            _next(
                c,
                vs3,
                [
                    const(v3),
                    const(v2),
                    plain(Instr.TableSet(x)),
                    const(_addr_add(v3, 1)),
                    const(v2),
                    const(_addr_add(v1, -1)),
                    plain(Instr.TableFill(x)),
                ],
            ),
        ),
    )
    x, y = Instr.table_copy_dst(i), Instr.table_copy_src(i)
    n, s, d = v1, v2, v3
    last = _addr(n) - 1
    cases["TableCopy"] = If(
        Or(
            _oob(_addr(d), _addr(n), TableInst.size(table(x))),
            _oob(_addr(s), _addr(n), TableInst.size(table(y))),
        ),
        trap("out_of_bounds_table_access", vs3),
        If(
            _addr(n) == 0,
            _next(c, vs3),
            If(
                smt.ULE(_addr(d), _addr(s)),
                _next(
                    c,
                    vs3,
                    [
                        const(d),
                        const(s),
                        plain(Instr.TableGet(y)),
                        plain(Instr.TableSet(x)),
                        const(_addr_add(d, 1)),
                        const(_addr_add(s, 1)),
                        const(_addr_add(n, -1)),
                        plain(Instr.TableCopy(x, y)),
                    ],
                ),
                _next(
                    c,
                    vs3,
                    [
                        const(_addr_add(d, last)),
                        const(_addr_add(s, last)),
                        plain(Instr.TableGet(y)),
                        plain(Instr.TableSet(x)),
                        const(d),
                        const(s),
                        const(_addr_add(n, -1)),
                        plain(Instr.TableCopy(x, y)),
                    ],
                ),
            ),
        ),
    )
    x, y = Instr.table_init_table(i), Instr.table_init_elem(i)
    segment = elem(y)
    cases["TableInit"] = If(
        Or(
            _oob(_addr(d), _addr(n), TableInst.size(table(x))),
            _oob(_addr(s), _addr(n), ElemSegment.elem_size(segment)),
        ),
        trap("out_of_bounds_table_access", vs3),
        If(
            _addr(n) == 0,
            _next(c, vs3),
            _next(
                c,
                vs3,
                [
                    const(d),
                    const(ElemSegment.refs(segment)[_addr(s)]),
                    plain(Instr.TableSet(x)),
                    const(_addr_add(d, 1)),
                    const(_addr_add(s, 1)),
                    const(_addr_add(n, -1)),
                    plain(Instr.TableInit(x, y)),
                ],
            ),
        ),
    )
    y = Instr.elem_drop(i)
    cases["ElemDrop"] = with_store(
        vs,
        elems=smt.Store(
            elems,
            ModuleInst.elem_addrs(module)[y],
            _replace(elem(y), elem_size=smt.BitVecVal(0, 64)),
        ),
    )

    # Memories
    x, op, offset = Instr.load_mem(i), Instr.load_op(i), Instr.load_offset(i)
    cases["Load"] = If(
        in_bounds(mem(x), _addr(v1), offset, load_size(op)),
        _next(c, Stack.Push(load_value(mem(x), op, _addr(v1) + offset), vs1)),
        trap("out_of_bounds_memory_access", vs1),
    )
    x, op, offset = Instr.store_mem(i), Instr.store_op(i), Instr.store_offset(i)
    cases["Store"] = If(
        in_bounds(mem(x), _addr(v2), offset, store_size(op)),
        with_store(
            vs2, mems=set_mem(x, store_value(mem(x), op, _addr(v2) + offset, v1))
        ),
        trap("out_of_bounds_memory_access", vs2),
    )
    m = mem(Instr.memory_size(i))
    cases["MemorySize"] = _next(
        c, Stack.Push(_num_of_addr(MemInst.memory64(m), MemInst.pages(m)), vs)
    )
    x = Instr.memory_grow(i)
    m = mem(x)
    old, new = MemInst.pages(m), MemInst.pages(m) + _addr(v1)
    cases["MemoryGrow"] = If(
        And(smt.UGE(new, old), smt.ULE(new, MemInst.max_pages(m))),
        with_store(
            Stack.Push(_num_of_addr(MemInst.memory64(m), old), vs1),
            mems=set_mem(x, _replace(m, pages=new)),
        ),
        _next(
            c, Stack.Push(_num_of_addr(MemInst.memory64(m), smt.BitVecVal(-1, 64)), vs1)
        ),
    )
    x = Instr.memory_fill(i)
    n, value, d = v1, v2, v3
    store8 = plain(Instr.Store(x, StoreOp.i32_store8, smt.BitVecVal(0, 64)))
    cases["MemoryFill"] = If(
        _oob(_addr(d), _addr(n), _mem_bound(mem(x))),
        trap("out_of_bounds_memory_access", vs3),
        If(
            _addr(n) == 0,
            _next(c, vs3),
            _next(
                c,
                vs3,
                [
                    const(d),
                    const(value),
                    store8,
                    const(_addr_add(d, 1)),
                    const(value),
                    const(_addr_add(n, -1)),
                    plain(Instr.MemoryFill(x)),
                ],
            ),
        ),
    )
    x, y = Instr.memory_copy_dst(i), Instr.memory_copy_src(i)
    n, s, d = v1, v2, v3
    last = _addr(n) - 1
    load8 = plain(Instr.Load(y, LoadOp.i32_load8_u, smt.BitVecVal(0, 64)))
    store8 = plain(Instr.Store(x, StoreOp.i32_store8, smt.BitVecVal(0, 64)))
    cases["MemoryCopy"] = If(
        Or(
            _oob(_addr(d), _addr(n), _mem_bound(mem(x))),
            _oob(_addr(s), _addr(n), _mem_bound(mem(y))),
        ),
        trap("out_of_bounds_memory_access", vs3),
        If(
            _addr(n) == 0,
            _next(c, vs3),
            If(
                smt.ULE(_addr(d), _addr(s)),
                _next(
                    c,
                    vs3,
                    [
                        const(d),
                        const(s),
                        load8,
                        store8,
                        const(_addr_add(d, 1)),
                        const(_addr_add(s, 1)),
                        const(_addr_add(n, -1)),
                        plain(Instr.MemoryCopy(x, y)),
                    ],
                ),
                _next(
                    c,
                    vs3,
                    [
                        const(_addr_add(d, last)),
                        const(_addr_add(s, last)),
                        load8,
                        store8,
                        const(d),
                        const(s),
                        const(_addr_add(n, -1)),
                        plain(Instr.MemoryCopy(x, y)),
                    ],
                ),
            ),
        ),
    )
    x, y = Instr.memory_init_mem(i), Instr.memory_init_data(i)
    segment = data(y)
    byte = Val.I32(smt.ZeroExt(24, Segment.data(segment)[_addr(s)]))
    store8 = plain(Instr.Store(x, StoreOp.i32_store8, smt.BitVecVal(0, 64)))
    cases["MemoryInit"] = If(
        Or(
            _oob(_addr(d), _addr(n), _mem_bound(mem(x))),
            _oob(_addr(s), _addr(n), Segment.data_size(segment)),
        ),
        trap("out_of_bounds_memory_access", vs3),
        If(
            _addr(n) == 0,
            _next(c, vs3),
            _next(
                c,
                vs3,
                [
                    const(d),
                    const(byte),
                    store8,
                    const(_addr_add(d, 1)),
                    const(_addr_add(s, 1)),
                    const(_addr_add(n, -1)),
                    plain(Instr.MemoryInit(x, y)),
                ],
            ),
        ),
    )
    y = Instr.data_drop(i)
    cases["DataDrop"] = with_store(
        vs,
        datas=smt.Store(
            datas,
            ModuleInst.data_addrs(module)[y],
            _replace(data(y), data_size=smt.BitVecVal(0, 64)),
        ),
    )

    # References
    cases["RefNull"] = _next(c, Stack.Push(Val.NullRef, vs))
    cases["RefFunc"] = _next(
        c, Stack.Push(Val.FuncRef(func_addr[Instr.ref_func(i)]), vs)
    )
    cases["RefIsNull"] = _next(c, Stack.Push(_bool(Val.is_NullRef(v1)), vs1))
    cases["RefAsNonNull"] = If(
        Val.is_NullRef(v1), trap("null_reference", vs1), _next(c, vs)
    )
    cases["RefTest"] = _next(
        c,
        Stack.Push(_bool(ref_matches(store, module, v1, Instr.ref_test_type(i))), vs1),
    )
    cases["RefCast"] = If(
        ref_matches(store, module, v1, Instr.ref_cast_type(i)),
        _next(c, vs),
        trap("cast_failure", vs1),
    )
    cases["RefEq"] = _next(c, Stack.Push(_bool(v1 == v2), vs2))
    cases["RefI31"] = _next(
        c, Stack.Push(Val.I31Ref(smt.Extract(30, 0, Val.i32(v1))), vs1)
    )
    bits = Val.i31(v1)
    cases["I31Get"] = If(
        Val.is_NullRef(v1),
        trap("null_i31_reference", vs1),
        _next(
            c,
            Stack.Push(
                Val.I32(
                    If(Instr.i31_signed(i), smt.SignExt(1, bits), smt.ZeroExt(1, bits))
                ),
                vs1,
            ),
        ),
    )
    cases["AnyConvertExtern"] = If(
        Val.is_NullRef(v1), _next(c, vs), _next(c, Stack.Push(Val.extern_ref(v1), vs1))
    )
    cases["ExternConvertAny"] = If(
        Val.is_NullRef(v1), _next(c, vs), _next(c, Stack.Push(Val.ExternRef(v1), vs1))
    )

    # Aggregates
    structs, arrays = WasmStore.structs(store), WasmStore.arrays(store)
    type_id = ModuleInst.type_ids(module)

    def new_struct(x, fields, vs):
        addr = WasmStore.next_struct(store)
        inst = StructInst(type_id[x], fields)
        return with_store(
            Stack.Push(Val.StructRef(addr), vs),
            structs=smt.Store(structs, addr, inst),
            next_struct=addr + 1,
        )

    def new_array(x, size, slots, vs):
        addr = WasmStore.next_array(store)
        inst = ArrayInst(type_id[x], size, slots)
        return with_store(
            Stack.Push(Val.ArrayRef(addr), vs),
            arrays=smt.Store(arrays, addr, inst),
            next_array=addr + 1,
        )

    def array_oob(a, k, n):  # `array_oob`: k + n > size, in 64 bits
        return smt.UGT(
            smt.ZeroExt(32, k) + smt.ZeroExt(32, n),
            smt.ZeroExt(32, ArrayInst.array_size(a)),
        )

    def ref(v):  # `Refer r`
        return const(v)

    def i32c(x):
        return const(Val.I32(x))

    packs = Instr.struct_new_packs(i)
    cases["StructNew"] = new_struct(
        Instr.struct_new_type(i),
        struct_fields(packs, smt.Length(packs), vs),
        drop(smt.Length(packs), vs),
    )
    cases["StructNewDefault"] = new_struct(
        Instr.struct_default_type(i), listed_fields(Instr.struct_defaults(i), 0), vs
    )
    fields = StructInst.fields(structs[Val.struct_addr(v1)])
    cases["StructGet"] = If(
        Val.is_NullRef(v1),
        trap("null_structure_reference", vs1),
        _next(
            c,
            Stack.Push(
                _unpacked(
                    Instr.struct_get_pack(i),
                    Instr.struct_get_signed(i),
                    fields[Instr.struct_get_field(i)],
                ),
                vs1,
            ),
        ),
    )
    target = structs[Val.struct_addr(v2)]
    cases["StructSet"] = If(
        Val.is_NullRef(v2),
        trap("null_structure_reference", vs2),
        with_store(
            vs2,
            structs=smt.Store(
                structs,
                Val.struct_addr(v2),
                _replace(
                    target,
                    fields=smt.Store(
                        StructInst.fields(target),
                        Instr.struct_set_field(i),
                        _packed(Instr.struct_set_pack(i), v1),
                    ),
                ),
            ),
        ),
    )
    cases["ArrayNew"] = new_array(
        Instr.array_new_type(i),
        Val.i32(v1),
        smt.K(BV32, _packed(Instr.array_new_pack(i), v2)),
        vs2,
    )
    cases["ArrayNewDefault"] = new_array(
        Instr.array_default_type(i),
        Val.i32(v1),
        smt.K(BV32, Instr.array_default(i)),
        vs1,
    )
    count = Instr.array_fixed_count(i)
    cases["ArrayNewFixed"] = new_array(
        Instr.array_fixed_type(i),
        smt.Int2BV(count, 32),
        stack_slots(Instr.array_fixed_pack(i), smt.Int2BV(count, 32), vs),
        drop(count, vs),
    )
    n, start = v1, v2
    segment = elem(Instr.array_elem_seg(i))
    cases["ArrayNewElem"] = If(
        _oob(_addr(start), _addr(n), ElemSegment.elem_size(segment)),
        trap("out_of_bounds_table_access", vs2),
        new_array(
            Instr.array_elem_type(i),
            Val.i32(n),
            elem_slots(ElemSegment.refs(segment), _addr(start), Val.i32(n)),
            vs2,
        ),
    )
    segment = data(Instr.array_data_seg(i))
    size = smt.Int2BV(Instr.array_data_size(i), 64)
    cases["ArrayNewData"] = If(
        _oob(_addr(start), _addr(n) * size, Segment.data_size(segment)),
        trap("out_of_bounds_memory_access", vs2),
        new_array(
            Instr.array_data_type(i),
            Val.i32(n),
            data_slots(
                MemInst(
                    Segment.data(segment),
                    smt.BitVecVal(0, 64),
                    smt.BitVecVal(0, 64),
                    smt.BoolVal(False),
                ),
                Instr.array_data_load(i),
                size,
                _addr(start),
                Val.i32(n),
            ),
            vs2,
        ),
    )
    index, a = Val.i32(v1), arrays[Val.array_addr(v2)]
    cases["ArrayGet"] = If(
        Val.is_NullRef(v2),
        trap("null_array_reference", vs2),
        If(
            array_oob(a, index, smt.BitVecVal(1, 32)),
            trap("out_of_bounds_array_access", vs2),
            _next(
                c,
                Stack.Push(
                    _unpacked(
                        Instr.array_get_pack(i),
                        Instr.array_get_signed(i),
                        ArrayInst.slots(a)[index],
                    ),
                    vs2,
                ),
            ),
        ),
    )
    index, a = Val.i32(v2), arrays[Val.array_addr(v3)]
    cases["ArraySet"] = If(
        Val.is_NullRef(v3),
        trap("null_array_reference", vs3),
        If(
            array_oob(a, index, smt.BitVecVal(1, 32)),
            trap("out_of_bounds_array_access", vs3),
            with_store(
                vs3,
                arrays=smt.Store(
                    arrays,
                    Val.array_addr(v3),
                    _replace(
                        a,
                        slots=smt.Store(
                            ArrayInst.slots(a),
                            index,
                            _packed(Instr.array_set_pack(i), v1),
                        ),
                    ),
                ),
            ),
        ),
    )
    cases["ArrayLen"] = If(
        Val.is_NullRef(v1),
        trap("null_array_reference", vs1),
        _next(
            c,
            Stack.Push(Val.I32(ArrayInst.array_size(arrays[Val.array_addr(v1)])), vs1),
        ),
    )
    n, value, d, a = Val.i32(v1), v2, Val.i32(v3), arrays[Val.array_addr(v4)]
    cases["ArrayFill"] = If(
        Val.is_NullRef(v4),
        trap("null_array_reference", vs4),
        If(
            array_oob(a, d, n),
            trap("out_of_bounds_array_access", vs4),
            If(
                n == 0,
                _next(c, vs4),
                _next(
                    c,
                    vs4,
                    [
                        ref(v4),
                        i32c(d),
                        const(value),
                        plain(Instr.ArraySet(Instr.array_fill_pack(i))),
                        ref(v4),
                        i32c(d + 1),
                        const(value),
                        i32c(n - 1),
                        plain(i),
                    ],
                ),
            ),
        ),
    )
    n, s_, sa, d, da = Val.i32(v1), Val.i32(v2), v3, Val.i32(v4), v5
    src, dst = arrays[Val.array_addr(sa)], arrays[Val.array_addr(da)]
    get = plain(Instr.ArrayGet(Instr.array_copy_src_pack(i), smt.BoolVal(False)))
    put = plain(Instr.ArraySet(Instr.array_copy_dst_pack(i)))
    cases["ArrayCopy"] = If(
        Or(Val.is_NullRef(sa), Val.is_NullRef(da)),
        trap("null_array_reference", vs5),
        If(
            Or(array_oob(src, s_, n), array_oob(dst, d, n)),
            trap("out_of_bounds_array_access", vs5),
            If(
                n == 0,
                _next(c, vs5),
                If(
                    smt.ULE(d, s_),
                    _next(
                        c,
                        vs5,
                        [ref(da), i32c(d), ref(sa), i32c(s_), get, put]
                        + [
                            ref(da),
                            i32c(d + 1),
                            ref(sa),
                            i32c(s_ + 1),
                            i32c(n - 1),
                            plain(i),
                        ],
                    ),
                    _next(
                        c,
                        vs5,
                        [
                            ref(da),
                            i32c(d + 1),
                            ref(sa),
                            i32c(s_ + 1),
                            i32c(n - 1),
                            plain(i),
                        ]
                        + [ref(da), i32c(d), ref(sa), i32c(s_), get, put],
                    ),
                ),
            ),
        ),
    )
    n, start, d, a = Val.i32(v1), v2, Val.i32(v3), arrays[Val.array_addr(v4)]
    segment = data(Instr.array_init_data(i))
    size = smt.Int2BV(Instr.array_init_size(i), 64)
    bytes_ = MemInst(
        Segment.data(segment),
        smt.BitVecVal(0, 64),
        smt.BitVecVal(0, 64),
        smt.BoolVal(False),
    )
    cases["ArrayInitData"] = If(
        Val.is_NullRef(v4),
        trap("null_array_reference", vs4),
        If(
            array_oob(a, d, n),
            trap("out_of_bounds_array_access", vs4),
            If(
                _oob(
                    _addr(start), smt.ZeroExt(32, n) * size, Segment.data_size(segment)
                ),
                trap("out_of_bounds_memory_access", vs4),
                If(
                    n == 0,
                    _next(c, vs4),
                    _next(
                        c,
                        vs4,
                        [
                            ref(v4),
                            i32c(d),
                            const(
                                load_value(
                                    bytes_, Instr.array_init_load(i), _addr(start)
                                )
                            ),
                            plain(Instr.ArraySet(Instr.array_init_pack(i))),
                            ref(v4),
                            i32c(d + 1),
                            const(_addr_add(start, size)),
                            i32c(n - 1),
                            plain(i),
                        ],
                    ),
                ),
            ),
        ),
    )
    segment = elem(Instr.array_init_elem(i))
    cases["ArrayInitElem"] = If(
        Val.is_NullRef(v4),
        trap("null_array_reference", vs4),
        If(
            array_oob(a, d, n),
            trap("out_of_bounds_array_access", vs4),
            If(
                _oob(_addr(start), smt.ZeroExt(32, n), ElemSegment.elem_size(segment)),
                trap("out_of_bounds_table_access", vs4),
                If(
                    n == 0,
                    _next(c, vs4),
                    _next(
                        c,
                        vs4,
                        [
                            ref(v4),
                            i32c(d),
                            const(ElemSegment.refs(segment)[_addr(start)]),
                            plain(Instr.ArraySet(smt.IntVal(0))),
                            ref(v4),
                            i32c(d + 1),
                            const(_addr_add(start, 1)),
                            i32c(n - 1),
                            plain(i),
                        ],
                    ),
                ),
            ),
        ),
    )

    # Numerics
    cases["Const"] = _next(c, Stack.Push(Instr.const(i), vs))
    cases["Test"] = _outcome(c, test(Instr.test_op(i), v1), vs1)
    cases["Compare"] = _next(c, Stack.Push(compare(Instr.compare_op(i), v2, v1), vs2))
    cases["Unary"] = _outcome(c, unary(Instr.unary_op(i), v1), vs1)
    cases["Binary"] = _outcome(c, binary(Instr.binary_op(i), v2, v1), vs2)
    cases["Convert"] = _outcome(c, convert(Instr.convert_op(i), v1), vs1)

    names = [Instr.constructor(k).name() for k in range(Instr.num_constructors())]
    assert set(names) == set(cases), set(names) ^ set(cases)
    return cases


# One definition per arm: z3 instantiates the whole body of a definition it
# unfolds, so a single `step_plain` holding every arm made each step slow.
_c = smt.Const("c", Config)
_cases = _plain_cases(_c)


def _arm(name: str):
    def builder(c: ExprRef) -> ExprRef:
        return smt.substitute(_cases[name], (_c, c))

    builder.__name__ = f"plain_{name}"
    return definition(Config, c=Config)(builder)


_arms = {name: _arm(name) for name in _cases}


@definition(Config, c=Config)
def step_plain(c):
    """The `Plain` arms, one definition each."""
    i = Admin.instr(Admins.head(Code.admins(Config.code(c))))
    names = list(_arms)
    out = _arms[names[-1]](c)
    for name in reversed(names[:-1]):
        out = If(getattr(Instr, f"is_{name}")(i), _arms[name](c), out)
    return out


def _halted(c: smt.ExprRef) -> smt.BoolRef:
    """No instructions are left, or a trap, exception or break reached the top."""
    es = Code.admins(Config.code(c))
    return Or(Admins.is_End(es), _jumping(Admins.head(es)))


@definition(Config, n=Int, c=Config)
def run(n, c):
    """`n` steps from `c`. Halted configurations step to themselves, so stopping early is the same."""
    return If(Or(n <= 0, _halted(c)), c, run(n - 1, step(c)))


build()
