"""
Wasm abstract syntax and runtime structures as z3 datatypes.

A port of the reference interpreter's `syntax/ast.ml` and the runtime records
of `exec/eval.ml` (WebAssembly/spec, Apache-2.0). Instruction names follow its
`Mnemonics` module (`i32_add`, `i64_load8_s`).

Type-directed details that `eval.ml` looks up at run time are resolved by the
decoder instead: block arities, the argument count of a tag, the packing of
struct and array fields, default values, and canonical type ids.

>>> Instr.Binary(BinOp.i32_add)
Binary(i32_add)
"""

import kdrag as kd
import kdrag.smt as smt

BV8 = smt.BitVecSort(8)
BV31 = smt.BitVecSort(31)
BV32 = smt.BitVecSort(32)
BV64 = smt.BitVecSort(64)
BV128 = smt.BitVecSort(128)
Int = smt.IntSort()
Bool = smt.BoolSort()


def _ops(types: str, ops: str) -> list[str]:
    """The mnemonics `t_op` for each type `t` and operator `op`."""
    return [f"{t}_{op}" for t in types.split() for op in ops.split()]


TestOp = kd.Enum("TestOp", _ops("i32 i64", "eqz"))
RelOp = kd.Enum(
    "RelOp",
    _ops("i32 i64", "eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u")
    + _ops("f32 f64", "eq ne lt gt le ge"),
)
UnOp = kd.Enum(
    "UnOp",
    _ops("i32", "clz ctz popcnt extend8_s extend16_s")
    + _ops("i64", "clz ctz popcnt extend8_s extend16_s extend32_s")
    + _ops("f32 f64", "abs neg ceil floor trunc nearest sqrt"),
)
BinOp = kd.Enum(
    "BinOp",
    _ops(
        "i32 i64",
        "add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u rotl rotr",
    )
    + _ops("f32 f64", "add sub mul div min max copysign"),
)
CvtOp = kd.Enum(
    "CvtOp",
    "i32_wrap_i64 i64_extend_i32_s i64_extend_i32_u"
    " i32_trunc_f32_s i32_trunc_f32_u i32_trunc_f64_s i32_trunc_f64_u"
    " i64_trunc_f32_s i64_trunc_f32_u i64_trunc_f64_s i64_trunc_f64_u"
    " i32_trunc_sat_f32_s i32_trunc_sat_f32_u i32_trunc_sat_f64_s i32_trunc_sat_f64_u"
    " i64_trunc_sat_f32_s i64_trunc_sat_f32_u i64_trunc_sat_f64_s i64_trunc_sat_f64_u"
    " f32_convert_i32_s f32_convert_i32_u f32_convert_i64_s f32_convert_i64_u"
    " f64_convert_i32_s f64_convert_i32_u f64_convert_i64_s f64_convert_i64_u"
    " f32_demote_f64 f64_promote_f32"
    " i32_reinterpret_f32 i64_reinterpret_f64 f32_reinterpret_i32 f64_reinterpret_i64",
)
LoadOp = kd.Enum(
    "LoadOp",
    "i32_load i64_load f32_load f64_load"
    " i32_load8_s i32_load8_u i32_load16_s i32_load16_u"
    " i64_load8_s i64_load8_u i64_load16_s i64_load16_u i64_load32_s i64_load32_u",
)
StoreOp = kd.Enum(
    "StoreOp",
    "i32_store i64_store f32_store f64_store"
    " i32_store8 i32_store16 i64_store8 i64_store16 i64_store32",
)
Trap = kd.Enum(
    "Trap",
    "unreachable integer_divide_by_zero integer_overflow invalid_conversion_to_integer"
    " out_of_bounds_memory_access out_of_bounds_table_access"
    " undefined_element uninitialized_element indirect_call_type_mismatch"
    " null_function_reference null_exception_reference null_reference"
    " null_structure_reference null_array_reference null_i31_reference"
    " out_of_bounds_array_access cast_failure",
)
"""Trap reasons. `str(Trap.x)` with `_` for spaces is the reference interpreter's message."""

HeapType = kd.Inductive("HeapType")
for (
    _name
) in "Any Eq I31 Struct Array None Func NoFunc Exn NoExn Extern NoExtern".split():
    HeapType.declare(f"{_name}HT")
HeapType.declare("DefHT", ("deftype", Int))  # a canonical type id
HeapType = HeapType.create()
RefType = kd.Struct("RefType", ("nullable", Bool), ("heap", HeapType))

# Values, stacks, instructions and catch clauses are mutually recursive.
_val = smt.Datatype("Val")
_stack = smt.Datatype("Stack")
_instr = smt.Datatype("Instr")
_instrs = smt.Datatype("Instrs")
_catch = smt.Datatype("Catch")
_catches = smt.Datatype("Catches")

_val.declare("I32", ("i32", BV32))
_val.declare("I64", ("i64", BV64))
_val.declare("F32", ("f32", BV32))  # IEEE bits; NaN payloads are observable
_val.declare("F64", ("f64", BV64))
_val.declare("V128", ("v128", BV128))
_val.declare("NullRef")
_val.declare("FuncRef", ("func_addr", Int))
_val.declare("I31Ref", ("i31", BV31))
_val.declare("StructRef", ("struct_addr", Int))
_val.declare("ArrayRef", ("array_addr", Int))
_val.declare("ExnRef", ("exn_tag", Int), ("exn_payload", _stack))
_val.declare("HostRef", ("host_id", Int))
_val.declare("ExternRef", ("extern_ref", _val))

_stack.declare("Nil")
_stack.declare("Push", ("top", _val), ("rest", _stack))

_instrs.declare("Done")
_instrs.declare("Seq", ("first", _instr), ("then", _instrs))

_catches.declare("NoCatch")
_catches.declare("Catches", ("catch", _catch), ("more", _catches))
_catch.declare("Catch", ("catch_tag", Int), ("catch_label", Int))
_catch.declare("CatchRef", ("catch_ref_tag", Int), ("catch_ref_label", Int))
_catch.declare("CatchAll", ("catch_all_label", Int))
_catch.declare("CatchAllRef", ("catch_all_ref_label", Int))

_declare = _instr.declare
_declare("Unreachable")
_declare("Nop")
_declare("Drop")
_declare("Select")
_declare(
    "Block", ("block_params", Int), ("block_results", Int), ("block_body", _instrs)
)
_declare("Loop", ("loop_params", Int), ("loop_results", Int), ("loop_body", _instrs))
_declare(
    "If",
    ("if_params", Int),
    ("if_results", Int),
    ("then_body", _instrs),
    ("else_body", _instrs),
)
_declare("Br", ("br_label", Int))
_declare("BrIf", ("br_if_label", Int))
_declare("BrTable", ("br_table_labels", smt.SeqSort(Int)), ("br_table_default", Int))
_declare("BrOnNull", ("br_on_null_label", Int))
_declare("BrOnNonNull", ("br_on_non_null_label", Int))
_declare("BrOnCast", ("br_on_cast_label", Int), ("br_on_cast_type", RefType))
_declare(
    "BrOnCastFail", ("br_on_cast_fail_label", Int), ("br_on_cast_fail_type", RefType)
)
_declare("Return")
_declare("Call", ("call_func", Int))
_declare("CallRef")
_declare("CallIndirect", ("call_indirect_table", Int), ("call_indirect_type", Int))
_declare("ReturnCall", ("return_call_func", Int))
_declare("ReturnCallRef")
_declare(
    "ReturnCallIndirect",
    ("return_call_indirect_table", Int),
    ("return_call_indirect_type", Int),
)
_declare("Throw", ("throw_tag", Int), ("throw_arity", Int))
_declare("ThrowRef")
_declare(
    "TryTable",
    ("try_params", Int),
    ("try_results", Int),
    ("try_catches", _catches),
    ("try_body", _instrs),
)
_declare("LocalGet", ("local_get", Int))
_declare("LocalSet", ("local_set", Int))
_declare("LocalTee", ("local_tee", Int))
_declare("GlobalGet", ("global_get", Int))
_declare("GlobalSet", ("global_set", Int))
_declare("TableGet", ("table_get", Int))
_declare("TableSet", ("table_set", Int))
_declare("TableSize", ("table_size", Int))
_declare("TableGrow", ("table_grow", Int))
_declare("TableFill", ("table_fill", Int))
_declare("TableCopy", ("table_copy_dst", Int), ("table_copy_src", Int))
_declare("TableInit", ("table_init_table", Int), ("table_init_elem", Int))
_declare("ElemDrop", ("elem_drop", Int))
_declare("Load", ("load_mem", Int), ("load_op", LoadOp), ("load_offset", BV64))
_declare("Store", ("store_mem", Int), ("store_op", StoreOp), ("store_offset", BV64))
_declare("MemorySize", ("memory_size", Int))
_declare("MemoryGrow", ("memory_grow", Int))
_declare("MemoryFill", ("memory_fill", Int))
_declare("MemoryCopy", ("memory_copy_dst", Int), ("memory_copy_src", Int))
_declare("MemoryInit", ("memory_init_mem", Int), ("memory_init_data", Int))
_declare("DataDrop", ("data_drop", Int))
_declare("RefNull")
_declare("RefFunc", ("ref_func", Int))
_declare("RefIsNull")
_declare("RefAsNonNull")
_declare("RefTest", ("ref_test_type", RefType))
_declare("RefCast", ("ref_cast_type", RefType))
_declare("RefEq")
_declare("RefI31")
_declare("I31Get", ("i31_signed", Bool))
_declare("AnyConvertExtern")
_declare("ExternConvertAny")
# Aggregates. Types stay module-relative; a field's storage is given by its
# packing (0, or 8 or 16 bits) and, for data segments, by the load and its size.
_declare("StructNew", ("struct_new_type", Int), ("struct_new_packs", smt.SeqSort(Int)))
_declare("StructNewDefault", ("struct_default_type", Int), ("struct_defaults", _stack))
_declare(
    "StructGet",
    ("struct_get_pack", Int),
    ("struct_get_field", Int),
    ("struct_get_signed", Bool),
)
_declare("StructSet", ("struct_set_pack", Int), ("struct_set_field", Int))
_declare("ArrayNew", ("array_new_type", Int), ("array_new_pack", Int))
_declare("ArrayNewDefault", ("array_default_type", Int), ("array_default", _val))
_declare(
    "ArrayNewFixed",
    ("array_fixed_type", Int),
    ("array_fixed_pack", Int),
    ("array_fixed_count", Int),
)
_declare(
    "ArrayNewData",
    ("array_data_type", Int),
    ("array_data_load", LoadOp),
    ("array_data_size", Int),
    ("array_data_seg", Int),
)
_declare("ArrayNewElem", ("array_elem_type", Int), ("array_elem_seg", Int))
_declare("ArrayGet", ("array_get_pack", Int), ("array_get_signed", Bool))
_declare("ArraySet", ("array_set_pack", Int))
_declare("ArrayLen")
_declare("ArrayFill", ("array_fill_pack", Int))
_declare("ArrayCopy", ("array_copy_dst_pack", Int), ("array_copy_src_pack", Int))
_declare(
    "ArrayInitData",
    ("array_init_pack", Int),
    ("array_init_load", LoadOp),
    ("array_init_size", Int),
    ("array_init_data", Int),
)
_declare("ArrayInitElem", ("array_init_elem", Int))
_declare("Const", ("const", _val))
_declare("Test", ("test_op", TestOp))
_declare("Compare", ("compare_op", RelOp))
_declare("Unary", ("unary_op", UnOp))
_declare("Binary", ("binary_op", BinOp))
_declare("Convert", ("convert_op", CvtOp))

Val, Stack, Instr, Instrs, Catch, Catches = smt.CreateDatatypes(
    _val, _stack, _instr, _instrs, _catch, _catches
)

Outcome = kd.Inductive("Outcome")
Outcome.declare("Value", ("value", Val))
Outcome.declare("Trapped", ("trapped", Trap))
Outcome = Outcome.create()
"""The result of an operator that may trap."""

Frame = kd.Struct("Frame", ("module", Int), ("locals", smt.ArraySort(Int, Val)))
"""An activation: the module instance address and the locals."""

# Administrative instructions and code, as in eval.ml.
_admin = smt.Datatype("Admin")
_admins = smt.Datatype("Admins")
_code = smt.Datatype("Code")
_admin.declare("Plain", ("instr", Instr))
_admin.declare("Invoke", ("invoke_func", Int))
_admin.declare("Breaking", ("break_depth", Int), ("break_values", Stack))
_admin.declare("Returning", ("return_values", Stack))
_admin.declare("ReturningInvoke", ("tail_values", Stack), ("tail_func", Int))
_admin.declare("Throwing", ("throw_tag_addr", Int), ("throw_values", Stack))
_admin.declare("Trapping", ("trap", Trap))
_admin.declare("CallingHost", ("host_func", Int), ("host_args", Stack))
_admin.declare(
    "Label", ("label_arity", Int), ("label_cont", Instrs), ("label_code", _code)
)
_admin.declare(
    "Activation",
    ("frame_arity", Int),
    ("activation_frame", Frame),
    ("frame_code", _code),
)
_admin.declare(
    "Handler",
    ("handler_arity", Int),
    ("handler_catches", Catches),
    ("handler_code", _code),
)
_admins.declare("End")
_admins.declare("Then", ("head", _admin), ("tail", _admins))
_code.declare("Code", ("values", Stack), ("admins", _admins))
Admin, Admins, Code = smt.CreateDatatypes(_admin, _admins, _code)

ModuleInst = kd.Struct(
    "ModuleInst",
    ("type_ids", smt.ArraySort(Int, Int)),  # canonical type ids
    ("func_addrs", smt.ArraySort(Int, Int)),
    ("table_addrs", smt.ArraySort(Int, Int)),
    ("mem_addrs", smt.ArraySort(Int, Int)),
    ("global_addrs", smt.ArraySort(Int, Int)),
    ("tag_addrs", smt.ArraySort(Int, Int)),
    ("elem_addrs", smt.ArraySort(Int, Int)),
    ("data_addrs", smt.ArraySort(Int, Int)),
)
"""Index spaces of a module instance, mapping indices to store addresses."""

FuncInst = kd.Inductive("FuncInst")
FuncInst.declare(
    "Func",
    ("func_type", Int),
    ("func_params", Int),
    ("func_results", Int),
    ("func_module", Int),
    ("func_locals", Stack),  # default values of the declared locals
    ("func_body", Instrs),
)
FuncInst.declare(
    "HostFunc",
    ("host_type", Int),
    ("host_params", Int),
    ("host_results", Int),
    ("host_index", Int),
)
FuncInst = FuncInst.create()

TableInst = kd.Struct(
    "TableInst",
    ("elements", smt.ArraySort(BV64, Val)),
    ("size", BV64),
    ("max", BV64),  # the declared maximum, or the largest valid size
    ("table64", Bool),
)
MemInst = kd.Struct(
    "MemInst",
    ("bytes", smt.ArraySort(BV64, BV8)),
    ("pages", BV64),
    ("max_pages", BV64),  # the declared maximum, or the largest valid size
    ("memory64", Bool),
)
Segment = kd.Struct("Segment", ("data", smt.ArraySort(BV64, BV8)), ("data_size", BV64))
"""A data segment; dropping it sets its size to 0."""
ElemSegment = kd.Struct(
    "ElemSegment", ("refs", smt.ArraySort(BV64, Val)), ("elem_size", BV64)
)
StructInst = kd.Struct(
    "StructInst", ("struct_type", Int), ("fields", smt.ArraySort(Int, Val))
)
ArrayInst = kd.Struct(
    "ArrayInst",
    ("array_type", Int),
    ("array_size", BV32),
    ("slots", smt.ArraySort(BV32, Val)),
)

WasmStore = kd.Struct(
    "WasmStore",
    ("modules", smt.ArraySort(Int, ModuleInst)),
    ("funcs", smt.ArraySort(Int, FuncInst)),
    ("tables", smt.ArraySort(Int, TableInst)),
    ("mems", smt.ArraySort(Int, MemInst)),
    ("globals", smt.ArraySort(Int, Val)),
    ("tags", smt.ArraySort(Int, Int)),  # canonical type id of each tag
    ("elems", smt.ArraySort(Int, ElemSegment)),
    ("datas", smt.ArraySort(Int, Segment)),
    ("structs", smt.ArraySort(Int, StructInst)),
    ("arrays", smt.ArraySort(Int, ArrayInst)),
    ("next_struct", Int),
    ("next_array", Int),
    ("subtype", smt.ArraySort(Int, Int, Bool)),  # matching of canonical type ids
)

Config = kd.Struct("Config", ("store", WasmStore), ("frame", Frame), ("code", Code))
"""A configuration: the store, the current frame, and the code."""


def instrs(*xs: smt.ExprRef) -> smt.DatatypeRef:
    """An instruction list."""
    out = Instrs.Done
    for x in reversed(xs):
        out = Instrs.Seq(x, out)
    return out


def stack(*vs: smt.ExprRef) -> smt.DatatypeRef:
    """A value stack, top first."""
    out = Stack.Nil
    for v in reversed(vs):
        out = Stack.Push(v, out)
    return out


def admins(*xs: smt.ExprRef) -> smt.DatatypeRef:
    """An administrative instruction list."""
    out = Admins.End
    for x in reversed(xs):
        out = Admins.Then(x, out)
    return out


def i32(n: int | smt.ExprRef) -> smt.DatatypeRef:
    """An i32 value."""
    return Val.I32(smt.BitVecVal(n, 32) if isinstance(n, int) else n)


def i64(n: int | smt.ExprRef) -> smt.DatatypeRef:
    """An i64 value."""
    return Val.I64(smt.BitVecVal(n, 64) if isinstance(n, int) else n)
