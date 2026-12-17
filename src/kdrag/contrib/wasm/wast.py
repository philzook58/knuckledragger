"""
A runner for spec test scripts, after the reference interpreter's
`script/runner.ml`.

It reads scripts whose modules are binary, as `wasm -d x.wast -o x.bin.wast`
(the reference interpreter) writes them. `assert_invalid`, `assert_malformed`
and `assert_unlinkable` are skipped (there is no validator), and so is
`assert_exhaustion` (stack exhaustion is not modeled).
"""

import re
import struct
from collections import Counter
from dataclasses import dataclass, field
from typing import Any

import kdrag.smt as smt

from .decode import DecodeError, ValType
from .runtime import Instance, Machine, Unfinished, WasmException, WasmTrap
from .syntax import Val, WasmStore


def parse(text: str) -> list[Any]:
    """S-expressions; string literals become `bytes`."""
    token = re.compile(
        r'\s+|;;[^\n]*|\(;.*?;\)|(\()|(\))|"((?:[^"\\]|\\.)*)"|([^\s()";]+)', re.S
    )
    stack: list[list[Any]] = [[]]
    for m in token.finditer(text):
        lpar, rpar, string, atom = m.groups()
        if lpar:
            stack.append([])
        elif rpar:
            done = stack.pop()
            stack[-1].append(done)
        elif string is not None:
            stack[-1].append(_unescape(string))
        elif atom is not None:
            stack[-1].append(atom)
    assert len(stack) == 1, "unbalanced parentheses"
    return stack[0]


def _unescape(s: str) -> bytes:
    out = bytearray()
    i = 0
    while i < len(s):
        c = s[i]
        if c != "\\":
            out += c.encode()
            i += 1
            continue
        e = s[i + 1]
        if e in "nrt\\'\"":
            out += {
                "n": b"\n",
                "r": b"\r",
                "t": b"\t",
                "\\": b"\\",
                "'": b"'",
                '"': b'"',
            }[e]
            i += 2
        elif e == "u":
            j = s.index("}", i)
            out += chr(int(s[i + 3 : j], 16)).encode()
            i = j + 1
        else:
            out.append(int(s[i + 1 : i + 3], 16))
            i += 3
    return bytes(out)


def _int(s: str, bits: int) -> int:
    n = int(s.replace("_", ""), 0)
    return n % (1 << bits)


def _float_bits(s: str, bits: int) -> int | str:
    """IEEE bits of a float literal, or "canonical"/"arithmetic" for NaN patterns."""
    s = s.replace("_", "")
    sign = s.startswith("-")
    body = s.lstrip("+-")
    exp_bits, frac_bits = (8, 23) if bits == 32 else (11, 52)
    top = (1 << exp_bits) - 1
    if body.startswith("nan"):
        if body in ("nan:canonical", "nan:arithmetic"):
            return body[4:]
        payload = int(body[4:], 16) if ":" in body else 1 << (frac_bits - 1)
        return (sign << (bits - 1)) | (top << frac_bits) | payload
    if body == "inf":
        return (sign << (bits - 1)) | (top << frac_bits)
    x = float.fromhex(s) if "0x" in s else float(s)
    fmt = "<f" if bits == 32 else "<d"
    return int.from_bytes(struct.pack(fmt, x), "little")


def _value(e: list) -> smt.ExprRef:
    """An argument constant."""
    op = e[0]
    if op == "i32.const":
        return Val.I32(smt.BitVecVal(_int(e[1], 32), 32))
    if op == "i64.const":
        return Val.I64(smt.BitVecVal(_int(e[1], 64), 64))
    if op in ("f32.const", "f64.const"):
        bits = 32 if op == "f32.const" else 64
        wrap = Val.F32 if bits == 32 else Val.F64
        return wrap(smt.BitVecVal(_float_bits(e[1], bits), bits))
    if op == "ref.null":
        return Val.NullRef
    if op == "ref.extern":
        return Val.ExternRef(Val.HostRef(int(e[1])))
    if op == "ref.host":
        return Val.HostRef(int(e[1]))
    raise NotImplementedError(op)


def _matches(v: smt.ExprRef, e: list) -> bool:
    """`assert_result`."""
    op = e[0]
    if op == "either":
        return any(_matches(v, alt) for alt in e[1:])
    kind = v.decl().name()
    if op in ("i32.const", "i64.const"):
        return kind == op[:3].upper() and v.eq(_value(e))
    if op in ("f32.const", "f64.const"):
        bits = 32 if op == "f32.const" else 64
        if kind != op[:3].upper():
            return False
        got = v.arg(0).as_long()
        want = _float_bits(e[1], bits)
        frac = bits - (9 if bits == 32 else 12)
        quiet = ((1 << (bits - frac - 1)) - 1) << frac | 1 << (
            frac - 1
        )  # exponent and quiet bit
        magnitude = got & ((1 << (bits - 1)) - 1)
        if want == "canonical":
            return magnitude == quiet
        if want == "arithmetic":
            return got & quiet == quiet
        return got == want
    if op == "ref.null":
        return kind == "NullRef"
    if len(e) > 1:
        return v.eq(_value(e))
    accepted = {
        "ref.func": ["FuncRef"],
        "ref.extern": ["ExternRef"],
        "ref.exn": ["ExnRef"],
        "ref.i31": ["I31Ref"],
        "ref.struct": ["StructRef"],
        "ref.array": ["ArrayRef"],
        "ref.eq": ["I31Ref", "StructRef", "ArrayRef"],
        "ref.any": ["I31Ref", "StructRef", "ArrayRef", "HostRef", "ExternRef"],
    }
    return kind in accepted[op]


@dataclass
class Result:
    counts: Counter = field(default_factory=Counter)
    failures: list[str] = field(default_factory=list)


def spectest(m: Machine) -> dict:
    """The `spectest` module of the reference interpreter."""

    def f32(x: float) -> smt.ExprRef:
        return Val.F32(
            smt.BitVecVal(int.from_bytes(struct.pack("<f", x), "little"), 32)
        )

    def f64(x: float) -> smt.ExprRef:
        return Val.F64(
            smt.BitVecVal(int.from_bytes(struct.pack("<d", x), "little"), 64)
        )

    exports = {}
    hosts: list[tuple[str, list[ValType]]] = [
        ("print", []),
        ("print_i32", ["i32"]),
        ("print_i64", ["i64"]),
        ("print_f32", ["f32"]),
        ("print_f64", ["f64"]),
        ("print_i32_f32", ["i32", "f32"]),
        ("print_f64_f64", ["f64", "f64"]),
    ]
    for name, params in hosts:
        exports[name] = ("func", m.add_host_func(params, [], lambda args: []))
    exports["global_i32"] = ("global", m.add_global(Val.I32(smt.BitVecVal(666, 32))))
    exports["global_i64"] = ("global", m.add_global(Val.I64(smt.BitVecVal(666, 64))))
    exports["global_f32"] = ("global", m.add_global(f32(666.6)))
    exports["global_f64"] = ("global", m.add_global(f64(666.6)))
    exports["table"] = ("table", m.add_table(10, 20))
    exports["table64"] = ("table", m.add_table(10, 20, wide=True))
    exports["memory"] = ("memory", m.add_memory(1, 2))
    return exports


def run(text: str, max_steps: int = 200_000) -> Result:
    """Run a script; count passes, failures and skipped commands."""
    m = Machine()
    m.registered["spectest"] = spectest(m)
    result = Result()
    definitions: dict[str | None, bytes] = {}
    instances: dict[str | None, Instance] = {}

    def name_of(cmd: list, k: int) -> str | None:
        return (
            cmd[k]
            if len(cmd) > k and isinstance(cmd[k], str) and cmd[k].startswith("$")
            else None
        )

    def define(cmd: list) -> bytes:
        """The binary of a `(module ...)` form."""
        rest = [
            x
            for x in cmd[1:]
            if x not in ("definition",)
            and not (isinstance(x, str) and x.startswith("$"))
        ]
        if rest[0] != "binary":
            raise NotImplementedError(f"module {rest[0]}")
        return b"".join(rest[1:])

    def instantiate(binary: bytes, name: str | None) -> Instance:
        inst = m.instantiate(binary)
        instances[None] = inst
        if name:
            instances[name] = inst
        return inst

    def module(cmd: list) -> None:
        """`(module definition ...)`, `(module instance ...)` or `(module ...)`."""
        if cmd[1] == "instance":
            names = [x for x in cmd[2:] if isinstance(x, str)]
            if len(names) == 1 and names[0] in definitions:
                names = [None, names[0]]
            instantiate(
                definitions[names[1] if len(names) > 1 else None],
                names[0] if names else None,
            )
        elif cmd[1] == "definition":
            definitions[name_of(cmd, 2)] = definitions[None] = define(cmd)
        else:
            instantiate(define(cmd), name_of(cmd, 1))

    def act(cmd: list) -> list[smt.ExprRef]:
        inst = instances[name_of(cmd, 1)]
        args = cmd[2:] if name_of(cmd, 1) else cmd[1:]
        export = inst.exports[args[0].decode()]
        if cmd[0] == "get":
            return [smt.simplify(WasmStore.globals(m.store)[export[1]])]
        return m.invoke(export[1], [_value(a) for a in args[1:]], max_steps)

    for cmd in parse(text):
        head = cmd[0]
        try:
            if head == "module":
                module(cmd)
            elif head == "register":
                m.register(cmd[1].decode(), instances[name_of(cmd, 2)])
            elif head in ("invoke", "get"):
                act(cmd)
            elif head == "assert_return":
                got = act(cmd[1])
                ok = len(got) == len(cmd) - 2 and all(
                    _matches(v, e) for v, e in zip(got, cmd[2:])
                )
                result.counts["pass" if ok else "fail"] += 1
                if not ok:
                    result.failures.append(f"{_show(cmd)}: got {[str(v) for v in got]}")
            elif head in ("assert_trap", "assert_exception"):
                try:
                    if cmd[1][0] == "module":
                        module(cmd[1])
                    else:
                        act(cmd[1])
                    result.counts["fail"] += 1
                    result.failures.append(f"{_show(cmd)}: no {head[7:]}")
                except WasmTrap as e:
                    expected = cmd[2].decode() if head == "assert_trap" else ""
                    ok = head == "assert_trap" and (
                        str(e).startswith(expected) or expected.startswith(str(e))
                    )
                    result.counts["pass" if ok else "fail"] += 1
                    if not ok:
                        result.failures.append(f"{_show(cmd)}: trapped with {e}")
                except WasmException:
                    ok = head == "assert_exception"
                    result.counts["pass" if ok else "fail"] += 1
                    if not ok:
                        result.failures.append(f"{_show(cmd)}: exception")
            else:
                result.counts[f"skip {head}"] += 1
        except (NotImplementedError, DecodeError, Unfinished) as e:
            result.counts[f"unsupported: {type(e).__name__}"] += 1
            result.failures.append(f"{_show(cmd)}: {type(e).__name__} {e}")
        except Exception as e:  # a bug here, reported per command
            result.counts["error"] += 1
            result.failures.append(f"{_show(cmd)}: {type(e).__name__} {e}")
    return result


def _show(cmd: Any) -> str:
    if isinstance(cmd, bytes):
        return '"' + cmd.decode(errors="replace")[:40] + '"'
    if isinstance(cmd, str):
        return cmd
    return "(" + " ".join(_show(c) for c in cmd[:5]) + ")"
