"""Compile Knuckledragger terms to Rust source that needs no runtime.

>>> import kdrag as kd
>>> from kdrag import smt
>>> from kdrag.contrib.rust import RustFunction, emit
>>> n, acc = smt.Ints("n acc")
>>> sum_to = smt.Function("sum_to", smt.IntSort(), smt.IntSort(), smt.IntSort())
>>> sum_to = kd.define("sum_to", [n, acc], smt.If(n <= 0, acc, sum_to(n - 1, acc + n)))
>>> print(emit(sum_to, runtime=False))
<BLANKLINE>
pub fn sum_to(mut n: i64, mut acc: i64) -> i64 {
    loop {
        return if (n <= 0) {
            acc
        } else {
            (n, acc) = (sub(n, 1), add(acc, n));
            continue;
        };
    }
}
<BLANKLINE>

`RustFunction` builds a program and runs it, to test the compiler:

>>> RustFunction([n], sum_to(n, 0))(1_000_000)
500000500000
"""

import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

import kdrag.smt as smt
from kdrag.contrib.rust._compile import Program

HERE = Path(__file__).parent
ALLOW = (
    "#![allow(unused, non_camel_case_types, non_snake_case, unreachable_code, unused_parens)]\n"
    "#![forbid(unsafe_code)]\n"
)


class RustTrap(Exception):
    """The program panicked, ran out of stack, or took too long."""


def runtime(heap: str = "rc", std: bool = True) -> str:
    """The support code: ``heap`` names the file with the heap types."""
    text = (HERE / f"{heap}.rs").read_text()
    if std:
        text = "extern crate std;\n" + text.replace(
            "cfg(not(feature_std))", "cfg(any())"
        )
        text = text.replace("cfg(feature_std)", "cfg(all())")
    else:
        text = text.replace("cfg(not(feature_std))", "cfg(all())")
        text = text.replace("cfg(feature_std)", "cfg(any())")
    if heap == "static":
        return (HERE / "common.rs").read_text() + text.removeprefix(
            "extern crate std;\n"
        )
    return (
        "extern crate alloc;\nuse alloc::vec;\n"
        + (HERE / "common.rs").read_text()
        + text
    )


def rustfmt(code: str) -> str:
    """``code`` formatted, if rustfmt is there."""
    if shutil.which("rustfmt") is None:
        return code
    done = subprocess.run(
        ["rustfmt", "--edition", "2021"], input=code, capture_output=True, text=True
    )
    if done.returncode != 0:
        raise SyntaxError(done.stderr[:2000] + "\n" + code[:4000])
    return done.stdout


def emit(
    *functions,
    heap: str = "rc",
    runtime: bool = True,
    std: bool = True,
    dense: int = 16,
) -> str:
    """A Rust module with these defined functions and all they call."""
    program = Program(dense, clone=heap != "static")
    for f in functions:
        if program.function(getattr(f, "decl", f)) is None:
            raise ValueError(f"{f} has no definition")
    code = program.source()
    if runtime:
        head = (
            "mod rt {\n"
            + globals()["runtime"](heap, std)
            + "}\npub use rt::*;\nuse rt::*;\n"
        )
        code = head + code
    return rustfmt(code)


def build(source: str, *flags: str, opt: str = "3") -> Path:
    """The program of ``source``, built with rustc once."""
    key = hashlib.sha256(repr((source, flags, opt)).encode()).hexdigest()[:24]
    folder = Path(tempfile.gettempdir()) / f"kdrag-rust-{key}"
    program = folder / "main"
    if not program.exists():
        folder.mkdir(exist_ok=True)
        (folder / "main.rs").write_text(source)
        command = ["rustc", "--edition", "2021", "-C", f"opt-level={opt}", *flags]
        done = subprocess.run(
            [*command, "-o", str(program) + ".new", "main.rs"],
            cwd=folder,
            capture_output=True,
            text=True,
        )
        if done.returncode != 0:
            raise SyntaxError(done.stderr[:6000] + f"\n{folder}/main.rs")
        Path(str(program) + ".new").rename(program)
    return program


class RustFunction:
    """``params |-> body``, for scalars, as a program that is started for each call."""

    def __init__(
        self,
        params: list[smt.ExprRef],
        body: smt.ExprRef,
        *,
        heap="rc",
        opt="0",
        dense=16,
    ):
        self.params, self.sort = list(params), body.sort()
        program = Program(dense)
        for s in [p.sort() for p in params] + [self.sort]:
            if isinstance(s, (smt.DatatypeSortRef, smt.SeqSortRef, smt.ArraySortRef)):
                raise NotImplementedError(f"{s} values cannot cross the boundary")
        f = program.add("entry", self.params, body)
        code = program.source()
        self.definitions = program.definitions
        args = ", ".join(
            self._parse(i, p.sort(), program) for i, p in enumerate(params)
        )
        self.source = (
            ALLOW + "mod rt {\n" + runtime(heap) + "}\nuse rt::*;\n" + code
            + "fn main() {\n  let a: Vec<String> = std::env::args().skip(1).collect();\n"
            + f"  let run = move || {f.name}({args});\n"
            + "  let run = std::thread::Builder::new().stack_size(1 << 28).spawn(run);\n"
            + "  match run.unwrap().join() { Ok(x) => println!(\"{}\", "
            + self._print(program) + "), Err(_) => std::process::exit(101) }\n}\n"
        )  # fmt: skip
        self.program = build(self.source, opt=opt)

    def _parse(self, i: int, sort: smt.SortRef, program: Program) -> str:
        typ = program.sorts.rust(sort)
        if isinstance(sort, smt.FPSortRef):
            return f"{typ}::from_bits(a[{i}].parse().unwrap())"
        return f"a[{i}].parse::<{typ}>().unwrap()"

    def _print(self, program: Program) -> str:
        return "x.to_bits()" if isinstance(self.sort, smt.FPSortRef) else "x"

    def __call__(self, *args, timeout: float = 60.0):
        import kdrag.contrib.wasm as wasm

        values = []
        for a, p in zip(args, self.params):
            wasm._to_wasm(a, p.sort())  # the same checks
            values.append(_to_rust(a, p.sort()))
        try:
            done = subprocess.run(
                [self.program, *values], capture_output=True, text=True, timeout=timeout
            )
        except subprocess.TimeoutExpired as error:
            raise RustTrap("timeout") from error
        if done.returncode != 0:
            raise RustTrap(done.stderr[:500])
        return _of_rust(done.stdout.strip(), self.sort)


def _to_rust(a, sort: smt.SortRef) -> str:
    import struct

    if isinstance(sort, smt.FPSortRef):
        kinds = ("<f", "<I") if sort.ebits() == 8 else ("<d", "<Q")
        return str(struct.unpack(kinds[1], struct.pack(kinds[0], a))[0])
    if isinstance(sort, smt.CharSortRef):
        return str(ord(a))
    if isinstance(sort, smt.BitVecSortRef):
        return str(a % (1 << sort.size()))
    if sort == smt.BoolSort(sort.ctx):
        return "true" if a else "false"
    return str(a)


def _of_rust(text: str, sort: smt.SortRef):
    import struct

    if isinstance(sort, smt.FPSortRef):
        kinds = ("<f", "<I") if sort.ebits() == 8 else ("<d", "<Q")
        return struct.unpack(kinds[0], struct.pack(kinds[1], int(text)))[0]
    if isinstance(sort, smt.CharSortRef):
        return chr(int(text))
    if isinstance(sort, smt.BitVecSortRef):
        top = 1 << (sort.size() - 1)
        return (int(text) + top) % (2 * top) - top
    if sort == smt.BoolSort(sort.ctx):
        return text == "true"
    return int(text)
