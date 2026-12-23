"""Prove Java bytecode programs correct using JBMC and Knuckledragger.

Needs ``cbmcpy`` built with JBMC support (see ``philzook58/cbmcpy``).
Lowered Java bytecode produces a standard CBMC ``goto_modelt``, so this module
builds directly on :mod:`kdrag.contrib.cbmc` for reflection and proofs:

1. Load a ``.class`` file, ``.jar`` archive, or ``main_class`` on a classpath
   with :func:`goto_model` (or compile ``.java`` sources first with
   :func:`compile_java`). JBMC lowers ``instanceof``, virtual dispatch,
   ``new`` / array allocations, nondet, and ``try``/``catch`` exceptions to
   ordinary GOTO while preserving ``SET_RETURN_VALUE``.
2. Ask the bundled ``jbmc`` first with :func:`jbmc_properties` on the exact
   same model.
3. Reflect the model with :func:`reflect` into a :class:`Program` whose blocks,
   properties, and :meth:`Program.meets_spec` work with
   :func:`kdrag.contrib.cbmc.proof.prove_invariant`.

More in ``README.md`` next to this file and ``tests/test_jbmc.py``.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import TYPE_CHECKING, Any, cast

from kdrag import smt
from kdrag.contrib.cbmc import (
    OK_EVENT,
    RETURNED_PC,
    STOPPED_EVENT,
    STOPPED_PC,
    Block,
    FrameRef,
    Function,
    Instruction,
    Program,
    StateRef,
    UnsupportedGoto,
    WorldRef,
    failed,
    reflect as cbmc_reflect,
)

if TYPE_CHECKING:
    import cbmcpy as cp

INFLIGHT_EXCEPTION = "java::@inflight_exception"
"""Global symbol holding the active Java exception after ``remove_exceptions``."""

__all__ = [
    "INFLIGHT_EXCEPTION",
    "OK_EVENT",
    "RETURNED_PC",
    "STOPPED_EVENT",
    "STOPPED_PC",
    "Block",
    "FrameRef",
    "Function",
    "Instruction",
    "Program",
    "StateRef",
    "UnsupportedGoto",
    "WorldRef",
    "compile_java",
    "failed",
    "goto_model",
    "inflight_exception",
    "jbmc_properties",
    "java_function_name",
    "no_exception",
    "reflect",
]


def java_function_name(name: str) -> str:
    """Ensure ``name`` has JBMC's ``java::`` prefix (unless it is a CPROVER built-in)."""
    if name.startswith(("java::", "__CPROVER")):
        return name
    return f"java::{name}"


def _cli_function_name(name: str) -> str:
    """JBMC CLI ``--function`` accepts names without the ``java::`` prefix."""
    return name.removeprefix("java::")


def compile_java(
    *sources: str | os.PathLike[str],
    outdir: str | os.PathLike[str],
    release: int | None = None,
    extra_args: Sequence[str] = (),
) -> Path:
    """Compile ``.java`` source files into ``outdir`` with ``javac -g``.

    ``-g`` preserves local variable names and line numbers in the bytecode so
    JBMC and :meth:`Function.pretty` keep the original Java names.
    """
    javac = shutil.which("javac")
    if javac is None:
        raise FileNotFoundError("no javac on PATH")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    cmd = [javac, "-g", "-d", str(out)]
    if release is not None:
        cmd.extend(["--release", str(release)])
    cmd.extend(extra_args)
    cmd.extend(str(src) for src in sources)
    run = subprocess.run(cmd, capture_output=True, text=True)
    if run.returncode != 0:
        detail = run.stderr.strip() or run.stdout.strip() or f"exit {run.returncode}"
        raise RuntimeError(f"javac failed: {detail}")
    return out


def goto_model(
    *files: str | os.PathLike[str],
    function: str | None = None,
    main_class: str | None = None,
    classpath: Sequence[str | os.PathLike[str]] = (),
    options: Mapping[str, Any] | None = None,
    throw_runtime_exceptions: bool = False,
    assert_no_exceptions_thrown: bool = False,
    uncaught_exception_check: bool = True,
    process: bool = True,
    stub_missing: bool = True,
) -> cp.goto_modelt:
    """Load Java bytecode (``.class``, ``.jar``, or ``main_class``) into a GOTO model.

    Uses ``cbmcpy.initialize_java_goto_model``. When ``throw_runtime_exceptions``
    is ``False`` (JBMC's default), implicit JVM checks (null dereference, array
    bounds, divide-by-zero, dynamic casts) are emitted as explicit GOTO
    ``ASSERT`` instructions. Set it to ``True`` to model them as thrown Java
    exceptions lowered into ``java::@inflight_exception``.
    """
    import cbmcpy as cp

    init_java = getattr(cp, "initialize_java_goto_model", None)
    if init_java is None:
        raise RuntimeError(
            "installed cbmcpy does not include JBMC support; upgrade kdrag-cbmc"
        )
    opts: dict[str, Any] = dict(options or {})
    if function is not None:
        opts.setdefault("function", _cli_function_name(function))
    opts.setdefault("throw-runtime-exceptions", throw_runtime_exceptions)
    opts.setdefault("assert-no-exceptions-thrown", assert_no_exceptions_thrown)
    opts.setdefault("uncaught-exception-check", uncaught_exception_check)
    return init_java(
        [str(f) for f in files],
        opts,
        main_class=main_class,
        classpath=[str(p) for p in classpath],
        process=process,
        stub_missing=stub_missing,
    )


def reflect(
    model: cp.goto_modelt,
    *,
    entries: Sequence[str] | None = None,
    namespace: str = "jbmc",
    object_bits: int = 8,
) -> Program:
    """Reflect a lowered Java GOTO model into a Knuckledragger :class:`Program`.

    Entries may be passed with or without the ``java::`` prefix (e.g.
    ``"Demo.add:(II)I"`` or ``"java::Demo.add:(II)I"``).
    """
    resolved: tuple[str, ...] | None = None
    if entries is not None:
        fmap = model.goto_functions.function_map
        resolved_list: list[str] = []
        for entry in entries:
            if entry in fmap:
                resolved_list.append(entry)
            else:
                prefixed = java_function_name(entry)
                resolved_list.append(prefixed if prefixed in fmap else entry)
        resolved = tuple(resolved_list)
    return cbmc_reflect(
        model, entries=resolved, namespace=namespace, object_bits=object_bits
    )


def inflight_exception(program: Program, world: WorldRef) -> smt.ExprRef:
    """The active Java exception pointer (``java::@inflight_exception``) in ``world``."""
    return program.globals[INFLIGHT_EXCEPTION](world)


def no_exception(program: Program, world: WorldRef) -> smt.BoolRef:
    """``world`` has no pending uncaught Java exception (``@inflight_exception == null``)."""
    if INFLIGHT_EXCEPTION not in program.globals:
        return smt.BoolVal(True)
    exc = inflight_exception(program, world)
    assert isinstance(exc, smt.BitVecRef)
    return cast(smt.BoolRef, exc == smt.BitVecVal(0, exc.size()))


def jbmc_properties(
    model: cp.goto_modelt,
    function: str,
    *options: str,
    timeout: float | None = 60,
) -> list[dict]:
    """JBMC's verdict for each property of this exact GOTO model.

    Writes ``model`` to a temporary GOTO binary and invokes ``jbmc --gb``
    (using the ``jbmc`` bundled with ``cbmcpy``, else ``jbmc`` on ``PATH``).
    Returns a list of property result dicts with ``property``, ``description``,
    and ``status`` (``SUCCESS``, ``FAILURE``, ...).
    """
    import cbmcpy as cp

    bundled = getattr(cp, "jbmc_path", None)
    jbmc = bundled if bundled and Path(bundled).exists() else shutil.which("jbmc")
    if jbmc is None:
        raise FileNotFoundError("no jbmc: install cbmcpy with the bundled binary")
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "model.gb")
        cp.write_goto_binary(binary, model)
        run = subprocess.run(
            [
                jbmc,
                "--gb",
                binary,
                "--function",
                _cli_function_name(function),
                "--json-ui",
                *options,
            ],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    messages = json.loads(run.stdout) if run.stdout.strip() else []
    errors = [
        message.get("messageText", "").strip()
        for message in messages
        if message.get("messageType") == "ERROR"
    ]
    if run.returncode not in (0, 10) or errors:
        detail = (
            "; ".join(errors) or run.stderr.strip() or f"exit status {run.returncode}"
        )
        raise RuntimeError(f"jbmc failed: {detail}")
    return [p for message in messages for p in message.get("result", [])]
