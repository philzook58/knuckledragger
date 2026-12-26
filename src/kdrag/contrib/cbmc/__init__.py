"""Prove C programs correct by reflecting CBMC's GOTO into Knuckledragger.

Needs the ``cbmcpy`` bindings (``kdrag-cbmc`` on PyPI, in the ``solvers``
extra). The workflow:

1. Build an instrumented GOTO model with :func:`goto_model`. It adds an
   assertion before each operation CBMC can check for undefined behavior
   (:data:`DEFAULT_CHECKS`), and with ``enforce=`` turns C contracts
   (``__CPROVER_requires``, ``__CPROVER_ensures``, ...) into assumptions
   and assertions.
2. Ask CBMC first: :func:`cbmc_properties` runs the bundled ``cbmc`` on the
   same model. A wrong spec fails in milliseconds.
3. :func:`reflect` the model. Every basic block becomes a definition
   ``step(before, event, after)``; ``Function.pretty`` lists them.
4. State the theorem with :meth:`Program.meets_spec`: no assertion
   fails, and every return satisfies ``ensures``. A proof means exactly
   that, under CBMC's semantics of C: undefined behavior that no check
   covers gets CBMC's meaning instead of being ruled out. See "What a
   proof means" in ``README.md``.
5. Prove it with :func:`kdrag.contrib.cbmc.proof.prove_invariant` from
   an invariant at each PC. :mod:`kdrag.contrib.cbmc.memory` has lemmas
   about memory.

``inc`` fails its assertion for one input, which CBMC finds, but never
when ``x < 100``:

>>> import tempfile, pathlib
>>> import kdrag as kd
>>> from kdrag import smt
>>> from kdrag.contrib.cbmc.proof import PCInvariant, finish_meets_spec, prove_invariant
>>> c = pathlib.Path(tempfile.mkdtemp()) / "inc.c"
>>> _ = c.write_text('unsigned inc(unsigned x) { __CPROVER_assert(x + 1 != 0, "no wrap"); return x + 1; }')
>>> model = goto_model(c, function="inc")
>>> [(r["description"], r["status"]) for r in cbmc_properties(model, "inc")]
[('no wrap', 'FAILURE')]
>>> program = reflect(model, entries=("inc",))
>>> f = program.functions["inc"]
>>> x = smt.BitVec("x", 32)
>>> @kd.Theorem(smt.ForAll([x], program.meets_spec(
...     "inc", x, requires=smt.ULT(x, 100), ensures=lambda r, world: r == x + 1)))
... def inc_ok(l):
...     x = l.fix()  # any input x
...     requires = l.intro()  # with x < 100
...     def at_pc(state):  # what holds at each PC; f.pretty() lists the PCs
...         frame = program.State.frame(state)
...         arg = f.locals["inc::x"](frame) == x
...         done = smt.And(arg, f.return_value(frame) == x + 1)
...         return {f.entry_pc: arg, 16: arg, 18: done, 19: done, RETURNED_PC: done}
...     # The invariants hold in every reachable state, and no step fails. inc
...     # is called directly, so its call stack is empty while it runs.
...     invariant: PCInvariant = prove_invariant(
...         program, program.entry("inc", x), requires,
...         invariants={"inc": at_pc},
...         call_stacks={"inc": lambda call_stack: smt.Length(call_stack) == 0})
...     # So no step fails, and a returned state has the invariant at RETURNED_PC.
...     finish_meets_spec(program, l, invariant, "inc")

More: ``README.md`` next to this file, and the proofs in ``examples/cbmc``.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import TYPE_CHECKING, cast

from kdrag import smt

if TYPE_CHECKING:
    import cbmcpy as cp

    from ._reflect import _Edge

OK_EVENT = 0
"""Event of an ordinary step. A positive event is the ID of the property
whose assertion failed (``Program.properties``)."""
STOPPED_EVENT = -1
"""Event of the step that runs out of object IDs, which stops the run."""

RETURNED_PC = -1
"""PC of a frame whose function has executed ``END_FUNCTION``."""
STOPPED_PC = -2
"""PC of a frame stopped by exhausted object IDs (event ``-1``)."""

# Terms of the reflected sorts. These are plain z3 terms; the names only say
# which sort to expect.
type StateRef = smt.ExprRef  # Program.State: (frame, call_stack, world)
type FrameRef = smt.ExprRef  # Program.Frame: one function's locals and PC
type WorldRef = smt.ExprRef  # Program.World: memory and globals


@dataclass(frozen=True)
class Instruction:
    """A reflected GOTO instruction (``goto_programt::instructiont``)."""

    location_number: int
    type: str
    text: str
    file: str
    line: int | None
    comment: str


class UnsupportedGoto(NotImplementedError):
    """The model uses an operation outside the reflected GOTO fragment."""


@dataclass(frozen=True)
class Block:
    """A basic block and its definition ``step(before, event, after)``.

    ``pc`` is the location number of the first instruction. ``successors``
    are intraprocedural CFG edges; a call's successor is its return site.
    """

    pc: int
    name: str
    instructions: tuple[Instruction, ...]
    step: smt.FuncDeclRef
    successors: tuple[int, ...]
    callee: str | None = None
    _wp: (
        Callable[[StateRef, Callable[[int, StateRef], smt.BoolRef]], smt.BoolRef] | None
    ) = field(default=None, repr=False, compare=False)
    # The transitions out of a state at this block
    _edges: Callable[[StateRef], list[_Edge]] | None = field(
        default=None, repr=False, compare=False
    )


@dataclass(frozen=True, eq=False)
class Function:
    """A reflected ``goto_functiont`` and its frame constructor.

    ``entry_pc`` is the first instruction's PC, unless the function needs
    setting up first (a return value, or parameters whose address is
    taken): then it is an extra block's PC, ``-3`` or below.
    ``blocks`` and ``properties`` fill in as :func:`reflect` defines blocks.
    ``labels`` maps C labels to their GOTO PCs. ``loop_invariants`` maps
    annotated loop-head PCs to predicates on the reflected state.
    """

    name: str
    parameters: tuple[str, ...]
    entry_pc: int
    loop_heads: tuple[int, ...]
    constructor: smt.FuncDeclRef = field(repr=False)
    recognizer: smt.FuncDeclRef = field(repr=False)
    pc: smt.FuncDeclRef = field(repr=False)
    locals: dict[str, smt.FuncDeclRef]
    addresses: dict[str, smt.FuncDeclRef]
    return_value: smt.FuncDeclRef | None
    blocks: dict[int, Block] = field(default_factory=dict)
    properties: dict[int, Instruction] = field(default_factory=dict)
    labels: dict[str, int] = field(default_factory=dict)
    loop_invariants: dict[int, Callable[[StateRef], smt.BoolRef]] = field(
        default_factory=dict, repr=False
    )

    _unchanged_params: tuple[str, ...] = field(default=(), repr=False)
    # The locals with a C integer type, and whether it is signed
    _integers: dict[str, bool] = field(default_factory=dict, repr=False)

    def pretty(
        self,
        *,
        width: int = 80,
        show_goto: bool = False,
        show_equations: bool = True,
        pc: int | None = None,
    ) -> str:
        """Show every block (or the block at ``pc``) with C source and equations."""
        from ._pretty import pretty_function

        return pretty_function(
            self, width=width, show_goto=show_goto, show_equations=show_equations, pc=pc
        )

    def block_at(self, location_number: int) -> Block:
        """The block containing the instruction at ``location_number``."""
        for block in self.blocks.values():
            if any(i.location_number == location_number for i in block.instructions):
                return block
        raise KeyError(location_number)

    def _entry_frame(self, arguments: Sequence[smt.ExprRef]) -> FrameRef:
        """The frame at the entry PC: parameters from ``arguments``, other slots zero."""
        args = dict(zip(self.parameters, arguments))
        values = [
            args.get(name, _zero(slot.range())) for name, slot in self.locals.items()
        ]
        values.extend(
            _zero(self.constructor.domain(i))
            for i in range(len(values) + 1, self.constructor.arity())
        )
        return self.constructor(self.entry_pc, *values)


@dataclass(frozen=True)
class Program:
    """Reflected functions and the transition system they define.

    ``step(before, event, after)`` is the disjunction of every block's step.
    The event is ``OK_EVENT``, ``STOPPED_EVENT``, or a property ID: see
    :func:`failed`.
    """

    functions: dict[str, Function]
    properties: dict[int, Instruction]
    State: smt.DatatypeSortRef
    Frame: smt.DatatypeSortRef
    World: smt.DatatypeSortRef
    zero_world: smt.ExprRef
    globals: dict[str, smt.FuncDeclRef]
    pointer_bits: int
    object_bits: int
    step: smt.FuncDeclRef
    _trace: smt.FuncDeclRef
    reach: smt.FuncDeclRef
    no_fail: smt.FuncDeclRef
    no_stop: smt.FuncDeclRef
    memory_ops: dict[str, smt.FuncDeclRef] = field(default_factory=dict)

    def pointer_object(self, pointer: smt.ExprRef) -> smt.ExprRef:
        """``__CPROVER_POINTER_OBJECT``: the high ``object_bits`` of a pointer."""
        width = self.pointer_bits
        return smt.Extract(width - 1, width - self.object_bits, pointer)

    def pointer_offset(self, pointer: smt.ExprRef) -> smt.ExprRef:
        """``__CPROVER_POINTER_OFFSET``: the remaining low bits of a pointer."""
        return smt.Extract(self.pointer_bits - self.object_bits - 1, 0, pointer)

    def entry(
        self, function: str, *arguments: smt.ExprRef, world: WorldRef | None = None
    ) -> StateRef:
        """Construct a direct entry. Pass the initialized world for a C call.

        ``zero_world`` is the input to ``__CPROVER__start`` or
        ``__CPROVER_initialize``. Direct calls with a supplied world share it.
        """
        fn = self.functions[function]
        if len(arguments) != len(fn.parameters):
            raise TypeError(f"{function} expects {len(fn.parameters)} arguments")
        if world is None:
            world = self.zero_world
        return self.State.mk(
            fn._entry_frame(arguments), smt.Empty(smt.SeqSort(self.Frame)), world
        )

    def returned(self, function: str, state: StateRef) -> smt.BoolRef:
        """The active frame of ``function`` has executed ``END_FUNCTION``."""
        fn = self.functions[function]
        frame = self.State.frame(state)
        return smt.And(fn.recognizer(frame), fn.pc(frame) == RETURNED_PC)

    def meets_spec(
        self,
        function: str,
        *arguments: smt.ExprRef,
        world: WorldRef | None = None,
        requires: smt.BoolRef | bool = True,
        ensures: Callable[[smt.ExprRef | None, WorldRef], smt.BoolRef | bool] = (
            lambda return_value, world: True
        ),
    ) -> smt.BoolRef:
        """A direct call never fails: no check fails, and ``ensures`` holds on return.

        Under ``requires``, no reachable step fails a check, and every
        top-level return satisfies ``ensures(return_value, final_world)``
        (``None`` for void). Like AutoCorres ``validNF``, this is partial
        correctness: it says nothing about calls that never return. Running
        out of object IDs (``2**object_bits - 2`` allocations) stops
        execution at ``STOPPED_PC`` with ``STOPPED_EVENT`` without failing;
        combine with :attr:`no_stop` if the function allocates in a loop and
        you want to rule out capacity truncation. Quantify symbolic inputs
        outside this call.

        For a function checked with CBMC's ``code_contractst`` the C
        contract is already in the program as assumptions and assertions,
        so ``meets_spec(name, *args, world=world)`` states it.
        """
        initial = self.entry(function, *arguments, world=world)
        final = smt.FreshConst(self.State, prefix="final")
        return_value = self.functions[function].return_value
        value = None if return_value is None else return_value(self.State.frame(final))
        returns = smt.And(
            self.reach(initial, final),
            self.returned(function, final),
            smt.Length(self.State.call_stack(final)) == 0,
        )
        return smt.Implies(
            requires,
            smt.And(
                self.no_fail(initial),
                smt.ForAll(
                    [final],
                    smt.Implies(returns, ensures(value, self.State.world(final))),
                ),
            ),
        )


def failed(event: smt.ExprRef) -> smt.BoolRef:
    """The step's event is a failed assertion: a positive property ID."""
    assert isinstance(event, smt.ArithRef)
    return cast(smt.BoolRef, event > 0)  # ty types z3's > as bool


def _zero(sort: smt.SortRef) -> smt.ExprRef:
    """The zero (or false) value of ``sort``, as CBMC zero-initializes."""
    if sort == smt.BoolSort():
        return smt.BoolVal(False)
    if sort == smt.IntSort():
        return smt.IntVal(0)
    if isinstance(sort, smt.BitVecSortRef):
        return smt.BitVecVal(0, sort.size())
    if isinstance(sort, smt.ArraySortRef):
        return smt.K(sort.domain(), _zero(sort.range()))
    raise UnsupportedGoto(f"no initial term for {sort}")


def _resize(value: smt.ExprRef, width: int, signed: bool = False) -> smt.ExprRef:
    """Truncate or extend the bitvector ``value`` to ``width`` bits."""
    assert isinstance(value, smt.BitVecRef)
    extra = width - value.size()
    if extra < 0:
        return smt.Extract(width - 1, 0, value)
    if extra:
        return (smt.SignExt if signed else smt.ZeroExt)(extra, value)
    return value


STANDARD_CHECKS = (
    "bounds-check",
    "pointer-check",
    "div-by-zero-check",
    "signed-overflow-check",
    "undefined-shift-check",
    "pointer-primitive-check",
)
"""The checks ``cbmc`` enables by default (``--no-standard-checks`` turns them off)."""

DEFAULT_CHECKS = (*STANDARD_CHECKS, "pointer-overflow-check")
""":func:`goto_model`'s checks: CBMC's defaults, plus pointer arithmetic overflow.

``conversion-check`` is left out: it also flags casts C defines, such as
signed to unsigned.
"""


def goto_model(
    *sources: str | os.PathLike[str],
    function: str,
    enforce: Iterable[str] = (),
    checks: Iterable[str] = DEFAULT_CHECKS,
) -> cp.goto_modelt:
    """Compile C ``sources`` to GOTO with entry ``function``, ready for :func:`reflect`.

    Each function in ``enforce`` is wrapped to check its C contract
    (``__CPROVER_requires``/``ensures``/``assigns``), as
    ``goto-instrument --enforce-contract`` does. Then ``goto_check_c`` adds
    an assertion for each of ``checks`` (default :data:`DEFAULT_CHECKS`).
    """
    import cbmcpy as cp

    model = cp.initialize_goto_model(
        [str(source) for source in sources], {"function": function}
    )
    enforce = set(enforce)
    if enforce:
        cp.remove_function_pointers(model)
        cp.ensure_one_backedge_per_target(model)
        cp.code_contractst(model, cp.loop_contract_configt()).enforce_contracts(enforce)
    cp.goto_check_c(dict.fromkeys(checks, True), model)
    return model


def reflect(
    model: cp.goto_modelt,
    *,
    entries: tuple[str, ...] | None = None,
    namespace: str = "goto",
    object_bits: int = 8,
) -> Program:
    """Reflect available bodies, or the call graph of ``entries`` and initialization.

    Use the same ``object_bits`` as CBMC. Only little-endian targets are
    supported. Runs CBMC's ``rewrite_rw_ok`` and recomputes the model's
    location numbers, which become PCs.
    """
    import cbmcpy as cp

    from ._reflect import build

    # As cbmc does before symex: give r_ok/w_ok CBMC's meaning.
    cp.rewrite_rw_ok(model)
    model.goto_functions.compute_location_numbers()
    return build(model, entries, namespace, object_bits)


def cbmc_properties(
    model: cp.goto_modelt, function: str, *options: str, timeout: float | None = 60
) -> list[dict]:
    """CBMC's verdict for each property of this exact GOTO model.

    Writes the model (after any instrumentation, such as :func:`goto_model`
    does) and runs ``cbmc`` on it, so CBMC checks the same assertions a
    reflected proof is about; CBMC does not instrument a GOTO binary again.
    It does add its unwinding assertions, which fail for loops ``--unwind``
    does not cover: CBMC's other verdicts are then only bounded. Uses the
    ``cbmc`` bundled with cbmcpy, else the one on ``PATH``. ``options`` are
    extra CBMC arguments, e.g. ``"--unwind", "5"`` for code with loops.
    Returns CBMC's result for each property: a dict with ``property`` (the
    ID CBMC assigns), ``description`` and ``status`` (``SUCCESS``,
    ``FAILURE``, ...). In-process instrumentation leaves reflected
    properties without IDs, so match them by description.
    """
    import cbmcpy as cp

    bundled = getattr(cp, "cbmc_path", None)
    cbmc = bundled if bundled and Path(bundled).exists() else shutil.which("cbmc")
    if cbmc is None:
        raise FileNotFoundError("no cbmc: install cbmcpy with the bundled binary")
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "model.gb")
        cp.write_goto_binary(binary, model)
        run = subprocess.run(
            [cbmc, binary, "--function", function, "--json-ui", *options],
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
        raise RuntimeError(f"cbmc failed: {detail}")
    return [p for message in messages for p in message.get("result", [])]
