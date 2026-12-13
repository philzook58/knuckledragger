"""Calling conventions, for stating what a function does as its callers see it.

``subroutine`` is s2n-bignum's ``ensures_subroutine``: the call returns to
its caller with the stack pointer restored and the callee-saved registers
preserved. ``arguments`` is its ``C_ARGUMENTS``.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from kdrag import smt

if TYPE_CHECKING:
    from . import Ensures, Exit, Program, Requires, StateRef


@dataclass(frozen=True)
class ABI:
    """A calling convention: which registers carry what across a call."""

    args: tuple[str, ...]
    ret: str
    sp: str
    callee_saved: tuple[str, ...]
    link: str | None
    """The register holding the return address; ``None`` when it is on the stack."""
    pop: int
    """Bytes the return instruction pops off the stack."""


SYSV_X86_64 = ABI(
    ("RDI", "RSI", "RDX", "RCX", "R8", "R9"),
    "RAX",
    "RSP",
    ("RBX", "RBP", "R12", "R13", "R14", "R15"),
    None,
    8,
)
RISCV = ABI(
    tuple(f"a{i}" for i in range(8)),
    "a0",
    "sp",
    tuple(f"s{i}" for i in range(12)),
    "ra",
    0,
)
ABIS = {
    "x86:LE:64:default": SYSV_X86_64,
    "RISCV:LE:64:default": RISCV,
    "RISCV:LE:32:default": RISCV,
}


def registers(langid: str) -> tuple[str, ...]:
    """The registers a contract mentions, so ``reflect`` gives them fields."""
    abi = ABIS.get(langid)
    if abi is None:
        return ()
    return (*abi.args, abi.ret, abi.sp, *abi.callee_saved, *filter(None, [abi.link]))


def arguments(program: Program, s: StateRef) -> list[smt.ExprRef]:
    """The argument registers in state ``s``, in order."""
    return [program[r](s) for r in ABIS[program.langid].args]


def result(program: Program, s: StateRef) -> smt.ExprRef:
    """The return register in state ``s``."""
    return program[ABIS[program.langid].ret](s)


def return_address(program: Program, s0: StateRef) -> smt.ExprRef:
    """Where the call returns to, as seen at entry."""
    abi = ABIS[program.langid]
    if abi.link is not None:
        return program[abi.link](s0)
    return program.load(s0, program[abi.sp](s0), program.addr_bits // 8)


def contract(
    program: Program,
    entry: str | int,
    requires: Requires,
    ensures: Ensures,
) -> tuple[Requires, Ensures, Exit]:
    """``(requires, ensures, exit)`` of a call, for ``never_fails`` and ``prove_never_fails``.

    The call starts at ``entry``, returns to its caller with the stack
    pointer restored and the callee-saved registers unchanged.
    """
    abi = ABIS[program.langid]
    sp = program[abi.sp]
    saved = [program[r] for r in abi.callee_saved if r in program.registers]

    def called(s0: StateRef) -> smt.BoolRef:
        aligned = [] if abi.link is None else [program[abi.link](s0) & 1 == 0]
        return smt.And(program.pc(s0) == program.address(entry), *aligned, requires(s0))

    def returned(s0: StateRef, t: StateRef) -> smt.BoolRef:
        return smt.And(
            sp(t) == sp(s0) + abi.pop,
            *(r(t) == r(s0) for r in saved),
            ensures(s0, t),
        )

    return called, returned, lambda s0: return_address(program, s0)


def subroutine(
    program: Program,
    entry: str | int,
    requires: Requires,
    ensures: Ensures,
) -> smt.QuantifierRef:
    """A call to ``entry`` under ``requires(s0)`` returns, with ``ensures(s0, t)``.

    It returns to its caller with the stack pointer restored and the
    callee-saved registers unchanged. It is ``never_fails``: partial
    correctness, and no fault on the way.
    """
    return program.never_fails(*contract(program, entry, requires, ensures))
