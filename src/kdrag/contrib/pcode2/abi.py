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
    args=("RDI", "RSI", "RDX", "RCX", "R8", "R9"),
    ret="RAX",
    sp="RSP",
    callee_saved=("RBX", "RBP", "R12", "R13", "R14", "R15"),
    link=None,
    pop=8,
)
RISCV = ABI(
    args=tuple(f"a{i}" for i in range(8)),
    ret="a0",
    sp="sp",
    callee_saved=tuple(f"s{i}" for i in range(12)),
    link="ra",
    pop=0,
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


def contract(
    program: Program,
    entry: str | int,
    requires: Requires,
    ensures: Ensures,
) -> tuple[Requires, Ensures, Exit]:
    """``(requires, ensures, exit)`` of a call, for ``meets_spec`` and ``prove_meets_spec``.

    The call starts at ``entry``, returns to its caller with the stack
    pointer restored and the callee-saved registers unchanged.
    """
    abi = ABIS[program.langid]
    sp = program[abi.sp]
    saved = [program[r] for r in abi.callee_saved]  # reflect gives them fields

    def called(s0: StateRef) -> smt.BoolRef:
        aligned = [] if abi.link is None else [program[abi.link](s0) & 1 == 0]
        return smt.And(program.pc(s0) == program.address(entry), *aligned, requires(s0))

    def returned(s0: StateRef, t: StateRef) -> smt.BoolRef:
        return smt.And(
            sp(t) == sp(s0) + abi.pop,
            *(r(t) == r(s0) for r in saved),
            ensures(s0, t),
        )

    def return_address(s0: StateRef) -> smt.ExprRef:
        if abi.link is not None:
            return program[abi.link](s0)
        return program.load(s0, sp(s0), program.addr_bits // 8)

    return called, returned, return_address


def subroutine(
    program: Program,
    entry: str | int,
    requires: Requires,
    ensures: Ensures,
) -> smt.QuantifierRef:
    """A call to ``entry`` under ``requires(s0)`` returns, with ``ensures(s0, t)``.

    It returns to its caller with the stack pointer restored and the
    callee-saved registers unchanged. It is ``meets_spec``: partial
    correctness, and no fault on the way.
    """
    return program.meets_spec(*contract(program, entry, requires, ensures))
