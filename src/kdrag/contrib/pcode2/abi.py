"""Calling conventions, for stating what a function does as its callers see it.

``subroutine`` is s2n-bignum's ``ensures_subroutine``: the call returns to
its caller with the stack pointer restored and the callee-saved registers
preserved. ``arguments`` is its ``C_ARGUMENTS``.
"""

from collections.abc import Callable
from dataclasses import dataclass

from kdrag import smt


@dataclass(frozen=True)
class ABI:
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


def arguments(p, s: smt.ExprRef) -> list[smt.ExprRef]:
    """The argument registers in state ``s``, in order."""
    return [p[r](s) for r in ABIS[p.langid].args]


def result(p, s: smt.ExprRef) -> smt.ExprRef:
    """The return register in state ``s``."""
    return p[ABIS[p.langid].ret](s)


def return_address(p, s0: smt.ExprRef) -> smt.ExprRef:
    """Where the call returns to, as seen at entry."""
    abi = ABIS[p.langid]
    if abi.link is not None:
        return p[abi.link](s0)
    return p.load(s0, p[abi.sp](s0), p.addr_bits // 8)


def contract(
    p,
    entry: str | int,
    requires: Callable[[smt.ExprRef], smt.BoolRef],
    ensures: Callable[[smt.ExprRef, smt.ExprRef], smt.BoolRef],
):
    """``(requires, ensures, exit)`` of a call, for ``valid_nf`` and ``prove_valid_nf``.

    The call starts at ``entry``, returns to its caller with the stack
    pointer restored and the callee-saved registers unchanged.
    """
    abi = ABIS[p.langid]
    sp = p[abi.sp]
    saved = [p[r] for r in abi.callee_saved if r in p.registers]

    def called(s0):
        aligned = [] if abi.link is None else [p[abi.link](s0) & 1 == 0]
        return smt.And(p.pc(s0) == p.address(entry), *aligned, requires(s0))

    def returned(s0, t):
        return smt.And(
            sp(t) == sp(s0) + abi.pop,
            *(r(t) == r(s0) for r in saved),
            ensures(s0, t),
        )

    return called, returned, lambda s0: return_address(p, s0)


def subroutine(
    p,
    entry: str | int,
    requires: Callable[[smt.ExprRef], smt.BoolRef],
    ensures: Callable[[smt.ExprRef, smt.ExprRef], smt.BoolRef],
) -> smt.QuantifierRef:
    """A call to ``entry`` under ``requires(s0)`` returns, with ``ensures(s0, t)``.

    It returns to its caller with the stack pointer restored and the
    callee-saved registers unchanged. It is ``valid_nf``: partial
    correctness, and no fault on the way.
    """
    return p.valid_nf(*contract(p, entry, requires, ensures))
