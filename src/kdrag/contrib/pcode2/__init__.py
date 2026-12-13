"""Reflect SLEIGH p-code of machine code into ordinary Knuckledragger definitions.

``reflect`` lifts every instruction reachable from ``entries`` with pypcode
and defines, for a program named ``name``:

- ``State``: one bit-vector field per SLEIGH register the code touches, a
  whole register each (``EAX`` is a slice of the ``RAX`` field), and ``mem``,
  a byte array. The program counter register's field is the PC.
- ``name.insn_<addr>(s)``: the state after the instruction at ``addr``.
  ``name.fault_<addr>(s)``: p-code is undefined there (division by zero, or
  a ``CALLOTHER`` user-defined op such as ``syscall``).
- ``name.block_<addr>(s)``: the instructions of a basic block, composed.
- ``name.next(s)``: the state after the block at ``s``'s PC. A state halts
  when its PC is not at a block, or the block faults; then ``next(s) = s``.
  ``run(n, s)`` takes ``n`` steps.

``Program.valid_nf`` states partial correctness without failure.
``kdrag.contrib.pcode2.proof`` proves it from facts at each block.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field

from typing import cast


import kdrag as kd
from kdrag import smt
from kdrag.printers.pretty import pretty_expr

from . import memory


class UnsupportedPcode(NotImplementedError):
    """The code uses a p-code feature outside the reflected fragment."""


@dataclass(frozen=True)
class Instruction:
    """One machine instruction, its raw p-code, and its definitions."""

    address: int
    length: int
    text: str
    pcode: tuple[str, ...]
    exec: smt.FuncDeclRef
    fault: smt.FuncDeclRef | None
    targets: tuple[int, ...]
    """Constant branch and call targets."""
    falls_through: bool
    indirect: bool
    """May jump to a computed address (``RETURN``, ``BRANCHIND``, ``CALLIND``)."""
    call: bool
    userops: tuple[str, ...]
    """``CALLOTHER`` ops. They have no p-code semantics, so they fault."""
    writes: frozenset[str]
    """The fields it may change, including ``mem``."""

    @property
    def next(self) -> int:
        return self.address + self.length


@dataclass(frozen=True)
class Block:
    """A basic block. ``exec`` composes its instructions; ``fault`` is any of theirs."""

    address: int
    instructions: tuple[Instruction, ...]
    exec: smt.FuncDeclRef
    fault: smt.FuncDeclRef | None

    @property
    def successors(self) -> tuple[int, ...]:
        """Constant addresses the block can continue at."""
        last = self.instructions[-1]
        return last.targets + ((last.next,) if last.falls_through else ())

    @property
    def indirect(self) -> bool:
        """The block can also continue at a computed address."""
        return self.instructions[-1].indirect


@dataclass(frozen=True)
class Program:
    """Reflected instructions, blocks, and the transition system they define."""

    name: str
    langid: str
    State: smt.DatatypeSortRef
    registers: dict[str, smt.FuncDeclRef]
    """Field accessors by SLEIGH register name, including the PC."""
    pc: smt.FuncDeclRef
    mem: smt.FuncDeclRef
    addr_bits: int
    little_endian: bool
    instructions: dict[int, Instruction]
    blocks: dict[int, Block]
    next: smt.FuncDeclRef
    run: smt.FuncDeclRef
    """``run(n, s)``: ``next`` applied ``n`` times."""
    halted: smt.FuncDeclRef
    in_code: smt.FuncDeclRef
    """``in_code(addr)``: ``addr`` is the address of a reflected block."""
    symbols: dict[str, int] = field(default_factory=dict)
    """Labels from the binary, for ``address``."""

    def __getitem__(self, register: str) -> smt.FuncDeclRef:
        return self.registers[register]

    def untouched(self, s0: smt.ExprRef, s: smt.ExprRef) -> smt.BoolRef:
        """The fields no reflected instruction writes are as in ``s0``."""
        written = set().union(*(i.writes for i in self.instructions.values()))
        fields = {**self.registers, "mem": self.mem}
        return smt.And(*(f(s) == f(s0) for n, f in fields.items() if n not in written))

    def address(self, label: str | int) -> int:
        """The address of a label, such as ``".loop"``. Integers pass through."""
        if isinstance(label, int):
            return label
        if label not in self.symbols:
            raise KeyError(f"no label {label!r} in {self.name}")
        return self.symbols[label]

    def at_block(self, addr: smt.ExprRef) -> smt.BoolRef:
        """``addr`` is the address of a reflected block."""
        return smt.Or(*(addr == a for a in self.blocks))

    def load(self, s: smt.ExprRef, addr: smt.BitVecRef, nbytes: int) -> smt.ExprRef:
        """Read ``nbytes`` of memory in state ``s``, in the program's byte order."""
        return memory.read(self.mem(s), addr, nbytes, self.little_endian)

    def unchanged(
        self, s: smt.ExprRef, t: smt.ExprRef, may_change: Iterable[str] = ()
    ) -> smt.BoolRef:
        """Every register outside ``may_change``, other than the PC, is equal in ``s`` and ``t``.

        The frame part of s2n-bignum's ``MAYCHANGE``. Memory is stated separately.
        """
        skip = set(may_change) | {self.pc.name()}
        unknown = skip - set(self.registers)
        if unknown:
            raise KeyError(f"not a field of {self.State}: {sorted(unknown)}")
        return smt.And(
            *(f(t) == f(s) for n, f in self.registers.items() if n not in skip)
        )

    def valid_nf(
        self,
        requires: Callable[[smt.ExprRef], smt.BoolRef],
        ensures: Callable[[smt.ExprRef, smt.ExprRef], smt.BoolRef],
        exit: Callable[[smt.ExprRef], smt.ExprRef],
    ) -> smt.QuantifierRef:
        """Partial correctness without failure (AutoCorres ``validNF``).

        For every initial state ``s0`` with ``requires(s0)`` and an ``exit(s0)``
        outside the reflected blocks, every halted state ``run(n, s0)`` is at
        ``exit(s0)`` and satisfies ``ensures(s0, run(n, s0))``. Faults, and
        jumps to code that was not reflected, halt at another PC, so they
        violate it.
        """
        s0, t = smt.Consts("s0 t", self.State)
        n = smt.Int("n")
        return smt.ForAll(
            [s0],
            smt.Implies(
                smt.And(requires(s0), smt.Not(self.in_code(exit(s0)))),
                smt.ForAll(
                    [n, t],
                    t == self.run(n, s0),
                    self.halted(t),
                    smt.And(self.pc(t) == exit(s0), ensures(s0, t)),
                ),
            ),
        )

    def state(self, **fields) -> smt.ExprRef:
        """A state with the given field values. Other fields default to zero."""
        values = []
        for i in range(self.State.constructor(0).arity()):
            acc = self.State.accessor(0, i)
            v = fields.pop(acc.name(), None)
            sort = acc.range()
            if v is None:
                v = _zero(sort)
            elif isinstance(v, int):
                v = smt.BitVecVal(v, sort.size())
            elif isinstance(v, (bytes, dict)):
                v = _memory(v, sort)
            values.append(v)
        if fields:
            raise KeyError(f"not a field of {self.State}: {sorted(fields)}")
        return self.State.constructor(0)(*values)

    def execute(self, s: smt.ExprRef, fuel: int = 1000) -> smt.ExprRef:
        """Execute a concrete state by unfolding definitions until it halts.

        Raises ``RuntimeError`` if ``fuel`` blocks are not enough.
        """
        for _ in range(fuel):
            pc = smt.simplify(self.pc(s))
            if not smt.is_bv_value(pc):
                raise ValueError(f"PC is not concrete: {pc}")
            block = self.blocks.get(pc.as_long())
            if block is None:
                return s
            if block.fault is not None and smt.is_true(_eval(block.fault(s))):
                return s
            s = _eval(block.exec(s))
        raise RuntimeError(f"{self.name} did not halt within {fuel} blocks")

    def pretty(self, width: int = 80) -> str:
        """Each block: its instructions and their definitions."""
        s = smt.Const("s", self.State)
        lines = []
        for addr, block in self.blocks.items():
            lines.append(f"block {addr:#x}:")
            for insn in block.instructions:
                lines.append(f"  {insn.address:#x}: {insn.text}")
                for f, label in ((insn.exec, ""), (insn.fault, "fault: ")):
                    if f is not None:
                        body = _unfold_once(f, s)
                        text = label + pretty_expr(body, width=width - 6)
                        lines.extend("      " + line for line in text.splitlines())
        return "\n".join(lines)


def _unfold_once(f: smt.FuncDeclRef, *args) -> smt.ExprRef:
    """The body of definition ``f`` at ``args``."""
    defn = cast(smt.QuantifierRef, kd.kernel.defns[f].ax.thm)
    return smt.substitute_vars(defn.body().arg(1), *reversed(args))


def _eval(e: smt.ExprRef) -> smt.ExprRef:
    """Unfold every definition, then simplify (for concrete execution)."""
    while True:
        e1 = smt.simplify(kd.rewrite.unfold(e))
        if e1.eq(e):
            return e
        e = e1


def _zero(sort):
    if isinstance(sort, smt.BitVecSortRef):
        return smt.BitVecVal(0, sort.size())
    if isinstance(sort, smt.ArraySortRef):
        return smt.K(sort.domain(), _zero(sort.range()))
    raise ValueError(f"no zero for {sort}")


def _memory(contents, sort):
    if isinstance(contents, bytes):
        contents = {0: contents}
    mem = _zero(sort)
    w = sort.domain().size()
    for base, data in contents.items():
        for i, byte in enumerate(data):
            mem = smt.Store(mem, smt.BitVecVal(base + i, w), smt.BitVecVal(byte, 8))
    return mem


def reflect(
    code: bytes | Mapping[int, bytes],
    langid: str,
    entries: Iterable[int | str],
    *,
    base: int = 0,
    name: str = "prog",
    registers: Iterable[str] = (),
    symbols: Mapping[str, int] = {},
) -> Program:
    """Reflect the instructions reachable from ``entries``.

    ``code`` is either bytes loaded at ``base`` or a map from load addresses
    to bytes. Constant branch and call targets inside ``code`` are followed,
    and so is the return site after a call. ``registers`` adds fields beyond
    the registers the code touches, for stating that they are preserved.
    Run ``python -m pypcode --list`` for language IDs, such as
    ``x86:LE:64:default`` or ``RISCV:LE:64:default``.

    ``name`` prefixes every definition. Reflecting the same code under the
    same name again returns the same ``Program``. ``symbols`` maps labels to
    addresses, so that ``entries`` and proofs can name labels.
    """
    from ._reflect import build

    return build(
        code,
        langid,
        entries,
        base=base,
        name=name,
        registers=registers,
        symbols=symbols,
    )
