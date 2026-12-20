"""Reflect machine code into ordinary Knuckledragger definitions, through SLEIGH p-code.

1. ``reflect`` the code, or load a binary with ``binary.load_binary``.
2. State a specification: ``program.meets_spec(requires, ensures, exit)``,
   or ``abi.subroutine`` for a function call.
3. Prove it with ``proof.prove_meets_spec``, from invariants at loop heads.

An RV64 loop that counts ``t0`` up while ``a0`` counts down, then returns
``t0``:

>>> from kdrag import smt
>>> from kdrag.contrib.pcode2 import reflect
>>> from kdrag.contrib.pcode2.proof import prove_meets_spec
>>> code = bytes.fromhex("9302000063080500938212001305f5ffe31c05fe1385020067800000")
>>> program = reflect(code, "RISCV:LE:64:default", [0x1000], base=0x1000, name="count64")
>>> [hex(addr) for addr in program.blocks]  # print(program.pretty()) shows them
['0x1000', '0x1008', '0x1014']
>>> program.instructions[0x1008].text
'addi t0,t0,0x1'

The specification: called at ``0x1000``, it returns to ``ra`` with ``a0``
unchanged.

>>> a0, t0, ra = program["a0"], program["t0"], program["ra"]
>>> requires = lambda initial_state: program.pc(initial_state) == 0x1000
>>> ensures = lambda initial_state, final_state: a0(final_state) == a0(initial_state)
>>> exit = lambda initial_state: ra(initial_state) & ~1
>>> spec = program.meets_spec(requires, ensures, exit)

The proof needs one invariant, at the loop head ``0x1008``. It need not
mention ``ra``, which no instruction writes:

>>> loop_invariant = lambda initial_state, state: smt.And(
...     t0(state) + a0(state) == a0(initial_state),
...     a0(state) != 0,
... )
>>> invariants = {0x1008: loop_invariant}
>>> proof = prove_meets_spec(program, requires, ensures, exit, invariants=invariants)
>>> proof.thm.eq(spec)
True

The definitions, for a program named ``name``:

- ``State``: one bit-vector field per SLEIGH register the code touches, a
  whole register each (``EAX`` is a slice of the ``RAX`` field), and
  ``mem``, a byte array. The program counter register's field is the PC.
- ``name.insn_<addr>(s)``: the state after the instruction at ``addr``.
  ``name.fault_<addr>(s)``: the instruction faults (division by zero, an
  x86 quotient too wide for its register, or a ``CALLOTHER`` such as
  ``syscall``).
- ``name.block_<addr>(s)``: the instructions of a basic block, composed.
- ``name.next(s)``: the state after the block at ``s``'s PC. A state halts
  when its PC is not at a block, or the block faults; then ``next(s) = s``.
  ``run(n, s)`` takes ``n`` steps.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field


import kdrag as kd
from kdrag import smt
from kdrag.printers.pretty import pretty_expr

from . import memory


type StateRef = smt.ExprRef
"""A term of ``Program.State``."""
type Requires = Callable[[StateRef], smt.BoolRef | bool]
"""``requires(initial_state)``: the precondition."""
type Ensures = Callable[[StateRef, StateRef], smt.BoolRef | bool]
"""``ensures(initial_state, final_state)``: the postcondition on the halted state."""
type Invariant = Callable[[StateRef, StateRef], smt.BoolRef | bool]
"""``invariant(initial_state, state)``: holds whenever execution reaches its block."""
type Exit = Callable[[StateRef], smt.ExprRef]
"""``exit(initial_state)``: the address execution should halt at."""


class UnsupportedPcode(NotImplementedError):
    """The code uses a p-code feature outside the reflected fragment."""


@dataclass(frozen=True)
class Instruction:
    """One machine instruction, its p-code, and its definitions."""

    address: int
    length: int
    text: str
    pcode: tuple[str, ...]
    """The p-code ops SLEIGH translates it to, printed."""
    exec: smt.FuncDeclRef
    """``insn_<addr>(s: State) -> State``: the state after the instruction."""
    fault: smt.FuncDeclRef | None
    """``fault_<addr>(s: State) -> Bool``: the instruction faults here (division
    by zero, x86 quotient overflow, ``CALLOTHER``). ``None`` if it cannot fault."""
    targets: tuple[int, ...]
    """Constant branch and call targets."""
    falls_through: bool
    indirect: bool
    """May jump to a computed address (``RETURN``, ``BRANCHIND``, ``CALLIND``)."""
    call: bool
    writes: frozenset[str]
    """The fields it may change, including ``mem``."""

    @property
    def next(self) -> int:
        return self.address + self.length


@dataclass(frozen=True)
class Block:
    """A basic block of reflected instructions."""

    address: int
    instructions: tuple[Instruction, ...]
    exec: smt.FuncDeclRef
    """``block_<addr>(s: State) -> State``: the instructions' ``exec``, composed."""
    fault: smt.FuncDeclRef | None
    """``blockfault_<addr>(s: State) -> Bool``: some instruction faults, at the
    state it starts from. ``None`` if none can."""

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
    """``registers[name](s: State) -> BitVec``: field accessors by SLEIGH
    register name, a whole register each, including the PC."""
    pc: smt.FuncDeclRef
    """``pc(s: State) -> BitVec(addr_bits)``: the program counter field."""
    mem: smt.FuncDeclRef
    """``mem(s: State) -> Array(BitVec(addr_bits), BitVec(8))``: byte memory."""
    addr_bits: int
    instructions: dict[int, Instruction]
    blocks: dict[int, Block]
    next: smt.FuncDeclRef
    """``next(s: State) -> State``: run the block at the PC; ``s`` if halted."""
    run: smt.FuncDeclRef
    """``run(n: Int, s: State) -> State``: ``next`` applied ``n`` times, first step first."""
    halted: smt.FuncDeclRef
    """``halted(s: State) -> Bool``: the PC is at no block, or its block faults."""
    in_code: smt.FuncDeclRef
    """``in_code(addr: BitVec(addr_bits)) -> Bool``: a reflected block starts at ``addr``."""
    subregisters: dict[str, tuple[str, int, int]]
    """``subregisters[name] = (field, lo, bits)``: SLEIGH registers that are
    slices of a field, such as ``ESI``, bits 0 to 31 of ``RSI``."""
    symbols: dict[str, int] = field(default_factory=dict)
    """Labels from the binary, for ``address``."""

    def __getitem__(self, register: str) -> smt.FuncDeclRef:
        return self.registers[register]

    def address(self, label: str | int) -> int:
        """The address of a label, such as ``".loop"``. Integers pass through."""
        if isinstance(label, int):
            return label
        if label not in self.symbols:
            raise KeyError(f"no label {label!r} in {self.name}")
        return self.symbols[label]

    def load(self, state: StateRef, addr: smt.BitVecRef, nbytes: int) -> smt.ExprRef:
        """Read ``nbytes`` of memory in ``state``, little-endian."""
        return memory.read(self.mem(state), addr, nbytes)

    def unchanged(
        self, before: StateRef, after: StateRef, may_change: Iterable[str] = ()
    ) -> smt.BoolRef:
        """Every register outside ``may_change``, other than the PC, is equal in ``before`` and ``after``.

        The frame part of s2n-bignum's ``MAYCHANGE``. Memory is stated separately.
        """
        skip = set(may_change) | {self.pc.name()}
        unknown = skip - set(self.registers)
        if unknown:
            raise KeyError(f"not a field of {self.State}: {sorted(unknown)}")
        return smt.And(
            *(f(after) == f(before) for n, f in self.registers.items() if n not in skip)
        )

    def meets_spec(
        self, requires: Requires, ensures: Ensures, exit: Exit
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

    def state(self, mem: Mapping[int, bytes] = {}, **registers: int) -> StateRef:
        """A concrete state: ``mem`` holds the given bytes at their start addresses.

        Registers and memory not given are zero.
        """
        unknown = set(registers) - set(self.registers)
        if unknown:
            raise KeyError(f"not a field of {self.State}: {sorted(unknown)}")
        values = [
            smt.BitVecVal(registers.get(n, 0), f.range().size())
            for n, f in self.registers.items()
        ]
        array = smt.K(smt.BitVecSort(self.addr_bits), smt.BitVecVal(0, 8))
        for base, data in mem.items():
            for i, byte in enumerate(data):
                addr = smt.BitVecVal(base + i, self.addr_bits)
                array = smt.Store(array, addr, smt.BitVecVal(byte, 8))
        return self.State.constructor(0)(*values, array)

    def execute(self, state: StateRef, fuel: int = 1000) -> StateRef:
        """Run a concrete state by unfolding definitions until it halts.

        Raises ``RuntimeError`` if ``fuel`` blocks are not enough.
        """
        for _ in range(fuel):
            pc = smt.simplify(self.pc(state))
            if not smt.is_bv_value(pc):
                raise ValueError(f"PC is not concrete: {pc}")
            block = self.blocks.get(pc.as_long())
            if block is None:
                return state
            if block.fault is not None and smt.is_true(_eval(block.fault(state))):
                return state
            state = _eval(block.exec(state))
        raise RuntimeError(f"{self.name} did not halt within {fuel} blocks")

    def pretty(self, width: int = 80, pcode: bool = False) -> str:
        """Each block: its instructions, their p-code if ``pcode``, and their definitions.

        Register slices show by name: ``s.ESI`` is ``extract[31, 0](s.RSI)``.
        """
        s = smt.Const("s", self.State)
        names = [
            (
                smt.Extract(lo + bits - 1, lo, self.registers[reg](s)),
                smt.Const(f"s.{name}", smt.BitVecSort(bits)),
            )
            for name, (reg, lo, bits) in self.subregisters.items()
        ]
        lines = []
        for addr, block in self.blocks.items():
            lines.append(f"block {addr:#x}:")
            for insn in block.instructions:
                lines.append(f"  {insn.address:#x}: {insn.text}")
                if pcode:
                    lines.extend(f"      | {op}" for op in insn.pcode)
                for f, label in ((insn.exec, ""), (insn.fault, "fault: ")):
                    if f is not None:
                        body = _changes(s, kd.rewrite.unfold(f(s), [f]))
                        if names:
                            body = smt.substitute(body, *names)
                        text = label + pretty_expr(body, width=width - 6)
                        lines.extend("      " + line for line in text.splitlines())
        return "\n".join(lines)


def _changes(s: smt.DatatypeRef, body: smt.ExprRef) -> smt.ExprRef:
    """``body`` as updates of ``s`` (printed ``{ s with ... }``), naming only changed fields."""
    if not (smt.is_app(body) and body.decl().eq(s.sort().constructor(0))):
        return body
    out: smt.DatatypeRef = s
    for i, value in enumerate(body.children()):
        field = s.sort().accessor(0, i)
        if not value.eq(field(s)):
            out = out.update_field(field, value)
    return out


def _eval(e: smt.ExprRef) -> smt.ExprRef:
    """Unfold every definition, then simplify (for concrete execution)."""
    while True:
        e1 = smt.simplify(kd.rewrite.unfold(e))
        if e1.eq(e):
            return e
        e = e1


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
    the registers the code touches, for stating that they are preserved;
    a sub-register name such as ``EAX`` adds its whole register.
    Run ``python -m pypcode --list`` for language IDs, such as
    ``x86:LE:64:default`` or ``RISCV:LE:64:default``.

    ``name`` prefixes every definition. Reflecting the same code under the
    same name again returns the same ``Program``. ``symbols`` maps labels to
    addresses, so that ``entries`` and proofs can name labels.
    """
    from ._reflect import build

    return build(code, langid, entries, base, name, registers, symbols)
