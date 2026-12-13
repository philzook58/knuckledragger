"""Reflect machine code into ordinary Knuckledragger definitions, through SLEIGH p-code.

1. ``reflect`` the code, or load a binary with ``binary.load_binary``.
2. State a specification: ``program.never_fails(requires, ensures, exit)``,
   or ``abi.subroutine`` for a function call.
3. Prove it with ``proof.prove_never_fails``, from facts at loop heads.

An RV64 loop that counts ``t0`` up while ``a0`` counts down, then returns
``t0``:

>>> from kdrag import smt
>>> from kdrag.contrib.pcode2 import reflect
>>> from kdrag.contrib.pcode2.proof import prove_never_fails
>>> code = bytes.fromhex("9302000063080500938212001305f5ffe31c05fe1385020067800000")
>>> program = reflect(code, "RISCV:LE:64:default", [0x1000], base=0x1000, name="count64")
>>> [hex(addr) for addr in program.blocks]  # print(program.pretty()) shows them
['0x1000', '0x1008', '0x1014']
>>> program.instructions[0x1008].text
'addi t0,t0,0x1'

The specification: called at ``0x1000``, it returns to ``ra`` with ``a0``
unchanged.

>>> a0, t0, ra = program["a0"], program["t0"], program["ra"]
>>> requires = lambda initial: program.pc(initial) == 0x1000
>>> ensures = lambda initial, final: a0(final) == a0(initial)
>>> exit = lambda initial: ra(initial) & ~1
>>> spec = program.never_fails(requires, ensures, exit)

The proof needs one fact, the loop invariant at the loop head ``0x1008``:

>>> invariant = lambda initial, state: smt.And(
...     ra(state) == ra(initial), t0(state) + a0(state) == a0(initial), a0(state) != 0
... )
>>> proof = prove_never_fails(program, requires, ensures, exit, facts={0x1008: invariant})
>>> proof.thm.eq(spec)
True

The definitions, for a program named ``name``:

- ``State``: one bit-vector field per SLEIGH register the code touches, a
  whole register each (``EAX`` is a slice of the ``RAX`` field), and
  ``mem``, a byte array. The program counter register's field is the PC.
- ``name.insn_<addr>(s)``: the state after the instruction at ``addr``.
  ``name.fault_<addr>(s)``: p-code is undefined there (division by zero,
  or a ``CALLOTHER`` such as ``syscall``).
- ``name.block_<addr>(s)``: the instructions of a basic block, composed.
- ``name.next(s)``: the state after the block at ``s``'s PC. A state halts
  when its PC is not at a block, or the block faults; then ``next(s) = s``.
  ``run(n, s)`` takes ``n`` steps.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field

from typing import cast


import kdrag as kd
from kdrag import smt
from kdrag.printers.pretty import pretty_expr

from . import memory


type StateRef = smt.ExprRef
"""A term of ``Program.State``."""
type Requires = Callable[[StateRef], smt.BoolRef | bool]
"""``requires(initial)``: the precondition on the initial state."""
type Ensures = Callable[[StateRef, StateRef], smt.BoolRef | bool]
"""``ensures(initial, final)``: the postcondition on the halted state."""
type Fact = Callable[[StateRef, StateRef], smt.BoolRef | bool]
"""``fact(initial, state)``: holds whenever execution reaches the fact's block."""
type Exit = Callable[[StateRef], smt.ExprRef]
"""``exit(initial)``: the address execution should halt at."""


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
    """``insn_<addr>(s: State) -> State``: the state after the instruction."""
    fault: smt.FuncDeclRef | None
    """``fault_<addr>(s: State) -> Bool``: p-code is undefined here (division
    by zero, ``CALLOTHER``). ``None`` if it cannot fault."""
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
    little_endian: bool
    instructions: dict[int, Instruction]
    blocks: dict[int, Block]
    next: smt.FuncDeclRef
    """``next(s: State) -> State``: run the block at the PC; ``s`` if halted."""
    run: smt.FuncDeclRef
    """``run(n: Int, s: State) -> State``: ``next`` applied ``n`` times."""
    halted: smt.FuncDeclRef
    """``halted(s: State) -> Bool``: the PC is at no block, or its block faults."""
    in_code: smt.FuncDeclRef
    """``in_code(addr: BitVec(addr_bits)) -> Bool``: a reflected block starts at ``addr``."""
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

    def at_block(self, addr: smt.ExprRef) -> smt.BoolRef:
        """``addr`` is the address of a reflected block."""
        return smt.Or(*(addr == a for a in self.blocks))

    def load(self, state: StateRef, addr: smt.BitVecRef, nbytes: int) -> smt.ExprRef:
        """Read ``nbytes`` of memory in ``state``, in the program's byte order."""
        return memory.read(self.mem(state), addr, nbytes, self.little_endian)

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

    def never_fails(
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
