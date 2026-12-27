# P-code reflection

`kdrag.contrib.pcode2` lifts machine code with SLEIGH (through
[pypcode](https://github.com/angr/pypcode)) into ordinary Knuckledragger
definitions, as `contrib.cbmc` does for CBMC's GOTO: one definition per
instruction and per basic block, and a transition system built from them.
Proofs unfold those definitions. There is no p-code interpreter inside the
logic.

Start with `help(kdrag.contrib.pcode2)`. Its doctest reflects a small RV64
loop, states a specification, and proves it, and it lists the definitions
that `reflect` makes. `contrib.pcode` is the older symbolic executor.

## Reflecting code

`reflect(code, langid, entries, base=..., name=...)` follows constant branch
and call targets from `entries`. `binary.load_binary` loads an executable,
or an x86-64 object file, with cle. Labels such as `.loop` (though not GAS's
`.L` labels) can then name entries and invariants:

```python
from kdrag.contrib.pcode2.binary import load_binary

p = load_binary("fill_u64", ["fill_u64"], name="fill_u64")
print(p.pretty())
```

```text
...
block 0x40100e:
  0x40100e: MOV qword ptr [RDI],RDX
      { s with RIP := #x0000000000401011, mem := store64(s.mem, s.RDI, s.RDX) }
...
  0x401018: JZ 0x401031
      { s with
        RIP := if s.ZF ≠ #x00 then #x0000000000401031 else #x000000000040101a }
```

- A state field holds a whole SLEIGH register: `EAX`, `AX` and `AH` are
  slices of the `RAX` field, so overlapping registers always agree. Reads
  of `EAX` are `extract[31, 0](s.RAX)`, which `pretty` shows as `s.EAX`, and
  writes rebuild the field. `p["RAX"]` is its accessor, `p.pc` the program
  counter's and `p.mem` memory's. The registers of the calling convention
  always get fields; `registers=[...]` adds more (`EAX` adds `RAX`).
- `p.pretty(pcode=True)` also lists each instruction's p-code ops.
- `p.load(s, addr, n)` reads memory through the folded `load<8n>`
  definitions in `memory`.
- `p.execute(p.state(RIP=..., RDI=..., mem={addr: data}))` runs a concrete
  state by unfolding definitions until it halts.
- `run.stepper(p, s)` compiles the blocks to wasm, for long runs: hundreds of
  millions of instructions per second. It has no numbers over 64 bits, so
  no SSE, 64-bit division, or widening multiply.

## Specifications

A specification is one formula, kept apart from its proof, in s2n-bignum's
vocabulary:

- `abi.subroutine(p, entry, requires, ensures)` (`ensures_subroutine`): the
  call returns to its caller with the stack pointer restored and the
  callee-saved registers unchanged, and never faults;
- `abi.arguments(p, s)` (`C_ARGUMENTS`);
- `p.unchanged(s0, t, may_change=[...])` (`MAYCHANGE` for registers);
- `memory.disjoint` (`nonoverlapping`), `memory.within`, and
  `memory.only_changed(m0, m1, a, n)` (`MAYCHANGE [memory :> bytes(a, n)]`).

From [examples/pcode2/fill_u64_spec.py](../../../../examples/pcode2/fill_u64_spec.py),
for gcc's `-O2` code:

```python
def requires(s0):
    a, n, v = arguments(p, s0)[:3]
    return And(
        ULT(n, 2**60),  # 8 * n does not overflow
        ULE(a, a + 8 * n),  # the buffer does not wrap around
        memory.disjoint(a, 8 * n, RSP(s0), 8),  # nor overlap the return address
    )


def ensures(s0, t):
    a, n, v = arguments(p, s0)[:3]
    return And(
        ForAll([i], Implies(ULT(i, n), memory.read(mem(t), a + 8 * i, 8) == v)),
        memory.only_changed(mem(s0), mem(t), a, 8 * n),
    )


fill_u64_spec = subroutine(p, "fill_u64", requires, ensures)
```

Underneath is `p.meets_spec(requires, ensures, exit)`, AutoCorres's
`validNF`: from every `s0` with `requires(s0)` and `exit(s0)` outside the
reflected code, every halted `run(n, s0)` is at `exit(s0)` and satisfies
`ensures`. Faults, and jumps to code that was not reflected, halt somewhere
else, so they violate it.

## Proofs

`proof.prove_meets_spec` proves `meets_spec` from invariants at blocks,
like the `kd_cut`s of the asm_verify posts. An invariant relates the initial
state to the current one. Every loop needs one, and none needs to say that
registers no instruction writes are unchanged. See the `proof` module for
how the proof goes.

- `hints(block, s0, s)` supplies lemma instances for a block. Instances at
  exact terms are much faster than a quantified recursive definition: the
  `sum_i32` test passes `sum_i32.defn(p.mem(s), a0(s), t0(s), t1(s))`.
- Memory terms stay folded (`load64`, `store64`). A query that fails
  without them is retried with read-over-write lemmas (`memory.lemmas`),
  which z3 instantiates through the invariants' equalities, so stack pushes
  and pops need no hints.

[fill_u64_proof.py](../../../../examples/pcode2/fill_u64_proof.py) proves
the specification above from one loop invariant, over a closed form of the
partly filled buffer. `memory.select_store` compares it with a store byte by
byte, and `memory.byte` keeps the bytes of a word opaque until they are
needed.

When a z3 call fails, `prove_meets_spec` raises `CheckFailed`, naming the
blocks run and the check, with a countermodel's registers:

```
0x1000 → 0x1000: the invariant at 0x1000 may not hold:
    s'.a2 ≤ᵤ s0.a2
A countermodel. s0 is the initial state, s the state entering the first block named, s' the state checked; registers not shown are 0:
      s0      s                   s'
  pc  0x1000  0x1000              0x1000
  ...
  a2  0x0     0x0                 0xffffffffffffffff
```

The state `s` need not be reachable: the invariants may only be too weak.
`proof.bmc` finds reachable violations. It takes a specification and a
depth, and returns a `Counterexample` of register values or `None`.

## Soundness

A theorem from `prove_meets_spec` is a `kd.Proof` of `p.meets_spec(...)`.
Invariants, preconditions, simplified states and memory lemmas are all
proved, so none of them is trusted. What is trusted:

- **The kdrag kernel and z3**, as always, including recursive `kd.define`
  specifications, which kdrag does not check for termination.
- **SLEIGH and pypcode.** They are wrong in places. SLEIGH does not model
  x86's auxiliary carry: `afgap64` returns 2 in the model and 18 on the CPU
  (an expected failure in the tests, found by pcode-lean). x86 flags that
  the manual leaves undefined get whatever value SLEIGH picks.
- **The reflection,** about 670 lines of Python that map p-code ops to z3
  terms. Its only validation is native x86 runs of a few routines and
  concrete RISC-V runs, far less than s2n-bignum's randomized
  per-instruction testing against hardware.
- **The loaded bytes.** `load_binary` refuses an object file with
  relocations cle did not apply (all RISC-V ones), so link those first.
- **`meets_spec` itself.** It is partial correctness, and it assumes:
  - the code bytes stay fixed (no `bytes_loaded` yet), so self-modifying
    code and buffer overflows into code are not modeled;
  - the only faults are division by zero and `CALLOTHER` (`syscall`, `ud2`,
    ...), so hardware traps SLEIGH does not emit — x86 `DIV`/`IDIV`
    quotient overflow (`#DE`), memory permissions, alignment traps, MMIO,
    interrupts and concurrency — are out.

Integer p-code, little-endian languages, direct and indirect branches,
calls and flat byte memory are covered. Floating point, big-endian
languages, and backward branches inside one instruction raise
`UnsupportedPcode`.

[DESIGN.md](DESIGN.md) says where the design comes from and what could come
next.
