# P-code reflection

`kdrag.contrib.pcode2.reflect` lifts machine code with SLEIGH (through
[pypcode](https://github.com/angr/pypcode)) and turns it into ordinary
Knuckledragger definitions, in the same shape as
[`contrib.cbmc`](https://github.com/philzook58/knuckledragger/pull/190) does
for CBMC GOTO: one definition per instruction and per basic block, and a
transition system built from them. Proofs use those definitions directly.
There is no p-code interpreter inside the logic.

`contrib.pcode` remains the older symbolic executor and assembly checker.

```python
from kdrag.contrib.pcode2 import reflect

# isla-lean's RV64I count64: t0 counts up while a0 counts down
code = bytes.fromhex("9302000063080500938212001305f5ffe31c05fe1385020067800000")
p = reflect(code, "RISCV:LE:64:default", entries=[0x1000], base=0x1000, name="count64")
print(p.pretty())
```

```text
block 0x1008:
  0x1008: addi t0,t0,0x1
      { s with pc := #x000000000000100c, t0 := s.t0 + #x0000000000000001 }
  0x100c: addi a0,a0,-0x1
      { s with pc := #x0000000000001010, a0 := s.a0 + #xffffffffffffffff }
  0x1010: bne a0,zero,0x1008
      { s with
        pc := if #x0000000000000000 ≠ s.a0 then #x0000000000001008
        else #x0000000000001014 }
```

For an object file or executable, `kdrag.contrib.pcode2.binary.load_binary`
loads it with cle, which relocates `.o` files. Labels such as `.loop`
(though not GAS's `.L` labels) can then name entries and cuts, and
`p.address(".loop")` resolves them:

```python
from kdrag.contrib.pcode2.binary import load_binary

p = load_binary("sum.o").reflect(["sum_i32"], name="sum_i32")
```

## Model

- **State** is a struct named `<name>.State`. It has one bit-vector field
  per SLEIGH register that the code touches, and `mem`, a byte array.
  - A field holds a whole register, the largest one containing the bytes
    accessed. `EAX`, `AX` and `AH` are slices of the `RAX` field.
  - The program counter register (`RIP`, `pc`) is the PC.
  - Pass `registers=[...]` to add fields, for example callee-saved registers
    whose preservation you want to state.
  - `p["RAX"]` is a field accessor and `p.pc` the PC accessor.
  - `p.load(s, addr, n)` reads memory through the folded `load<8n>`
    definitions in `memory`.
- **`<name>.insn_<addr>(s)`** is the state after the instruction. Temporaries
  in p-code's `unique` space become subterms. Forward branches inside an
  instruction become `if`. Reading the PC register gives the instruction's
  own address, as in SLEIGH.
- **`<name>.fault_<addr>(s)`** says p-code is undefined there. That happens
  on division by zero, and on every path through a `CALLOTHER`
  (`syscall`, `ud2`, `lock`, and so on), which has no p-code semantics.
- **`<name>.block_<addr>(s)`** composes the instructions of a basic block.
  Blocks start at entries, branch and call targets, and return sites.
- **`<name>.next(s)`** is the state after the block at `s`'s PC. A state
  halts when its PC is not a reflected block, or its block faults; then
  `next(s) = s`. `p.halted(s)` says so, and `p.run(n, s)` is `next` applied
  `n` times (`kd.trans`).

`p.execute(state)` runs a concrete state by unfolding definitions until it
halts. `p.state(RIP=..., RDI=..., mem={addr: bytes})` builds one.

## Specifications and proofs

`p.valid_nf(requires, ensures, exit)` is partial correctness without
failure, AutoCorres-style. Take every `s0` with `requires(s0)` and an
`exit(s0)` outside the reflected blocks. Then every halted `run(n, s0)` is
at `exit(s0)` and satisfies `ensures(s0, run(n, s0))`. Faults, and jumps to
code that was not reflected, halt somewhere else, so they violate the
specification.

Check a specification with `proof.bmc` before proving it. It takes the same
arguments plus a number of blocks, and the cut facts as assertions. It
returns `None`, or a `Counterexample` with the registers of the initial and
the failing state. It finds refine_assembly's `mycpybad` bug, the missing
length check, in one block:

```python
cex = bmc(p, requires=lambda s0: p.pc(s0) == 0x1000, ensures=lambda s0, t: True,
          exit=lambda s0: ra(s0) & ~1, steps=4,
          facts={0x1000: lambda s0, s: smt.ULE(a2(s), a2(s0))})
# Counterexample(steps=1, initial={..., 'a2': 0}, final={..., 'a2': 0xffffffffffffffff})
```

`proof.prove_valid_nf` proves it from facts at cuts, as asm_verify's
`kd_cut` does. A fact relates the initial state to the current one, like an
assertion written on the listing. Every loop needs a fact on one of its
blocks. Every other block gets its weakest precondition `wp_<addr>`,
computed over the acyclic graph between cuts. Facts may also be given at
every block:

```python
from kdrag import smt
from kdrag.contrib.pcode2.proof import prove_valid_nf

a0, t0, ra = p["a0"], p["t0"], p["ra"]
prove_valid_nf(
    p,
    requires=lambda s0: p.pc(s0) == 0x1000,
    ensures=lambda s0, t: a0(t) == a0(s0),
    exit=lambda s0: ra(s0) & ~1,
    facts={
        0x1000: lambda s0, s: s == s0,
        0x1008: lambda s0, s: smt.And(ra(s) == ra(s0), a0(s) != 0, t0(s) + a0(s) == a0(s0)),
        0x1014: lambda s0, s: smt.And(ra(s) == ra(s0), t0(s) == a0(s0)),
    },
)
```

This proves the theorem for every 64-bit count, without unwinding, in
about 0.6 s. Only the loop head at `0x1008` needs its fact; the others can
be left out. Each fact becomes an opaque definition. Each block then gets
small z3 calls that assume only its own fact:

- the block does not fault;
- the state after it satisfies the fact at its successor, or `ensures` at
  the exit.

At a cut, the call unfolds the preconditions down to the next cuts: the
trace fragments of the asm_verify tools. `run_invariant` then lifts the
invariant to every `run(n, s0)` by induction on `n`. Lemma instances for a block go in
`hints(block, s0, s)`. Instances at exact terms are much faster than a
quantified recursive definition: the test port of asm_verify4's `sum_i32`
passes `sum_i32.defn(p.mem(s), a0(s), t0(s), t1(s))`.

Framing follows s2n-bignum. `p.unchanged(s0, t, may_change=[...])` states
that every other register is preserved (`MAYCHANGE`).
`memory.disjoint(a, n, b, m)` is `nonoverlapping`. `memory.load_store` and
`memory.load_store_disjoint` are the read-over-write lemmas.

## Validation

The tests run the x86 examples natively on x86-64 Linux and compare them
with concrete runs of the reflected definitions. `afgap64` is an expected
failure: SLEIGH does not model x86's auxiliary carry flag. The routine
returns 2 in the model and 18 on the CPU. pcode-lean found this first.

## Coverage and trust

Integer p-code, little-endian languages, direct and indirect branches,
calls, and flat byte memory are covered. Floating point, big-endian
languages, and backward branches inside one instruction are rejected with
`UnsupportedPcode`.

The trusted base is SLEIGH's specification for the language, pypcode, and
this translation. The model leaves these out:

- the code bytes in memory: instructions are fixed at reflection time, so
  self-modifying code is not modeled;
- traps other than division by zero;
- memory permissions, alignment, MMIO, interrupts and concurrency.

See [DESIGN.md](DESIGN.md) for where the design comes from and what could
come next.
