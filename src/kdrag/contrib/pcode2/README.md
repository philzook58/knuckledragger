# P-code reflection

`kdrag.contrib.pcode2.reflect` lifts machine code with SLEIGH (through
[pypcode](https://github.com/angr/pypcode)) and turns it into ordinary
Knuckledragger definitions, in the same shape as
[`contrib.cbmc`](https://github.com/philzook58/knuckledragger/pull/190) does
for CBMC GOTO: one definition per instruction and per basic block, and a
transition system built from them. Proofs use those definitions directly.
There is no p-code interpreter inside the logic.

Start with `help(kdrag.contrib.pcode2)`: its doctest reflects a small RV64
loop, states a specification, and proves it. `contrib.pcode` remains the
older symbolic executor and assembly checker.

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
  `n` times.

`p.execute(state)` runs a concrete state by unfolding definitions until it
halts. `p.state(RIP=..., RDI=..., mem={addr: bytes})` builds one.

## Specifications and proofs

A specification is one formula, kept apart from its proof. It says what a
caller sees, in s2n-bignum's vocabulary:

- `abi.subroutine(p, entry, requires, ensures)`: the call returns to its
  caller with the stack pointer restored and the callee-saved registers
  unchanged (`ensures_subroutine`);
- `abi.arguments(p, s)` and `abi.result(p, s)` (`C_ARGUMENTS`, `C_RETURN`);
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

Its proof, in [fill_u64_proof.py](../../../../examples/pcode2/fill_u64_proof.py),
proves lemmas about a closed form of the partly filled buffer and passes
one loop invariant and some lemma instances to `prove_never_fails`.


`p.never_fails(requires, ensures, exit)` is partial correctness without
failure, AutoCorres-style. Take every `s0` with `requires(s0)` and an
`exit(s0)` outside the reflected blocks. Then every halted `run(n, s0)` is
at `exit(s0)` and satisfies `ensures(s0, run(n, s0))`. Faults, and jumps to
code that was not reflected, halt somewhere else, so they violate the
specification.

`proof.bmc` takes the same arguments plus a depth, and returns a
`Counterexample` of register values or `None`. It is a quick sanity check
of a specification or of invariants.

`proof.prove_never_fails` is the main proof tool. It proves the statement
from invariants at blocks (asm_verify's `kd_cut`). An invariant relates the
initial state to the current one, like an assertion written on the listing.
Every loop needs an invariant on one of its blocks. Every other block gets
its weakest precondition `wp_<addr>`, computed over the acyclic graph
between invariants. Invariants may also be given at every block:

```python
from kdrag import smt
from kdrag.contrib.pcode2.proof import prove_never_fails

a0, t0, ra = p["a0"], p["t0"], p["ra"]
prove_never_fails(
    p,
    requires=lambda initial_state: p.pc(initial_state) == 0x1000,
    ensures=lambda initial_state, final_state: a0(final_state) == a0(initial_state),
    exit=lambda initial_state: ra(initial_state) & ~1,
    invariants={
        0x1000: lambda initial_state, s: s == initial_state,
        0x1008: lambda initial_state, s: smt.And(
            ra(s) == ra(initial_state), a0(s) != 0, t0(s) + a0(s) == a0(initial_state)
        ),
        0x1014: lambda initial_state, s: smt.And(
            ra(s) == ra(initial_state), t0(s) == a0(initial_state)
        ),
    },
)
```

This proves the theorem for every 64-bit count, without unwinding, in
about 0.6 s. Only the loop head at `0x1008` needs its invariant; the others
can be left out. Each invariant becomes an opaque definition. Each block
then gets small z3 calls that assume only its own assertion:

- the block does not fault;
- the state after it satisfies the assertion at its successor, or `ensures` at
  the exit.

At an invariant, the call unfolds the preconditions down to the next ones: the
trace fragments of the asm_verify tools. `run_invariant` then lifts the
invariant to every `run(n, s0)` by induction on `n`. Lemma instances for a block go in
`hints(block, s0, s)`. Instances at exact terms are much faster than a
quantified recursive definition: the test port of asm_verify4's `sum_i32`
passes `sum_i32.defn(p.mem(s), a0(s), t0(s), t1(s))`.

Memory terms stay folded (`load64`, `store64`), and every block's query
gets read-over-write lemmas for the widths it uses: reading back a store,
a store overwriting one at the same address, and a store at a disjoint
offset from the load. z3 instantiates them through the invariants' equalities,
so stack pushes and pops need no hints.

Framing follows s2n-bignum. `p.unchanged(s0, t, may_change=[...])` states
that every other register is preserved (`MAYCHANGE`).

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

### Soundness

A theorem from `prove_never_fails` is a `kd.Proof` of `p.never_fails(...)`. The
cuts, preconditions, fragment queries, simplified states and memory lemmas
are all proved, so none of them is trusted. What is trusted:

- **The kdrag kernel and z3**, as always, including recursive `kd.define`
  specifications such as `fill`, which kdrag does not check for termination.
- **SLEIGH and pypcode.** They are known to be wrong in places: x86's
  auxiliary carry (`afgap64`). x86 flags that the manual leaves undefined
  get whatever value SLEIGH picks.
- **The reflection,** about 500 lines of Python that map p-code ops to z3
  terms. Its only validation is native x86 runs of a few routines and
  concrete RISC-V runs. That is far less than s2n-bignum's randomized
  per-instruction testing against hardware.
- **The loaded bytes.** `load_binary` refuses an object file with
  relocations cle did not apply (all RISC-V ones). Proofs are about the
  bytes reflected, so link first.
- **`never_fails` itself.** It is partial correctness, and it assumes:
  - the code bytes stay fixed (no `bytes_loaded` yet), so self-modifying
    code and buffer overflows into code are not modeled;
  - the only faults are division by zero and `CALLOTHER`, so memory
    permissions, alignment traps, MMIO, interrupts and concurrency are out;
  - the exit address is outside the reflected code.

See [DESIGN.md](DESIGN.md) for where the design comes from and what could
come next.
