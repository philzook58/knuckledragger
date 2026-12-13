# contrib.pcode2 design notes

## Shape

The shape follows `contrib.cbmc`:

- the front end produces a transition system of ordinary definitions;
- proofs state facts at program points;
- z3 discharges one small query per block.

**Relational or functional?** Functional. Each instruction and block is
a function `State → State` plus a fault predicate, and the program is
`next(s)`, which stutters on halted states. P-code is deterministic, so a
function is the honest model, and substitution is what z3 is good at.

The first version had a relational `step(s, t)` with `trace`/`reach` over
sequences, as `contrib.cbmc` does. Replacing it with `next` and `run(n, s)`,
`next` iterated `n` times, made the code shorter and the proofs faster:
- `run_invariant` is a plain induction on `n`, instead of an index
  induction plus an existential sequence witness;
- `never_fails` has no `∃ trace` inside;
- the one-cut `count64` went from 1.9 s to 1.3 s, and `umax64` from 0.4 s
  to 0.25 s.

The cost comes with nondeterminism: MMIO reads, interrupts, or a
`CALLOTHER` that havocs its outputs. The plan then is an explicit input
argument, `next(s, input)` with `run` over an input sequence, rather than a
relation. A stuttering `next` is the one wrinkle: `run(n, s)` cannot tell
halting from a self-loop that changes nothing, which is why `halted` is a
separate definition.

The state uses whole SLEIGH registers as fields, with sub-registers as
slices. This follows pcode-lean. It keeps goals readable (`s.RAX`) and
leaves arithmetic visible to z3. The alternative, a register-space byte
array as in `contrib.pcode`, is neither.

## From the asm_verify series

The blog posts (assembly_verify, asm_verify2-4, refine_assembly, asmc_cpp)
set the requirements. pcode2 is an answer to asm_verify4's problem: the
symbolic executor's output is too gnarly to debug and manipulate by hand.

| From the posts | In pcode2 |
| --- | --- |
| Cuts as invariants; the cut CFG is a DAG, so the trace fragments are finite | `facts` are cuts; the other blocks get `wp_<addr>` definitions |
| "Reg is never indirectly accessed. So I could keep it in unpacked form" | registers are struct fields |
| fold `select32le`, fold `popcount`, a custom printer, `MayChange` | folded `load32`/`popcount`, `pretty`, `unchanged` |
| one function per block label, live variables as arguments (Appel, SSA is functional programming) is the spec style that automates best | used in the `sum_i32` test. Generating such functions (Myreen's decompilation) would not remove the invariants, only move them |
| labels from `.o` files, `resolve_addr` | `load_binary`, `p.address(".loop")` |
| refine_assembly: a functional `step`, iterated | `next` and `run`, for the reasons above |
| refine_assembly: `bisim(high_low, step)` against a reflected high-level `step` | no. It answered unreadable low-level terms, which reflection fixes. It costs a second program plus invariants over it (about 60 lines for `mycpy`), against about 10 lines of cut facts for `sum_i32` |
| bounded model checking first, splitting paths on the PC; countermodels in terms of named state | `bmc`, which also checks cut facts as assertions |
| `kd_entry`/`kd_exit`/`kd_cut`/`kd_assert` macros, the `.asmspec` section, SMT-LIB specs, the CLI | dropped: specs are Python |
| `kd_assign` ghost state | `s0` covers "old" values; general ghost state is not done |
| `kd_always`, checked after every instruction | not yet; checkable within a block, at each composed prefix |
| asmc's ABI checks (return address, callee-saved registers) | not yet; a small `abi` helper over `unchanged` |
| s2n-bignum's soundness document | the README's trust section is the start of one |
| retro architectures (6502, z80, AVR) for free from SLEIGH | untested; AVR's separate code space is not modeled |

## Ideas taken, and ideas still to take

| Source | Idea | In pcode2 |
| --- | --- | --- |
| `contrib.cbmc` (#190) | per-block definitions, `never_fails`, opaque facts per PC, small local z3 calls | yes; but a functional `next` replaces its relational `step`/`trace`/`reach` |
| pcode-lean | whole registers as fields; one definition per instruction; native differential tests; the AF gap | yes |
| isla-lean | cut-point (`walk`) proofs are the easier style | yes: facts at cuts only |
| s2n-bignum (HOL Light) | `MAYCHANGE` frames, `nonoverlapping`, folded `bytes64` reads | `unchanged`, `disjoint`, `load64` |
| s2n-bignum | `bytes_loaded s pc code` as a precondition, so stores into code are visible | not yet; code is fixed at reflection |
| s2n-bignum | `ensures` is total correctness through `eventually` | not yet; partial correctness only |
| s2n-bignum | views such as `bignum_from_memory (a, n)` | next, with a recursive `load_n` over `Int` |
| HOL4 decompilation into logic (Myreen) | derive a tail-recursive function per loop together with its equivalence theorem, then reason about the function | next: AutoCorres-style lifting of a block graph to `kd.define` recursion |
| seL4 binary verification (PLDI'13; SydTV-GL, seL4 Summit 2025) | binary and C both become a small CFG language (GraphLang), and an SMT-backed simulation proof connects them | the block graph is that language. With `contrib.cbmc` reflecting the C side into the same logic, translation validation of C against its binary is a natural next target |
| IsaBIL (ECOOP 2025) | BAP's BIL as an IR inside Isabelle/HOL | the same "IR in the logic" idea; pcode2 reflects instead of embedding |
| Islaris (PLDI'22) | Isla traces of Sail, one per instruction, verified in Coq/Iris | the Sail front end below |
| asmc | p-code to CBMC GOTO, ABI checks, C harness specs | asmc output plus `contrib.cbmc.reflect` is a second, independent p-code semantics, useful for cross-checking pcode2 |

I could not identify "OSS verify". If it names a specific project, it is
worth a look.

## Sail

Sail is the reference, and the AF gap shows why: SLEIGH gets
`add; lahf` wrong on x86. The question is how to reach Sail from Python.

| Route | Symbolic? | From CPython? | Status |
| --- | --- | --- | --- |
| Isla (`isla-footprint`, Rust) | yes, per instruction | as a subprocess today (sail_graham) | 0.74 s per instruction, mostly reloading the IR in each process. Links `libz3` dynamically |
| Isla as a Python extension (PyO3 + maturin) | yes | yes | does not exist; see below |
| Pydrofoil `_pydrofoil` | no | no: PyPy only, built from source | concrete stepping, registers and memory |
| softcore-rs (Sail to Rust, Miralis) | no | would need PyO3 | a subset of RV64, on crates.io |
| Sail `--lean`, `-c`, `-smt` backends | `-smt` checks properties only | no | whole-ISA Lean output is impractical to prove through (sail-lean-compare) |
| A Jib interpreter in Python | yes | yes | Isla reimplemented; too large |

The clean road is a `kdrag-isla` wheel, the same shape as `kdrag-cbmc`:

1. **PyO3 bindings over `isla-lib`.** `Arch.load(ir)` loads the model once.
   `arch.footprint(opcode, pc)` then returns traces, using the logic that
   `src/footprint.rs` (about 740 lines) now keeps inside the binary.
   Instructions take milliseconds instead of 0.74 s each.
   `isla-client`'s socket server shows the model can stay resident.
2. **z3.** Either statically link it through `z3-sys`, or point at the
   `libz3` that the `z3-solver` wheel already ships. The C API is stable,
   so the second keeps the wheel small.
3. **Models.** `rv64d.ir` is 15 MB as text and 1.2 MB with xz. RV32/RV64
   can ship inside the wheel, or as a pinned, checksummed download as
   sail_graham does now. AArch64 (armv9p4) is larger and fits the
   download route.
4. **A second front end.** sail_graham's replay already turns a trace into
   z3 terms. Give that result to the same `Instruction`/`Block`/`next`
   construction, and `prove_never_fails` works unchanged on Sail semantics.
   The per-instruction SLEIGH-against-Sail check becomes one z3
   equivalence between two definitions, under a register-name map
   (`x10` ↔ `a0`).

The fallback is shipping the `isla-footprint` binary in a wheel, as
kdrag-eprover does. Maturin's `bindings = "bin"` handles that, but each
call still pays the model load.

## Next steps, roughly by value

Judged by whether it makes proofs shorter, faster or more scalable:

1. **Memory with symbolic offsets.** Read-over-write lemmas are now
   default hints (`memory.lemmas`). z3 instantiates them modulo the
   equalities in the facts, so the inline-call test needs no memory hints
   (0.8 s, down from 2.3 s with three hand-written instances). The disjoint
   lemma's proof splits the bit-vector arithmetic from the arrays: 0.05 s
   instead of 1.6 s. A syntactic rewriter did not work, because memory
   terms are equal to stores only through hypotheses. Still open: a store
   and a load whose offset is symbolic, as in a buffer loop like
   `fill_u64`. There the pattern `a + d` does not match, and an instance
   is needed. The test for that is item 3.
2. **Calls by contract**, only once a callee has a loop or is reused.
   Loop-free callees already inline through the cut machinery, needing
   only a fact per return site (`test_prove_x86_calls_inline`, 0.6 s).
   A looping callee's invariant would have to cover every call context;
   a contract proves it once. It needs a composition argument, either
   total correctness or the callee's invariant over its intermediate
   states, so it is not small.
3. **A memory example from `gcc -O2`.** `fill_u64`, a loop unrolled twice,
   reflects already. Its proof needs quantified `load64` facts and
   `load_store_disjoint`.
4. **Total correctness.** A rank per loop head, like pcode-lean's `terminates`.
5. **`bytes_loaded`.** Code in memory as an opt-in guard on `next`.
6. **Isla front end** (above), and the SLEIGH-against-Sail differential.
7. **C against binary.** Simulation between a `contrib.cbmc` program and
   a `contrib.pcode2` program at matching cut points.
