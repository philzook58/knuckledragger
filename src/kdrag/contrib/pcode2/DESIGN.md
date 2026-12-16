# contrib.pcode2 design notes

## Shape

The shape follows `contrib.cbmc`: the front end produces ordinary
definitions, proofs state facts at program points, and z3 discharges small
queries per block.

**Functional, not relational.** Each instruction and block is a function
`State → State` plus a fault predicate, and the program is `next(s)`, which
stutters on halted states. P-code is deterministic, so a function is the
honest model, and substitution is what z3 is good at. The first version had
a relational `step(s, t)` with traces over sequences, as `contrib.cbmc`
does. `next` and `run(n, s)` made the code shorter and the proofs faster:
the invariant lifts to every `run(n, s0)` by plain induction on `n`
(over every state it holds at, since `run` is tail-recursive: it takes its
first step first, so compiled code loops),
`meets_spec` has no `∃ trace`, and the one-cut `count64` went from 1.9 s to
1.3 s.

Nondeterminism (MMIO reads, interrupts, a `CALLOTHER` that havocs its
outputs) would become an input argument, `next(s, input)`, rather than a
relation. Because `next` stutters, `run(n, s)` cannot tell halting from a
self-loop that changes nothing, so `halted` is a separate definition.

**Whole registers as fields,** with sub-registers as slices, as in
pcode-lean. Goals read `s.RAX`, and arithmetic stays visible to z3. A
register-space byte array, as in `contrib.pcode`, gives neither.

**Invariants are cuts,** as in the asm_verify posts' `kd_cut` and
isla-lean's `walk`. The blocks between cuts get weakest preconditions over
the acyclic cut graph, and a proof from a cut makes one z3 call per trace
fragment.

## Where the ideas come from

- `contrib.cbmc`: per-block definitions, `meets_spec`, small local z3 calls.
- pcode-lean: whole registers as fields, one definition per instruction,
  native differential tests, and the AF gap.
- s2n-bignum: `ensures_subroutine`, `MAYCHANGE`, `nonoverlapping`, folded
  `bytes64` reads.
- The asm_verify posts: cuts, labels from `.o` files, bounded model checking
  first, and readable goals, the reason for reflecting rather than
  symbolically executing. refine_assembly's `bisim` against a high-level
  `step` was not taken: reflection already makes the low-level terms
  readable, and a second program costs more invariants than it saves.

## Sail

SLEIGH is wrong in places (x86's auxiliary carry), and Sail is the
reference. The road from Python is a `kdrag-isla` wheel, shaped like
`kdrag-cbmc`: PyO3 bindings over `isla-lib` that load a model once and
return an instruction's traces (`isla-footprint` spends 0.74 s per
instruction, mostly reloading the model). The traces would feed the same
`Instruction`/`Block`/`next` construction, so `prove_meets_spec` would work
unchanged on Sail semantics, and SLEIGH and Sail could be checked against
each other by one z3 equivalence per instruction.

## Next steps

1. Calls by contract, once a callee loops or is reused. Loop-free callees
   already inline through the cuts (`test_prove_x86_calls_inline`).
2. Total correctness: a rank per loop head.
3. `bytes_loaded`: code in memory, as an opt-in guard on `next`.
4. The Isla front end.
5. C against binary: a simulation between a `contrib.cbmc` program and a
   `contrib.pcode2` program at matching cut points, as seL4's binary
   verification (SydTV-GL) does.
