"""
Arbitrary-width bitvectors as bit streams `Int -> Bool` (2-adic integers).

Conventions. Bit i of a stream is `x[i]`. Bits at negative indices are False
(`bitstream.wf`), like Rocq's `Z.testbit`, and negative numbers have all their
high bits True, like Python's `int`: `of_int(-1)` is `ones` and
`~x == -x - 1`. Shifting left by a negative amount shifts right.

The width is not part of the type. Every stream operation except the right
shift is causal, so the width-w operation is the stream operation followed by
`trunc(w, _)`, and an equation between streams of causal operations holds at
every width at once. This is the view of
Bhat, Stefanesco, Hughes and Grosser, where a width-w bitvector is the
w-prefix of a stream and the operations are synchronous circuits (`carry` is
the state of the adder).

Modules: `bitstream` for the type, the bitwise, shift and additive operations
and their laws, and `trunc`; `of_int` for the embedding of the integers
(`test_bit`); `reflect` for translating to and from z3's `BitVec(N)` at a
fixed width; `auto` for `bv_auto`, which decides identities of the causal
operations at every width by finding the reachable carry states.

References:

- Lean core `Init/Data/BitVec`: `BitVec.carry`, `adc`, `getElem_*` lemmas.
- Rocq `Z.testbit` (`Z.bits_inj`, `Z.shiftl`); stdpp `bv n` (`bv_wrap`).
- Isabelle `HOL/Bit_Operations.thy`: `bit`, `take_bit` on `int`.
- S. Bhat, L. Stefanesco, C. Hughes, T. Grosser. Certified Decision Procedures
  for Width-Independent Bitvector Predicates. OOPSLA 2025.
  https://doi.org/10.1145/3763148
- L. Rinaldi, J. Wickerson, S. Coward. A Multi-width Parametric Bitvector
  Equivalence Solver. CAV 2026. https://doi.org/10.1007/978-3-032-32519-8_20
"""
