# P-code proof examples

Each `*_spec.py` compiles its C source, reflects the binary with
`kdrag.contrib.pcode2`, and states one theorem. The statement says what a
caller sees, in the style of s2n-bignum: `subroutine` (the call returns
with the stack and callee-saved registers restored), `arguments`
(`C_ARGUMENTS`), and memory clauses such as `memory.only_changed`
(`MAYCHANGE [memory :> bytes(a, n)]`). Cuts, invariants and hints live in
the matching `*_proof.py`, which returns a `kd.Proof` that `main` checks
against the statement.

- [fill_u64](fill_u64_spec.py), with [proof](fill_u64_proof.py): the spec
  is a model, `fill`, the C loop as a function on memory: the call returns
  with memory `fill(m0, a, n, v)`. [fill_u64_model](fill_u64_model.py) proves
  what `fill` means, without the machine: every word is `v`, and nothing
  outside the buffer changes. gcc `-O2` unrolls the loop twice; the proof's
  invariant is the model after the words stored so far, and a pass is two
  more words of `fill` (`fill_pass`).
- [copy_u64](copy_u64_spec.py), with [proof](copy_u64_proof.py): the spec is
  the model `copy`, which reads each word from memory as the loop has left
  it, so it also covers overlapping buffers and the spec needs no
  source/destination disjointness. [copy_u64_model](copy_u64_model.py) proves
  the familiar reading when they don't overlap: `d` ends as `s` was.

The models share [words](words.py): the address arithmetic of one more word,
and the `Int2BV` lemmas that let induction on a word count go through `Int`.

A precondition that no state meets makes any spec provable, so
`tests/test_pcode2.py` runs each spec on concrete calls
(`test_fill_u64_spec_on_a_buffer`, `test_copy_u64_spec_on_buffers`): `requires` holds, and the run returns
with `ensures`.

From the repository root, on x86-64 Linux with gcc:

```sh
python -m examples.pcode2.fill_u64_spec
python -m examples.pcode2.copy_u64_spec
```

Each prints its theorem, after a few seconds.
