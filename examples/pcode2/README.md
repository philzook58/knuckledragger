# P-code proof examples

Each `*_spec.py` compiles its C source, reflects the binary with
`kdrag.contrib.pcode2`, and states one theorem. The statement says what a
caller sees, in the style of s2n-bignum: `subroutine` (the call returns
with the stack and callee-saved registers restored), `arguments`
(`C_ARGUMENTS`), and memory clauses such as `memory.only_changed`
(`MAYCHANGE [memory :> bytes(a, n)]`). Cuts, invariants and hints live in
the matching `*_proof.py`, which returns a `kd.Proof` that `main` checks
against the statement.

- [fill_u64](fill_u64_spec.py), with [proof](fill_u64_proof.py): gcc
  `-O2` unrolls the loop twice. The proof's invariant uses a closed form of
  the partly filled memory.

From the repository root, on x86-64 Linux with gcc:

```sh
python -m examples.pcode2.fill_u64_spec
```

This prints the theorem, after about 10 seconds.
