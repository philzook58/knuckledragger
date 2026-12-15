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
- [fill_u64_tv](fill_u64_tv_spec.py), with [proof](fill_u64_tv_proof.py):
  translation validation, with the C source as the spec. The same binary
  returns with the memory of a run of the C function (reflected by
  `kdrag.contrib.cbmc`) that passes all of CBMC's checks. The invariant
  says where that run is: at its loop head after `k / 8` iterations, with
  the binary's memory as its heap. A pass of the unrolled loop is two C
  iterations.

From the repository root, on x86-64 Linux with gcc:

```sh
python -m examples.pcode2.fill_u64_spec
python -m examples.pcode2.fill_u64_tv_proof
```

Each prints its theorem, after about 10 seconds.
