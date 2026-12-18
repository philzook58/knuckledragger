# Checking analysis proofs in CI

The [certificate workflow](../.github/workflows/certificates.yml) runs on pull
requests and pushes to main. The export job loads every Python proof listed in
[comparator.json](analysis/comparator.json) and replays its dependencies in
`steps` mode. For example, `KDrag.cont__has_lim_at_unique` selects
`kdrag.contrib.analysis.cont.has_lim_at_unique`. Missing proofs, unsupported
steps and differences from the committed challenge fail the job.

A fresh runner receives only `Solution.lean` from the exporter. It uses the
committed Lake project and `lake comparator --paranoid` to compare every
target against [Challenge.lean](analysis/Challenge.lean), check the allowed
axioms and replay the proofs with Lean and the bundled external kernels.
The challenge uses `sorry` to specify goals. The solution must prove them.
No Mathlib, Python, Z3 or solver cache is needed for verification.

## Run locally

From the repository root, choose a new output directory. With uv, Elan
and Bubblewrap installed on Linux, run

```sh
uv sync --locked --no-dev --python 3.12
uv run --no-sync python tools/ci_certificates.py build/analysis-cert
diff -u certificates/analysis/Challenge.lean build/analysis-cert/Challenge.lean
cp certificates/analysis/{Challenge.lean,comparator.json,lean-toolchain,lakefile.toml,lake-manifest.json} build/analysis-cert/
(cd build/analysis-cert && lake comparator --paranoid)
```

To verify a downloaded artifact without executing Python, copy the trusted
`certificates/analysis` directory to a fresh location, place only the downloaded
`Solution.lean` inside it and run `lake comparator --paranoid` there.

## Review and extend coverage

Review changes to the target list, challenge, toolchain, configuration and
workflow as changes to what CI trusts. The check establishes the Lean
statements. It does not certify the Python translator or the correspondence
with the intended mathematics. Here ℝ ranges over linearly ordered fields.
See the [translation notes](../src/kdrag/contrib/certificate/README.md)
for the semantics of operations and definitions.

To add a proof, add `KDrag.module__attribute` to the target list. Generate
a fresh project, review the challenge diff and copy the reviewed
`Challenge.lean` into `certificates/analysis`. Run the check again. Keep the
generated solution and build products out of Git. The broader inventory in
`tools/analysis_certificates.py` is a diagnostic and never updates CI coverage.

## Replay solver calls separately

Run `uv run --no-sync python tools/ci_certificates.py --smt build/analysis-smt`
after the sync above, with cvc5 on PATH. The separate SMT job uses the same
targets and writes one standalone SMT-LIB file for each distinct recorded
solver step. It runs the Z3 executable on every file and cvc5 on the files
in `both/`. The `z3/` group covers array lambdas, array maps, Z3 set
operators and real division with a nonliteral denominator. These involve
solver-specific syntax or potentially expensive nonlinear reasoning.
The selection happens before execution. Each required solver must return
exactly `unsat` within 15 seconds per file.

Download the `analysis-smt` artifact to inspect or replay individual calls.
Each asks whether the listed premises and the negated conclusion are
inconsistent. This can catch serialization or solver disagreements, but
does not establish the premises or check the intervening proof rules.
