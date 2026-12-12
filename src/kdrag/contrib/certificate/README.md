# Lean certificates

Export a development and check it without Python, Z3, or a proof cache.
Generation is opt-in and does not invoke a solver or run Lean.

```python
import kdrag as kd
from kdrag import smt
from kdrag.contrib import certificate

x = smt.Int("x")
inc = kd.define("inc", [x], x + 1)
lemma = kd.Lemma(smt.ForAll(x, inc(x) > x))
a = lemma.fix()
lemma.auto(by=[inc.defn])
proofs = {"increases": lemma.qed()}

print(certificate.lean(proofs, mode="direct"))
certificate.project("example-cert", proofs, mode="steps")
```

`project` creates a new directory. It refuses to overwrite an existing one.
With Elan and Bubblewrap installed, prepare the manifest from the trusted
project configuration, then check the solution in a clean project.

```sh
cd example-cert
lake update
lake comparator --paranoid
```

The project pins Lean 4.35.0. Real arithmetic also needs Mathlib v4.35.0.
For a quick local check of your own core-only source, use `lean Solution.lean`.
Only the comparator checks the solution against the separate challenge.
[Lake's documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
describes its sandbox, trusted configuration and external kernels.

## What to trust

Review the **statement** in `Challenge.lean`, including definitions and
assumptions. The exporter is an unverified translator. A proof of the wrong
statement can pass every checker. Freeze the reviewed challenge, comparator
configuration, toolchain, Lake configuration, manifest and dependencies.
Give the AI only `Solution.lean` to repair. Check that file in a clean copy of
the trusted project, with no preexisting build artifacts. Never accept a
replacement challenge or configuration from the proof author.

The challenge's `sorry` placeholders specify the problems. The solution
must discharge them. The comparator permits only `propext`, `Quot.sound`
and `Classical.choice`. It checks each requested `KDrag` theorem against
the challenge. It cannot certify that the Python kernel or Z3 is sound.

Pass hypotheses explicitly, for example
`certificate.lean({"result": pf}, assumptions={"assoc": assoc})`.
Use the same proof objects used in the derivation. Every listed assumption
becomes a premise of every exported theorem. Choose the list carefully.
The exporter refuses unlisted axioms, admissions, open proofs, recursive
definitions and escaping choice witnesses. Unsupported constructs raise
exceptions. Failure of Lean automation leaves a Lean diagnostic to repair.

- `mode="direct"` emits only a `grind` attempt after introducing definitions and hypotheses.
- `mode="steps"` emits shared local lemmas in dependency order per theorem.
  It reconstructs logical steps and choice witnesses, and asks Lean to
  reprove solver steps in the available context. It does not replay Z3 internals.
- `mode="auto"` tries the short proof first with the recorded steps as fallback.
  A direct success can bypass incorrect intermediate claims. Use steps mode
  to exercise the reconstruction.

The supported fragment includes propositions, equality, quantifiers, nonempty
uninterpreted sorts, functions, integer and real arithmetic, conditionals,
unary array reads and lambdas. Symbols get unique names and bound variables
use de Bruijn indices. Nonrecursive definitions are local to the theorem
statement. General division, array updates, datatypes, induction, bitvectors
and set operations are outside this fragment.

## Optional declaration export

For a trusted local project, run the following from the repository root.
The export helper runs Lake directly and executes project code. Keep untrusted
solutions in Lake's sandbox.

```sh
python tools/export_certificate.py example-cert
cd example-cert
lake comparator --paranoid --challenge-from-export Challenge.ndjson \
  --solution-from-export Solution.ndjson
```

The recipient needs the trusted challenge export, comparator configuration and
toolchain. Only the solution export comes from the prover. This rechecks proof
terms without running tactics. Exports include transitive dependencies and can
be substantially larger than the Lean source.

## Solver diagnostics

```python
from kdrag.contrib.certificate import replay

step = kd.prove(x + 1 > x)
print(replay.smt2(step))
replay.cvc5(step)  # requires the cvc5 executable on PATH
```

This checks one call under its recorded premises. The diagnostic rejects
unparseable or structurally changed Z3 output before running cvc5, including
ambiguous names from [Z3 issue 12017](https://github.com/Z3Prover/z3/issues/12017).
A conservative rejection can occur for equivalent serializations. Replay
still depends on Z3's parser and cvc5's interpretation of the query.

For a directory of trusted single-query SMT files, run
`python tools/bench_certificate.py DIR` with the pinned Mathlib environment
on `LEAN_PATH`. This measures translation and reproof of the saved assertions
only. Run from a source checkout with `PYTHONPATH=src` or install the package.
