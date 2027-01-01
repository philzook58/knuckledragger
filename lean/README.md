# Lean proofs of kdrag's theorems

A second opinion on theorems that z3 proved. CI runs it. The Python package does not need it.

```bash
python tools/lean_statements.py
```

- `Statements.lean` is printed from the Python by `kdrag.contrib.lean` and not committed. It has the definitions and, for a theorem
  like `kdrag.int.add_comm`, a proposition `kdrag.int.add_comm.Statement`.
- `Proofs/` has the Lean proofs, written by hand. `theorem kdrag.int.add_comm` must prove the statement
  that Python prints now, or the check fails. Mark helper lemmas `private`.
- `Model.lean` has Lean definitions for symbols that kdrag declares without defining them.
- `Check.lean` compares proofs with statements, and prints each statement back as SMT-LIB.

What kdrag assumes with `kd.axiom` is printed as a statement to prove too. Lean never assumes it.
A theorem without a Lean proof is listed as open. That is not an error.

## What is checked

1. Lean proves every definition's equation as kdrag has it, so a recursive definition must have a solution.
2. Every statement and equation is read back from what Lean elaborated and compared with the z3 term, up to
   the names of bound variables. Asking z3 if the two are equivalent would be too weak: any two statements
   it can prove are.
3. The proofs use only Lean's standard axioms, so no `sorry` or `native_decide`.

What is trusted is Lean, and that the operators paired in `Check.lean` mean the same in both. Division is
printed only by a nonzero number, because `x / 0` is 0 in Lean and unspecified in z3.

To add a module, put it in `MODULES` in `tools/lean_statements.py`, and add a file to `Proofs/` that
`Check.lean` imports. Only `Int`, `Bool`, functions of one argument, and structures can be printed so far.
