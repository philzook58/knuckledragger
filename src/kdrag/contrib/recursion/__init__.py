"""
Inductive relations and recursive functions, without new axioms.

- `indrel.define_indrel(name, xs, body)`: the least relation with `f(xs) == body(f)`,
  defined with `define` and proved by Knaster–Tarski once z3 shows `body` monotone.
- `funrec.define_rec(name, xs, retsort, body, measure)`: the function with
  `f(xs) == body(f)`, built from approximations and `kernel.choose` once z3 shows the
  recursive calls decrease the measure.

With `axiom=True`, both run the same check and then assert the results, which is about
ten times faster. The proofs show that what they assert holds of a fresh symbol.
"""
