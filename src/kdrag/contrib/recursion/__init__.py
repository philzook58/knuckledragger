"""
Inductive relations and recursive functions, each proved and by axiom, with the same API.

- `indrel.define_indrel(name, xs, body)`: the least relation with `f(xs) == body(f)`,
  defined with `define` and proved by Knaster–Tarski. No axioms.
- `indrel_axiom.define_indrel(name, xs, body)`: the same theorems, asserted after a
  syntactic positivity check.
- `funrec.define_rec(name, xs, retsort, body, measure)`: the function with
  `f(xs) == body(f)`, proved from approximations below the measure and `kernel.choose`.
- `funrec_axiom.define_rec(name, xs, retsort, body, measure)`: the same equation,
  asserted after a syntactic walk checks that each recursive call decreases the measure.

The proved versions trust only `define` and `kernel.choose`, and check monotonicity and
decrease semantically, so they also accept bodies like `Not(Not(f(x)))` or a recursive
call in a condition. Defining is about ten times slower than by axiom.
"""
