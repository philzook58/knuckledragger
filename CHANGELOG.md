# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- Add `kdrag.bv`: `BV1` to `BV8`, `BV16`, `BV32`, `BV64` and `BV128` are bitvectors whose operators wrap as z3's do. They replace `Annotated[int, BitVecSort(8)]` in `smt.sort_of` and `kdrag.contrib.reflect2`, so Python and the definition agree on overflow. In reflected code an int literal is a bitvector only as an operand, like `x + 1`. Elsewhere write `BV8(1)`. An int that does not fit is an error, and `BV8.wrap(n)` wraps it.
- `kdrag.contrib.reflect2` supports list comprehensions with one `for` over a list, and `any` and `all` of a list. They become the functions of `kdrag.contrib.seq`.
- `kdrag.contrib.reflect2` supports string literals, and strings as arguments of `agrees` and `term`.
- Add `kdrag.contrib.seq`: `map`, `filter`, `foldl`, `any`, `all` and `range` on sequences, and lemmas about them for each element sort, like `filter_append(T)`. Some of them time out at z3's `RoundingMode` (#353).
- Add `kdrag.definitions.register_code_definition`, which makes `kdrag.contrib.wasm` compile a function from a proved equation instead of its definition, like Isabelle's `[code]`. `kdrag.contrib.seq` registers one that makes a `range` by its two halves, so long ones no longer trap.
- `kdrag.contrib.wasm` compiles `SeqMap`, `SeqMapI`, `SeqFoldLeft` and `Contains`.
- `kdrag.contrib.wasm` compiles `Char` and string literals. `Char` terms compare with one-character Python strings (`"0" <= s[i]`).
- `kdrag.contrib.reflect2.reflect` takes the sorts from the annotations of the function: `@reflect` on `def f(n: int) -> int`, not `@reflect(Int, Int)`. A named union of dataclasses, like `type Expr = Num | Add`, is a datatype. Any other dataclass is a struct. `sort_of` gives the sort of a type.
- `kdrag.contrib.reflect2` supports `T | None`, as `kd.OptionSort`. `if x is None` and `match` with `case None` give the `T`, and `d.get(k)` on a dict is a `T | None`.
- Add `kdrag.contrib.nitpick.nitpick(thm)`, which looks for a counterexample and proves it.
- Add `kd.Fun(thm, lambda x, y, goal: ...)`, a term-style ∀-introduction like Lean's `fun`: each parameter but the last opens one binder, the last receives the remaining goal, and the lambda returns its proof. It replaces the unexported `tactics.forallI`.
- Add term-style methods on statements: `thm.by(l1, l2)` for `prove(thm, by=[l1, l2])`, `thm.exact(pf)` for `exact(thm, pf)`, and `thm.fun(cb)` for `Fun(thm, cb)`, also usable as a decorator.

### Removed

- Remove the `KNUCKLE_SOLVER` environment variable, `config.solver`, `smt.solver` and `smt.Z3Solver`. Neither cvc5 nor Vampire worked as the default solver. `prove(..., solver="cvc5")` still picks a solver for one call. Use `smt.Solver` for z3.

### Changed

- `kd.Inductive` is now `smt.Datatype`, without the unused `auto_fresh=`. Every datatype refuses a name that is taken and has induction (`x.induct`, `l.induct(x)`), also those made with `smt.Datatype` and `smt.CreateDatatypes`. Reusing the name of an `smt.Datatype` could prove `False`, because z3 replaces the first datatype. `kdrag.kernel.Inductive` is gone.
- `kdrag.smt` has no type variables or polymorphic datatypes: `DeclareTypeVar`, `CreatePolymorphicDatatype` and `Datatype.create_polymorphic` are `None`, and `'a` is not a sort in the Lean-like syntax. `kd.prove` could prove `False` with a type variable in the goal.
- Move the original `reflect` to `kdrag.contrib.junk_drawer.reflect`, and remove its aliases `kd.symdef` and `kd.struct`. Use `kdrag.contrib.reflect2`.
- Move `kdrag.solvers.sympy` to `kdrag.contrib.junk_drawer.sympy`. The proof state methods `symp`, `esolve` and `solve` are now its functions `goal_simplify`, `goal_solve_exists` and `goal_solve`.
- BitVecs are signed ints in `kdrag.contrib.reflect2` and `kdrag.contrib.wasm`, as `<` and `>>` already were. Arguments, results and literals are from `-2**(n-1)` to `2**(n-1) - 1`, and another int is an error instead of wrapping.
- `kd.define` checks recursive definitions: the first argument must decrease in recursive calls, or the new `decreases=` must, unless every call is a tail call. `by=` gives lemmas for this check, and `admit=True` skips it. A symbol can no longer be defined after another definition used it, and a definition can no longer use a `RecFunction`.
- Certificates (`kdrag.contrib.cert`) load definitions in dependency order, and proofs with a single `by`. Admitted proofs and definitions with `decreases=` or `by=` cannot be serialized.
- `kd.define` refuses names that contain `!`, which are reserved for fresh symbols. Defining a constant that `herb` or `obtain` had returned could prove `False`.
- `kernel.make_unfolding` requires the arguments of `f` to be exactly the binders. It accepted `ForAll([n], f(n, n) == 1)`, and unfolding `f(5, 3)` with it could prove `False`.
- `kernel.define` follows the constants and functions made by `obtain`, `herb` and `choose` into the formula they were chosen for. If `c` was chosen to be `f(0) + 1`, defining `f(n) == c` proved `False`.
- `kernel.ext` no longer uses an overloaded `==`, which could make it prove `False`.
- Prove continuity for the power-series sine and cosine in `kdrag.contrib.analysis`. Move the legacy real arithmetic wrappers and arithmetic abstraction to `kdrag.contrib.junk_drawer.theories.real.arithmetic`. Core real proofs use pointwise arithmetic.
- Keep the least-upper-bound axiom in `kdrag.real.rset` and share it with `kdrag.real.completeness`. Move the other explicit real axioms and their dependent proofs to `kdrag.contrib.junk_drawer.theories.real.axioms`. The symbol declarations and definitions are available from `kdrag.real`.
- Move integer arithmetic and induction to `kdrag.int`, the core real-number theories to `kdrag.real`, and the base ZF theory to `kdrag.zf`. The remaining theories, including the supplementary real modules, live under `kdrag.contrib.junk_drawer.theories`. P-code's bit-vector memory and population-count helpers live in `kdrag.contrib.pcode.bitvec`.
- Move `FreshVar`, `FreshVars`, `generalize`, `ForAllI`, and `substitute_fresh_vars` out of the kernel into `kdrag.contrib.junk_drawer.freshvar`, and remove `Proof.forall`. State the ∀ first with `thm.by` or `thm.fun`. `herb` + `generalize` over a FreshVar in the herbed formula derived `False`; `obtain` no longer makes skolem functions of free schema variables.
- Add `kd.tactics.choose_fun(vs, ex)` for definitions by choice, proved from kernel rules without a solver call. `rseq.lim`, `zf.pick`, `contrib.analysis.integral`, and the choice helpers in `contrib.analysis` use it.
- `herb` and `obtain` name their constants `x!herb{hash}` / `x!obtain{hash}` from z3's structural hash of the formula, instead of a global counter. The hash ignores binder names and AST ids, so the same goal opens to the same names regardless of what ran before. Alpha equivalent formulas share constants; a reused name for a formula that is not alpha equivalent raises. `utils.alpha_eq` now compares binder sorts.

### Fixed

- Induction over a datatype or sequence that contains a sort with a `wf` predicate could prove `False`. The cases assumed `wf` and the conclusion did not.
- `kd.full_simp` and `kd.simp` stopped after a pass that unfolded a definition if z3 had nothing to simplify in the result, so `full_simp` sometimes had to be called twice. `full_simp` also takes `max_iter`, since a recursive definition on a symbolic argument can unfold forever.

### Removed

- Remove `kd.QForAll` and `kd.QExists`. Use `smt.ForAll` and `smt.Exists`, which take the same arguments.
- Remove `kd.notation.wf`, `ExprRef.wf`, the `pred=` argument of `kd.Struct` and `kd.NewType`, `smt.well_formed` and `kdrag.int.NatI`. Write the hypothesis out, or use a predicate as the sort: `smt.Const("n", kd.NatP)`.
- Remove the duplicate `theories.real.analysis` module. The real-number library already defines open balls and open sets.

## [0.5.0] - 2026-12-06

### Added

- Add `kdrag.suggest` for lemma suggestions, improve proof-search output, and explain failed proof attempts with the goal and candidate lemmas.
- Add an in-browser JupyterLite session for replaying documented proofs.
- Add real Cauchy criteria, the Banach fixed-point theorem, and `kdrag.contrib.analysis.all` for convenience imports.

- `ProofState.obtain(formula, by=...)` proves an existential, as `have` does, then opens it. Without keyword arguments the formula must be in the context, as before.
- Add `contrib.analysis` proofs of real function limit uniqueness and derivative rules for constants, identity, addition, scalar multiplication, continuity, and composition.
- Add `contrib.analysis.rseq.lim_lemma` to compose sequence-limit rules, including arithmetic expressions in an index and the known limit of `1/n`.
- Add `kdrag.contrib.analysis.integral`: the gauge (Henstock-Kurzweil) integral, Cousin's lemma, uniqueness of integrals, and the fundamental theorem of calculus in `kdrag.contrib.analysis.ftc`.
- Add `ProofState.replace_goal`, `push_goals`, and `is_done`; tactics use them instead of mutating `goals` directly.
- Add `finsum_sub`, `finsum_diff` (telescoping), and `abs_finsum_le` in `contrib.analysis.finsum`.
- Add `kdrag.contrib.zf`: exploratory ZF set theory following Halmos' *Naive Set Theory* §1–25, with a reading guide in `src/kdrag/contrib/zf/README.md`. It covers von Neumann ω, the Peano axioms and the recursion theorem; arithmetic and order on ω; finite sets and Schröder-Bernstein; well orders and transfinite recursion; ordinals, the counting theorem, Burali-Forti, and ordinal addition, multiplication, subtraction and exponentiation; choice, Zorn's lemma and the well-ordering theorem; countable sets, cardinal arithmetic and cardinal numbers. `cls` bridges to class-style set theory (ZFC_in_HOL's `elts`), and `nat_int` relates ω to z3's `Int`.
- `contrib.zf.axioms` holds every axiom `contrib.zf` adds: infinity, Replacement over HOL functions, definite description (`the`), and Halmos' axiom of choice. There is no Foundation and no global-choice `pick`. `tests/test_zf_contrib.py` checks which modules may depend on each axiom; for example, Schröder-Bernstein and cardinal arithmetic stay choice-free.
- Add z3 reproducers `examples/repros/zf_*` for the seed- and state-dependent instabilities found while developing `contrib.zf`.

### Changed

- `define` returns a function declaration, including for zero-argument definitions. Use `define_const` for a constant expression.
- Use `intro` for one premise and `intros` for an implication chain.
- Require `z3-solver >= 5.5.0`. Z3 5.5 replaces the sequence solver with `theory_nseq`; `examples/sbv/tree.py` now instantiates `reverse.defn` by hand, and `theories.real.rset.exists_is_glb_of_bdd_below` builds `-A` once (#138).
- `ProofState.rw` beta normalizes the rewritten formula, as `unfold` does (`beta=False` to opt out), so rules like `x ∈ sep(A, P) == (x ∈ A ∧ P[x])` leave no `(λy. ...)[x]`. Drop `l.beta()`/`l.simp()` calls that only did this; they now raise as no-ops.
- `ProofState.obtain` now returns `(witness, fact)` or `(witnesses, fact)` for multiple binders. Use `witness, _ = l.obtain(h)` when the witness alone is needed.
- Use one `contrib.analysis.deriv.has_deriv_at(f, a, p)` definition via the punctured difference-quotient limit. Prove the remainder estimate as `has_deriv_at_iff_remainder`; rename the former `has_diff_at` rules accordingly.
- Order `contrib.analysis.rseq.has_lim_smul` binders as scalar, sequence, limit for composition by `lim_lemma`.
- Move `contracts`, `hypothesis`, `property`, `tele`, and `termination` from `kdrag` to `kdrag.contrib.junk_drawer`. Move `modal` and `refine` to `kdrag.contrib`.

### Removed

- Remove `ProofState.copy`, `abort`, and the `goals` attribute. With nested `with l:` scopes the goal stack is internal; use `l.top_goal()` or `l.is_done()`.
- Remove TPTP4X support: `kdrag.solvers.tptp2smt`, its test, and the TPTP4X/JJParser build in `install.sh`.

### Known issues

- Function declarations hidden in operator parameters can evade the self-reference check in `define_simple` ([#162](https://github.com/philzook58/knuckledragger/issues/162)).
- Name capture and collisions in SMT-LIB output can affect proof soundness with external solvers ([#116](https://github.com/philzook58/knuckledragger/issues/116)).

## [0.4.0]

### Added

- Add continuity and limit lemmas for real functions, and a nonnegativity theorem for limits of real sequences.
- Add theorem search to the documentation, with pretty-printed statements and links to source.
- Add `pretty_expr`, `pretty_goal`, and custom infix registration. `PTheorem` uses the compact goal printer for proof development.
- Add solver-free `exact(statement, proof)` with universal instantiation, shared by the `exact` tactic.
- Accept `"z3"`, `"cvc5"`, `"vampire"`, and `"eprover"` as solver names in `prove`.

### Changed

- `ForAll(xs, p, q, r)` now means `∀ xs, p → q → r`. Write `ForAll(xs, And(p, q), r)` when a tactic needs a single conjunctive premise.
- `have` returns the introduced formula. `specialize` can apply terms and premise evidence in one call, starting from a hypothesis or a proof.
- The sequence predicate `has_lim` now requires its cutoff witness to be nonnegative.
- Require Z3 5.3.3 or newer, and install packaged E prover and Vampire through the `solvers` extra. Improve external prover translations and add macOS CI coverage.

### Fixed

- Fix chained proof application and print binary `Distinct` as `≠` in the pretty printer.

### Removed

- Remove the `forward` tactic. Use `specialize` with the implication and its premise.

## [0.3.0] - 2026-05-07

- Published version 0.3.0 to PyPI.

## [0.1.3] - 2025-11-16

- Initial release. Project has been developed since 2024-01-01

[Unreleased]: https://github.com/philzook58/knuckledragger/compare/v0.5.0...HEAD
[0.5.0]: https://github.com/philzook58/knuckledragger/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/philzook58/knuckledragger/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/philzook58/knuckledragger/releases/tag/v0.3.0
[0.1.3]: https://github.com/philzook58/knuckledragger/releases/tag/v0.1.3
