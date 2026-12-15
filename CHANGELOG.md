# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- Add `kdrag.contrib.float`, a Flocq-style theory of radix-2 floating and fixed point: rounding relations, `FIX`/`FLX`/`FLT` formats, the nearest-rounding error bounds (`relative_error_N_FLX`, why3 `round_bound_ne`), Sterbenz's lemma, existence of roundings in FLX/FLT, Fast2Sum and 2Sum (`eft.fast2sum`, `eft.twosum`), float programs as rounding relations (`prog`) with the Toccata approximated cosine (`cosine.my_cosine`), the multiplication error and TwoProduct with FMA (`eft.mult_error`, `eft.two_prod_fma`), error bounds for both branches of Kahan's discriminant (`discriminant`), Higham's recursive summation bound with gamma_{n-1} (`summation`), summation in any order with gamma_D for tree depth D (`anysum`, merges on an array of slots), the inner-product bound gamma_n |x|^T|y| (`dot`), and bit-vector fixed-point add/multiply proved to be exact or correctly rounded.
- Add `solvers.BitwuzlaSolver` and `prove(..., solver="bitwuzla")` through the `bitwuzla` Python bindings. On floating-point problems it is several times faster than z3. `bitwuzla`, `numpy`, `gmpy2`, `gfloat`, and `ml_dtypes` join the `solvers` extra.
- Add `kd.Fun(thm, lambda x, y, goal: ...)`, a term-style ∀-introduction like Lean's `fun`: each parameter but the last opens one binder, the last receives the remaining goal, and the lambda returns its proof. It replaces the unexported `tactics.forallI`.
- Add term-style methods on statements: `thm.by(l1, l2)` for `prove(thm, by=[l1, l2])`, `thm.exact(pf)` for `exact(thm, pf)`, and `thm.fun(cb)` for `Fun(thm, cb)`, also usable as a decorator.

### Changed

- Prove continuity for the power-series sine and cosine in `kdrag.contrib.analysis`. Move the legacy real arithmetic wrappers and arithmetic abstraction to `kdrag.contrib.junk_drawer.theories.real.arithmetic`. Core real proofs use pointwise arithmetic.
- Keep the least-upper-bound axiom in `kdrag.real.rset` and share it with `kdrag.real.completeness`. Move the other explicit real axioms and their dependent proofs to `kdrag.contrib.junk_drawer.theories.real.axioms`. The symbol declarations and definitions are available from `kdrag.real`.
- Move integer arithmetic and induction to `kdrag.int`, the core real-number theories to `kdrag.real`, and the base ZF theory to `kdrag.zf`. The remaining theories, including the supplementary real modules, live under `kdrag.contrib.junk_drawer.theories`. P-code's bit-vector memory and population-count helpers live in `kdrag.contrib.pcode.bitvec`.
- Add `contrib.analysis.cos.cos_bound` (Mathlib `Real.cos_bound`).
- `GappaSolver` prints rounding markers registered in `gappa.rounding_ops`, unary minus, and constant-left comparisons; it finds `gappa` on the PATH, writes to a temporary directory, and `bound` returns exact `(lo, hi)` fractions.
- Move `FreshVar`, `FreshVars`, `generalize`, `ForAllI`, and `substitute_fresh_vars` out of the kernel into `kdrag.contrib.junk_drawer.freshvar`, and remove `Proof.forall`. State the ∀ first with `thm.by` or `thm.fun`. `herb` + `generalize` over a FreshVar in the herbed formula derived `False`; `obtain` no longer makes skolem functions of free schema variables.
- Add `kd.tactics.choose_fun(vs, ex)` for definitions by choice, proved from kernel rules without a solver call. `rseq.lim`, `zf.pick`, `contrib.analysis.integral`, and the choice helpers in `contrib.analysis` use it.
- `herb` and `obtain` name their constants `x!herb{hash}` / `x!obtain{hash}` from z3's structural hash of the formula, instead of a global counter. The hash ignores binder names and AST ids, so the same goal opens to the same names regardless of what ran before. Alpha equivalent formulas share constants; a reused name for a formula that is not alpha equivalent raises. `utils.alpha_eq` now compares binder sorts.

### Removed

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
