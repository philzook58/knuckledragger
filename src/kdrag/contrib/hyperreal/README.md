# Nonstandard analysis in Goldblatt order

This guide maps Robert Goldblatt's *Lectures on the Hyperreals* (GTM 188,
1998) to Knuckledragger. Beside each section it lists the two closest formal
developments: Isabelle's `HOL/Nonstandard_Analysis` (Fleuriot and Huffman)
and Mathlib's `Mathlib/Analysis/Real/Hyperreal.lean`. Use the section numbers
to read along. Entries marked *planned* are not written yet; see
[PLAN.md](PLAN.md).

The modules follow the book: `star` (ch. 2), `transfer` (ch. 4), `hyperreal`
(ch. 3), `nsa` (ch. 5), `hseq` (ch. 6), `hlim` and `hcont` (ch. 7), `hderiv`
(ch. 8) and `hint` (ch. 9).
The Isabelle file names are `StarDef`, `HyperDef`, `NSA`, `HSEQ`, `HLim` and
`HDeriv`.

## Encoding

- A hyperreal is represented by a real sequence `RSeq = Array(Int, Real)`
  from `kdrag.theories.real.rseq`. Goldblatt indexes by ℕ. We index by ℤ, so
  the existing sequence library and `eventually` apply directly. U contains
  every tail `{n | n > N}`, so the negative indices are negligible and the
  result is Goldblatt's *ℝ.
- Goldblatt's statement value [φ] = {n | φ(r_n)} (§3.4) is an index
  predicate `Lambda(n, φ(X[n]))` of sort `Array(Int, Bool)`. "[φ] ∈ F" is
  `U[…]`. Isabelle's `bool star` and `unstar` play the same role.
- Goldblatt's [r] = [s] is the predicate `heq(X, Y)`, not `==`. Ring
  identities still hold with `==` on representatives, because they hold
  pointwise.
- *f is `starfun(f, X) = λn. f[X[n]]` and *r is `star_of(r)`, the constant
  sequence `rseq.const(r)`.
- Names follow Goldblatt where Mathlib has none or would mislead. We say
  `limited`, not Mathlib's `¬Infinite`; Goldblatt §5.3 explains why "finite"
  and "infinite" mislead here. `st` and `is_st` follow Mathlib and Isabelle.
  Goldblatt calls the standard part the shadow, `sh`.

## Chapter 2. Large Sets (`star`)

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §2.2, cofinite sets as "large", and why that is not enough | `rseq.eventually(P)`: P holds past some N. It fails Goldblatt's test, since neither the evens nor the odds hold eventually. | the `sequentially` and `cofinite` filters | `Filter.atTop`, `Filter.cofinite` |
| §2.3, filters and ultrafilters | `is_free_ultrafilter(U)` for `U : Array(Array(Int, Bool), Bool)`, defined by the three facts below | locales `ultrafilter` and `freeultrafilter` in `Free_Ultrafilter.thy` | `Filter`, `Ultrafilter` |
| Fact 2.5(1): A ∩ B ∈ F iff A, B ∈ F | `U_and`: `U[P & Q] == U[P] ∧ U[Q]` | `eventually_conj_iff` | `Filter.inter_mem_iff` |
| Fact 2.5(3): the complement and union laws | `U_not`: `U[~P] == ¬U[P]`; `U_or`, `U_imp` and `U_iff` are derived; `U_const`: a statement not mentioning n is large iff true | `eventually_not_iff`, `eventually_disj_iff`, `eventually_imp_iff` | `Ultrafilter.compl_mem_iff_notMem`, `Ultrafilter.union_mem_iff` |
| Fact 2.5(5): a nonprincipal ultrafilter contains every cofinite set | `U_of_eventually`; `U_mono` (`P <= Q`) is Goldblatt's superset axiom | `freeultrafilter.le_cofinite` | `Filter.hyperfilter_le_cofinite`, `Nat.hyperfilter_le_atTop` |
| §2.6, Zorn's lemma; Theorem 2.6.1 and Corollary 2.6.2 | `exists_free_ultrafilter`, the package's only axiom; `U` is chosen from it with `kernel.obtain`. It can later become a theorem by porting `contrib.zf.zorn` (Halmos §16) to HOL sets. | `ex_max_ultrafilter`, `freeultrafilter_Ex`; `FreeUltrafilterNat = (SOME U. freeultrafilter U)` | `Ultrafilter.of`, `Filter.hyperfilter` |

## Chapter 3. Ultrapower Construction of the Hyperreals (`hyperreal`)

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §3.1, the ring ℝ^ℕ | `rseq.RSeq` with pointwise `+ - * /` | `nat ⇒ 'a`, lifted to `'a star` by the class instances in `StarDef.thy` | the ring instances on `Filter.Germ` |
| §3.2, Exercise 3.3, equivalence and congruence mod F | `heq`; `heq_equivalence`, `heq_congr`, both by `transfer` | `starrel`, `equiv_starrel`, `star_n_eq_iff` | `Filter.Germ.coe_eq` (`=ᶠ[l]`) |
| §3.4–3.5, statement values [φ] | index predicates `Lambda(n, …)`; `transfer.los` computes [φ] for a whole formula | `bool star`, `unstar`, `starP` | `Germ.LiftPred`, `Germ.LiftRel` |
| §3.6, Theorem 3.6.1, *ℝ is an ordered field | `hlt`, `hle`; `ordered_field`, one transferred sentence as in Goldblatt §4.5 | `hypreal = real star` (`HyperDef.thy`) | `Hyperreal` and its ordered-field instance |
| §3.7, Theorem 3.7.1, *r | `star_of`; `star_of_hom` | `star_of`, `hypreal_of_real` | the coercion ℝ → ℝ* |
| §3.8, ε and ω | `epsilon`, `omega`; `epsilon_pos_lt`, `lt_omega`, `omega_ne_star_of` | `epsilon`, `omega` (`HyperDef.thy`) | `Hyperreal.epsilon`, `Hyperreal.omega` |
| §3.9–3.12, *A and *f | `starset`, `starfun`; `star_of_ext` (Exercises 3.10(5), 3.12(1)) | `starset` (`*s*`), `starfun` (`*f*`), `Ifun` | `Germ.LiftPred`, `Germ.map` |
| §3.13, hypersequences | `hseq.starseq(a, N) = λn. a[N[n]]` for hyperintegers `N : Array(Int, Int)`. z3 functions are total, so partiality becomes an explicit hypothesis. | `starfun` on `nat`, `NatStar.thy`, `HyperNat.thy` | — |
| §3.14, *P | a defined predicate `U[λn. P(X[n], …)]` per relation | `starP`, `starP2` | `Germ.LiftRel` |
| §3.16, uniqueness under CH | not formalized | — | — |

## Chapter 4. The Transfer Principle (`transfer`)

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §4.1–4.4, the language L_ℝ and *-transforms | z3 formulas are the language. A star formula binds `Array(Int, T)` and its atoms are star predicates, any definition of the form `U[λn. …]`; star-valued definitions such as `+` or `starfun` are evaluated pointwise. | `unstar_term`, `transfer_unfold` | — |
| §4.5, the transfer principle | `transfer(G)` returns `⊢ G == G°`, G° the standard sentence; `by_transfer(G)` proves G from it | the `transfer` proof method | none; Mathlib proves each fact by hand through `Germ` |
| §4.6, Łoś's theorem | `los(G)` returns `⊢ G == U[λn. [G]]` by recursion on G. Goldblatt omits this induction; `los` carries it out for each formula: atoms by definition, ¬ ∧ ∨ → ↔ by Facts 2.5, ∃ by a chosen witness and ∀ by a chosen counterexample (`star.choice_seq`). | `transfer_not`, `transfer_conj`, …, `transfer_ex`, `transfer_all`; `eventually_all_iff` is the choice step | — |
| §4.7, extending transfer | Binders over `Array(Int, Set ℝ)` are internal sets and fit the same recursion. A binder over a standard sort raises `TransferError`, as does a sequence used other than at n. | `InternalSets`, `Iset` | — |

## Chapter 5. Hyperreals Great and Small (`nsa`)

These notions quantify over standard reals, so they are external. Proofs take
the standard quantifier by hand and transfer what remains.

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §5.1, infinitesimal and limited | `infinitesimal`, `limited`, with the Python helper `within(X, r)` for −r < X < r; `within_of_infinitesimal` | `Infinitesimal`, `HFinite` | `Infinitesimal`, `¬Infinite`, `infinitesimal_def` |
| §5.2, arithmetic of hyperreals | `infinitesimal_add`, `infinitesimal_neg`, `infinitesimal_mul_limited`, `limited_add`, `limited_mul`, `limited_of_infinitesimal`, `limited_star_of`, `infinitesimal_of_within_star` | `Infinitesimal_add`, `Infinitesimal_HFinite_mult`, `HFinite_add` | `Infinitesimal.add`, `Infinitesimal.mul` |
| §5.2 with §3.8 | `infinitesimal_epsilon`, `not_limited_omega` | `Infinitesimal_epsilon`, `HInfinite_omega` | `infinitesimal_epsilon`, `infinite_omega` |
| §5.4, Exercise 5.5(1), ≈ | `approx`; `approx_refl`, `approx_symm`, `approx_trans` | `approx` (≈), `approx_trans` | none; only `IsSt x r` against a real |
| §5.6, Theorem 5.6.1, shadows | `is_st`; `exists_is_st` takes the sup of the reals below X (`rset.exists_is_lub_of_bdd_above`); `is_st_unique` | `st_part_Ex`, `lemma_st_part_lub`, `st_unique` | `exists_st_of_not_infinite`, `isSt_sSup`, `IsSt.unique` |
| §5.6, Theorems 5.6.2–5.6.3, st as a homomorphism | `st`, chosen by `kernel.choose`; `is_st_st`, `is_st_add`, `is_st_mul`, `st_add_mul` | `st`, `st_add`, `st_mult` | `st`, `IsSt.add`, `IsSt.mul`, `st_add`, `st_mul` |
| §5.8, shadows imply completeness | *planned* | — | — |
| §5.10, the hypernaturals | `hseq.hilt`, `star_of_int`, `unlimited_int`, `omega_int`; `unlimited_omega_int`, `unlimited_int_of_gt` | `hypnat`, `HNatInfinite`, `whn` | — |

## Part II. Bridges to `contrib.analysis` (`hseq`, `hlim`, `hderiv`)

Each nonstandard notion is a characterization theorem about an existing
predicate, never a second predicate (see `CLAUDE.md` on `has_deriv_at`).
A theorem that `theories` or `contrib.analysis` already proves is re-proved
here only as a comparison, with the suffix `_ns`; the row names the standard
proof to read beside it. The ⇐
directions use ε as a hyperreal δ or ω as a hyperinteger cutoff, then
transfer "some bound works" back to ℝ.

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §6.1, Theorem 6.1.1, convergence | `has_lim_iff_approx`: `rseq.has_lim(a, L)` iff `a*(N) ≈ L` for every unlimited N | `LIMSEQ_NSLIMSEQ_iff` (`HSEQ.thy`) | `Hyperreal.isSt_of_tendsto` (one direction) |
| §6.3, Theorem 6.3.1, limit laws | `has_lim_add_ns`, `has_lim_mul_ns`: the limit is the shadow of each extended term, and shadows add and multiply (Theorem 5.6.2). Standard: `theories.real.rseq.has_lim_add`, `has_lim_mul`. | `NSLIMSEQ_add`, `NSLIMSEQ_mult` | — |
| §6.4, Theorem 6.4.1, ⇒ | `limited_of_is_bounded_nonneg`, with `contrib.analysis.subsequence.is_bounded_nonneg`; hypernaturals `is_hypernat`, `hypernat_omega_int`. ⇐ is *planned*. | `Bseq_NSBseq_iff` | — |
| §6.5, Theorem 6.5.1, ⇒, Cauchy sequences | `approx_of_is_cauchy`, with `rseq.is_cauchy`. ⇐ is *planned*. | `NSCauchy_Cauchy_iff` | — |
| §6.5, Theorem 6.5.2, Cauchy's criterion, ⇒ | `exists_has_lim_of_is_cauchy_ns`: the limit is the shadow of a_ω. Standard: `contrib.analysis.cauchy.is_cauchy_iff_exists_has_lim`. | `NSCauchy_NSconvergent` | `cauchySeq_tendsto_of_complete` |
| §6.6, Theorem 6.6.1, ⇐, cluster points | `cluster_of_approx`, with `contrib.analysis.subsequence`'s cluster predicate | — | — |
| §6.6, Theorem 6.6.2, Bolzano–Weierstrass | `exists_cluster_of_is_bounded_nonneg_ns`: the shadow of a_ω is a cluster point. Compare `contrib.analysis.subsequence.bolzano_weierstrass`. | — | `tendsto_subseq_of_bounded` |
| §6.2, §6.8–6.10, monotone convergence, lim sup, series | *planned* | — | — |
| §7.3, limits of functions | `has_lim_at_iff_approx`, with `theories.real.has_lim_at` | `LIM_NSLIM_iff` (`HLim.thy`) | — |
| §7.1, Theorem 7.1.1, continuity | `cont_at_iff_approx`, with `theories.real.cont_at` | `isNSCont_isCont_iff` | — |
| §7.1, Theorem 7.1.3, (1) ⇒ (2), continuity within A | `ns_cont_within_of_cont_within_at`, with `contrib.analysis.cont.cont_within_at` | — | — |
| §7.5, the intermediate value theorem | `hcont.intermediate_value_ns`: at index n take a grid point where `f < u` flips (`exists_flip`); the shadow of those points is the crossing. Standard: `contrib.analysis.connected.intermediate_value`. | — | — |
| §7.6, the extreme value theorem on [a, b] | `hcont.extreme_value_icc_ns`, from `exists_max_on_icc_ns` and `exists_min_on_icc_ns`: the shadow of the grid argmax (`exists_argmax`) beats every point, as each point is the shadow of the grid points just below it (`_grid_below`). Standard, for any compact set: `contrib.analysis.compact.extreme_value_theorem`. | — | — |
| §7.7, Theorem 7.7.1, uniform continuity | `uniform_cont_on_iff_approx`, with `contrib.analysis.cont.uniform_cont_on`: *g preserves ≈ on all of *A | `isNSUCont_isUCont`, `isUCont_isNSUCont` | — |
| §8.1, Theorem 8.1.1, the derivative | `has_deriv_at_iff_approx`, with `contrib.analysis.deriv.has_deriv_at`: §7.3 applied to the difference quotient | `NSDERIV_DERIV_iff` (`HDeriv.thy`) | — |
| §8.2, Theorem 8.2.1, differentiable implies continuous | `cont_at_of_has_deriv_at_ns`. Standard: `contrib.analysis.deriv.cont_at_of_has_deriv_at`. | `NSDERIV_isNSCont` | — |
| §8.2, Theorem 8.2.2, the incremental equation | `increment`: for X ≈ p, X ≠ p, Δf = f′(p)·Δx + E·Δx with E infinitesimal | `increment_thm` | — |
| §8.3, the product rule | `has_deriv_at_mul_ns`: off p the quotient of fg is q_f·g + f(p)·q_g. Standard: `has_deriv_at_mul`. | `NSDERIV_mult` | — |
| §8.4, the chain rule | `has_deriv_at_comp_ns`: the ultrafilter decides whether f(X) = f(p); in that case both quotients vanish, otherwise the quotient factors. Standard: `has_deriv_at_comp`. | `NSDERIV_chain` | — |
| §8.5, the critical point theorem | `deriv_eq_zero_of_interior_extremum_ns`: at an interior max the quotient is ≤ 0 at p + ε and ≥ 0 at p − ε, both ≈ f′(p). Standard: `deriv_eq_zero_of_interior_extremum`. | — | — |
| §8.6–8.12, inverse functions, partial derivatives, Taylor | *planned* | — | — |
| §9.1, Theorem 9.1.1, Riemann sums at an infinite partition | `hint.grid_gap_lt`: on the uniform grid of size m the gap between upper and lower sums is `grid_gap`, at most (f(worst max) − f(worst min))·(b − a) (`grid_gap_bound`); at index ω the worst points are infinitely close (`star_grid_gap`), so by continuity the gap is below every e > 0 | — | — |
| §9.2, existence of the integral of a continuous function | `exists_darboux_integral_of_cont_on_ns`, the same statement as `contrib.analysis.darboux_integral.exists_darboux_integral_of_cont_on`: transfer `grid_gap_lt` to a standard grid with gap < e, then apply `exists_darboux_integral_of_small_partition_gaps` | — | — |
| §9.3–9.6, the integral as a shadow, FTC | *planned* | — | — |

## Keisler's axioms as theorems

Keisler's *Foundations of Infinitesimal Calculus* (§1C) takes Axioms A–E as
the starting point and builds the ultrapower model in §1G. Here they are
theorems about the ultrapower (Keisler's Theorem 1.55):

| Keisler | Knuckledragger |
| --- | --- |
| A: ℝ is a complete ordered field | `rset.exists_is_lub_of_bdd_above` (existing axiom) |
| B: *ℝ is an ordered field extension of ℝ | `ordered_field`, `star_of_hom` |
| C: a positive infinitesimal exists | `epsilon_pos_lt`, `infinitesimal_epsilon` |
| D: Function Axiom | `starfun`, `star_of_ext` |
| E: Transfer Axiom, for systems of formulas | the ∀-only fragment of `transfer`, which needs no choice |
| Theorem 1.9, Standard Part Principle | `exists_is_st` |

## Reading along

For Part I, read §2.5 first. Its three facts are all that is assumed about U.
Then read `transfer.los` beside §4.6. Each branch of the recursion uses only
those facts, and ∃ and ∀ add pointwise choice. That is the whole proof of
Łoś's theorem that Goldblatt leaves out. Chapter 5 then shows the external
pattern: fix the standard r, transfer the internal statement, combine.
