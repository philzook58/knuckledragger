# Nonstandard analysis in Goldblatt order

This guide maps Robert Goldblatt's *Lectures on the Hyperreals* (GTM 188,
1998) to Knuckledragger. Beside each section it lists the two closest formal
developments: Isabelle's `HOL/Nonstandard_Analysis` (Fleuriot and Huffman)
and Mathlib's `Mathlib/Analysis/Real/Hyperreal.lean`. Use the section numbers
to read along.

Plain names exist in `contrib.hyperreal` (M0: `star`). Entries marked *spike*
exist only in the prototype `scratch/star_spike.py`. Entries marked *planned*
give the intended name and the milestone from [PLAN.md](PLAN.md). Fill them in
as the code lands.

## Encoding

- A hyperreal is represented by a real sequence `RSeq = Array(Int, Real)`
  from `kdrag.theories.real.rseq`. Goldblatt indexes by ℕ. We index by ℤ, so
  the existing sequence library and `eventually` apply directly. U contains
  every tail `{n | n > N}`, so the negative indices are negligible and the
  result is Goldblatt's *ℝ.
- Goldblatt's statement value [φ] = {n | φ(r_n)} (§3.4) is an index
  predicate `Lambda([n], φ(X[n]))` of sort `Array(Int, Bool)`. "[φ] ∈ F" is
  `U[...]`. Isabelle's `bool star` and `unstar` play the same role.
- Goldblatt's [r] = [s] is the predicate `heq(X, Y)`, not `==`. Ring
  identities still hold with `==` on representatives, because they hold
  pointwise.
- *f is `Map(f, X)`, or a pointwise `Lambda`. *r is `rseq.const(r)`.
- Names follow Goldblatt where Mathlib has none or would mislead. We say
  `limited` and `unlimited`, not Mathlib's `Infinite`; Goldblatt §5.3
  explains why "finite" and "infinite" mislead here. `st` and `is_st` follow
  Mathlib and Isabelle. Goldblatt calls the standard part the shadow, `sh`.

## Chapter 2. Large Sets

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §2.2, cofinite sets as "large", and why that is not enough | `rseq.eventually(P)`: P holds past some N. It fails Goldblatt's test, since neither the evens nor the odds hold eventually. | the `sequentially` and `cofinite` filters | `Filter.atTop`, `Filter.cofinite` |
| §2.3, filters and ultrafilters | `star.is_free_ultrafilter(U)` for `U : Array(Array(Int, Bool), Bool)`, defined by the three facts below | locales `ultrafilter` and `freeultrafilter` in `Free_Ultrafilter.thy` | `Filter`, `Ultrafilter` |
| Fact 2.5(1): A ∩ B ∈ F iff A, B ∈ F | `star.U_and` | `eventually_conj_iff` | `Filter.inter_mem_iff` |
| Fact 2.5(3): the complement and union laws | `star.U_not`; `U_or`, `U_imp` and `U_iff` are derived; `U_const`: a statement not mentioning n is large iff true | `eventually_not_iff`, `eventually_disj_iff`, `eventually_imp_iff` | `Ultrafilter.compl_mem_iff_notMem`, `Ultrafilter.union_mem_iff` |
| Fact 2.5(5): a nonprincipal ultrafilter contains every cofinite set | `star.U_of_eventually`; `U_mono` is Goldblatt's superset axiom | `freeultrafilter.le_cofinite` | `Filter.hyperfilter_le_cofinite`, `Nat.hyperfilter_le_atTop` |
| §2.6, Zorn's lemma; Theorem 2.6.1 and Corollary 2.6.2 | `star.exists_free_ultrafilter`, an axiom for now; `star.U` is chosen from it with `kernel.obtain`. It can later become a theorem via Zorn's lemma by porting `contrib.zf.zorn` (Halmos §16) to HOL sets. | `ex_max_ultrafilter`, `freeultrafilter_Ex`; `StarDef.thy` defines `FreeUltrafilterNat = (SOME U. freeultrafilter U)` | `Ultrafilter.of`, `Filter.hyperfilter` |

## Chapter 3. Ultrapower Construction of the Hyperreals

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §3.1, the ring ℝ^ℕ | `rseq.RSeq` with pointwise `+ - * /` notation (exists) | `nat ⇒ 'a` with pointwise operations, lifted to `'a star` by the class instances in `StarDef.thy` | the ring instances on `Filter.Germ` |
| §3.2–3.3, equivalence mod F | `heq(X, Y) := U[λn. X[n] == Y[n]]` (*spike*, *planned M2*). Equivalence and congruence follow by `transfer`. | `starrel`, `equiv_starrel`, `star_n_eq_iff` | `Filter.Germ.coe_eq` (`=ᶠ[l]`) |
| §3.4–3.5, statement values [φ] | index predicates `Lambda([n], …)`. `los` computes [φ] for a whole formula. | `bool star`, `unstar`, `starP` | `Germ.LiftPred`, `Germ.LiftRel` |
| §3.6, the ultrapower; Theorem 3.6.1, an ordered field | `hlt`, `hle` (*spike*). The field and order laws follow by `transfer`; the spike proves trichotomy, inverses and distributivity. | `hypreal = real star` (`HyperDef.thy`), class instances in `StarDef.thy` | `Hyperreal := Germ (hyperfilter ℕ) ℝ` and its ordered-field instance |
| §3.7, *r; Theorem 3.7.1 | `rseq.const(r)` (exists) | `star_of`, `hypreal_of_real` | the coercion ℝ → ℝ* |
| §3.8, ε and ω | `omega = λn. n`, `lt_omega`, `omega_ne_const` (*spike*); `epsilon` (*planned*) | `omega`, `epsilon` (`HyperDef.thy`) | `Hyperreal.omega`, `Hyperreal.epsilon`, `epsilon_mul_omega` |
| §3.9–3.10, *A for A ⊆ ℝ | `starset(A)(X) := U[λn. A[X[n]]]` (*planned*) | `starset` (`*s*`) | `Germ.LiftPred` |
| §3.11–3.12, *f | `Map(f, X)` or `Lambda([n], f(X[n]))`; `starfun` (*planned*) | `starfun` (`*f*`), `Ifun` | `Germ.map` |
| §3.13, partial functions and hypersequences | z3 functions are total, so partiality becomes an explicit hypothesis. The hypersequence `s*(N) := λn. s[N[n]]` for `N : Array(Int, Int)` is *planned*. | `starfun` on `nat`, `NatStar.thy`, `HyperNat.thy` | — |
| §3.14–3.15, *P | `U[λn. P(X[n], …)]`, one defined predicate per relation | `starP`, `starP2` | `Germ.LiftRel` |
| §3.16, uniqueness under CH | not formalized | — | — |

## Chapter 4. The Transfer Principle

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §4.1–4.4, the language L_ℝ and *-transforms | z3 formulas are the language. The *-transform changes each binder sort T to `Array(Int, T)` and each relation to its folded star version (`hlt`, `heq`, …). A bounded quantifier `∀x ∈ *P` is a binder with a `starset` premise. | `unstar_term` in `transfer_principle.ML` | — |
| §4.5, the transfer principle | `transfer(G)` returns `⊢ G == G°`, where G° is the standard sentence (*spike*, *planned M1*) | the `transfer` proof method | none; Mathlib proves each fact by hand through `Germ` |
| §4.6, Łoś's theorem | `los(G)` returns `⊢ G == U[λn. [G]]` by recursion on G (*spike*). Goldblatt omits this induction; `los` carries it out for each formula. Atoms come by definition, ¬ ∧ ∨ → ↔ by the Facts 2.5, and ∃ and ∀ by choosing a witness or counterexample at every index. | `transfer_not`, `transfer_conj`, …, `transfer_ex`, `transfer_all`; `eventually_all_iff` is the choice step | — |
| §4.7, extending transfer | Binders over `Array(Int, Set ℝ)` range over internal sets, and `los` handles them unchanged. A binder over a plain `Set ℝ` is rejected, as completeness is not first order. See chapter 11. | `InternalSets`, `Iset` | — |

## Chapter 5. Hyperreals Great and Small

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §5.1, limited, unlimited, infinitesimal and appreciable | `limited`, `unlimited`, `infinitesimal`, `appreciable` (*planned M3*) | `HFinite`, `HInfinite`, `Infinitesimal` | `¬Infinite`, `Infinite`, `Infinitesimal` |
| §5.2, arithmetic of hyperreals | `infinitesimal_add`, `infinitesimal_mul_limited`, … (*planned*) | `Infinitesimal_add`, `Infinitesimal_HFinite_mult`, `HFinite_add` | `Infinitesimal.add`, `Infinitesimal.mul` |
| §5.4–5.5, ≈, halos and galaxies | `approx(X, Y) := infinitesimal(X - Y)` (*planned*) | `approx` (≈), `monad`, `galaxy`, `approx_trans` | none; only `IsSt x r` against a real |
| §5.6, Theorem 5.6.1, shadows | `exists_is_st` (*planned*): the sup of {r \| r* < b}, from `rset.exists_is_lub_of_bdd_above`. This is the one real proof of the chapter. | `st_part_Ex`, `lemma_st_part_lub`, `st_approx_self`, `st_unique` | `exists_st_of_not_infinite`, `isSt_sSup`, `IsSt.unique` |
| §5.6, Theorems 5.6.2–5.6.3, st as a homomorphism | `st_add`, `st_mul` (*planned*) | `st_add`, `st_mult` | `st_add`, `st_mul`, `IsSt.add`, `IsSt.mul` |
| §5.8, shadows imply completeness | optional | — | — |
| §5.10, the hypernaturals | `Array(Int, Int)` with `U[λn. N[n] >= 0]` | `hypnat`, `HNatInfinite`, `whn` | — |

## Part II. Bridges to `contrib.analysis` (M4)

Each nonstandard notion is a characterization theorem about an existing
predicate, never a second predicate (see `CLAUDE.md` on `has_deriv_at`).

| Goldblatt | Knuckledragger | Isabelle | Mathlib |
| --- | --- | --- | --- |
| §6.1, Theorem 6.1.1, convergence | `has_lim_iff_approx` (*planned*): `rseq.has_lim(s, L)` iff `s*(N) ≈ L` for every unlimited N | `LIMSEQ_NSLIMSEQ_iff` (`HSEQ.thy`) | `Hyperreal.isSt_of_tendsto` (one direction) |
| §6.4, Theorem 6.4.1, bounded sequences | with `rseq.is_bounded` (*planned*) | `Bseq_NSBseq_iff` | — |
| §6.5, Cauchy sequences | with `rseq.is_cauchy` (*planned*); compare `contrib.analysis.cauchy` | `NSCauchy_Cauchy_iff` | — |
| §7.1, Theorem 7.1.1, continuity | `cont_at_iff_approx` (*planned*), with `theories.real.cont_at` | `isNSCont_isCont_iff` (`HLim.thy`) | — |
| §7.7, uniform continuity | *planned* | `isNSUCont_isUCont`, `isUCont_isNSUCont` | — |
| §8.1, Theorem 8.1.1, the derivative | `has_deriv_at_iff_st` (*planned*), with `contrib.analysis.deriv.has_deriv_at` | `NSDERIV_DERIV_iff` (`HDeriv.thy`) | — |
| §8.3–8.4, product and chain rules | nonstandard proofs of `has_deriv_at_mul` and `has_deriv_at_comp` (*planned*), to compare with `contrib.analysis.deriv` | `NSDERIV_mult`, `NSDERIV_chain` | — |

Chapters 9–10 (integral, topology) and Part III (internal sets) come after M4.
Internal sets fit the encoding directly as `Array(Int, Set ℝ)`.

## Keisler's axioms as theorems

Keisler's *Foundations of Infinitesimal Calculus* (§1C) takes Axioms A–E as
the starting point and builds the ultrapower model in §1G. Here they are
theorems about the ultrapower (Keisler's Theorem 1.55):

| Keisler | Knuckledragger |
| --- | --- |
| A: ℝ is a complete ordered field | `rset.exists_is_lub_of_bdd_above` (existing axiom) |
| B: *ℝ is an ordered field extension of ℝ | transfer of the field laws, and `rseq.const` (Goldblatt 3.6.1, 3.7.1) |
| C: a positive infinitesimal exists | ε (Goldblatt §3.8) |
| D: Function Axiom | `Map(f, X)` |
| E: Transfer Axiom, for systems of formulas | the ∀-only fragment of `transfer`. It uses only Fact 2.5(1) and monotonicity, no choice. |
| Theorem 1.9, Standard Part Principle | Goldblatt Theorem 5.6.1 |

## Reading along

For Part I, read §2.5 first. Its three facts are all that is assumed about U.
Then read `los` beside §4.6. Each branch of the recursion uses only those
facts, and ∃ and ∀ add pointwise choice. That is the whole proof of Łoś's
theorem that Goldblatt leaves out.
