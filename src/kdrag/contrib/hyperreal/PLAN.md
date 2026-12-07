# contrib.hyperreal: plan

Goal: hyperreals in knuckledragger that follow one textbook closely, stay
short, and keep real arithmetic visible to z3. [README.md](README.md) maps
Goldblatt section by section to the code, Isabelle and Mathlib.

Status: M0–M3 are done. M4 has chapter 6 (6.1.1, 6.3.1, 6.4.1, 6.5.1–6.5.2, 6.6.1–6.6.2) and Theorems 7.1.1, 7.3 and 8.1.1.
The design below was chosen: the ultrapower over ℤ, the setoid `heq` (Q1),
and transfer as a tactic (T1).

## Sources

- Goldblatt, *Lectures on the Hyperreals* (GTM 188). Ultrapower first
  (large sets, ℝ^ℕ/U, transfer, great and small), then sequences, continuity
  and derivatives. This is the spine of the plan.
- Keisler, *Foundations of Infinitesimal Calculus* (free; the companion to
  *Elementary Calculus*). Axioms A–E in §1C, the Standard Part Principle as
  Theorem 1.9, and the ultrapower model in §1G (Theorem 1.55). This is the
  intuitive, student-facing interface. His Transfer Axiom E is stated for
  systems of formulas: if every real solution of S solves T, so does every
  hyperreal solution.
- Isabelle `HOL/Nonstandard_Analysis` (Fleuriot, Huffman), the closest prior
  formal development. `StarDef.thy` has `starrel`, `star_n`, `star_of`,
  `Ifun`, `starfun` and `unstar`. `transfer_principle.ML` is the `transfer`
  method. `NSA.thy` has `Infinitesimal`, `HFinite`, `approx` and `st`. The
  bridge theorems are `LIMSEQ_NSLIMSEQ_iff`, `isNSCont_isCont_iff` and
  `NSDERIV_DERIV_iff`.
- Mathlib `Analysis/Real/Hyperreal.lean` defines
  `Hyperreal := Germ (hyperfilter ℕ) ℝ`, with `ofSeq`, `omega`, `epsilon`,
  `IsSt`, `st`, `Infinitesimal` and `Infinite`. Use it for names. It has no
  transfer principle.

## Options

### 1. What *ℝ is

| | Axioms | z3 arithmetic | Transfer |
| --- | --- | --- | --- |
| **A.** Ultrapower ℝ^ℤ/U (Goldblatt ch. 3, Isabelle, Keisler §1G) | one: a free ultrafilter U | pointwise inside `λn`, fully visible | a theorem per instance, by tactic |
| **B.** Keisler's axioms on a new sort | a dozen or more (ordered field + A–E) | none; uninterpreted sort, every ring step by hand | kernel axiom schema |
| **C.** `standard` predicate on z3's `Real` (Nelson IST; Hrbacek–Lessmann–O'Donovan) | a few | full | kernel axiom schema |
| **D.** Fréchet filter, i.e. `rseq.eventually` (Tao's "cheap nonstandard analysis") | none | pointwise | only ∧, ∃ and one direction of ∀ |

**C is unsound with the existing library.** `standard` can occur inside a
`Lambda`, so the infinitesimals form a set. It is nonempty and bounded, so
`rset.exists_is_lub_of_bdd_above` gives it a sup b. If b is infinitesimal,
then 2b is a larger infinitesimal. Otherwise b/2 is a smaller upper bound.
Likewise, `int` induction on `λn. standard(n)` makes every integer standard.
IST avoids this by banning `st` in set formation, which HOL lambdas cannot
express. C on a fresh sort is just B.

**B is subsumed by A.** A proves Keisler's axioms as theorems (his Theorem
1.55), so the axiomatic presentation can be an interface over A instead of a
second foundation. The intuitive line (Keisler's *Elementary Calculus*,
Hrbacek et al.) then works on top of A: define `standard(X) := ∃r. X ≈ r*`
and write the calculus chapters with no `n` or `U` in any statement.

**D is a good one-page "chapter 0" but not a destination.** With U :=
`eventually`, the spike's lemmas for ∧ and ∃ hold verbatim and ¬ fails.
"X ≈ a" unfolds to `has_lim(X, a)`, a direct bridge to
`theories.real.rseq`. But there is no trichotomy and no standard part, and
(1,0,1,0,…)·(0,1,0,1,…) = 0.

### 2. Quotient (for A)

| | Kernel change | Genuine `==` | Cost |
| --- | --- | --- | --- |
| **Q1** setoid: `heq(X, Y) := U[λn. X[n] == Y[n]]` | none | no | statements read `heq(X, Y)`; `rw` cannot use `heq` |
| **Q2** canonical reps: `canon X := ε(class X)` via `kernel.obtain`, `NewType("HReal", RSeq, canon(val) == val)` | none | yes | every operation wraps `canon`; NewType's pred only holds under `QForAll`, so junk values exist |
| **Q3** `typedef` kernel rule plus an untrusted `quotient`/`lift` layer (Isabelle typedef and Lifting, Lean `Quot`) | yes, small but trusted | yes, a new sort | arithmetic goes through `abs`/`rep` rewrites; reusable for ℤ/n, ℚ and Cauchy reals; `theories.set.Quot` already builds the set of classes |

Recommend Q1 now.
- Every hyperreal predicate is a U-set, so it respects `heq` without
  per-function congruence lemmas.
- Ring identities hold exactly on representatives. z3 proves
  `X*(Y+W) == X*Y + X*W` on `RSeq` in 1 ms, so `rw` still works for algebra.
  Only facts that need U, such as trichotomy and inverses, live under `heq`.
- Isabelle's NSA works the same way: after `StarDef`, proofs go through
  `transfer`, not through the quotient.

Revisit Q3 if M4 shows `heq` pain. It is a general kernel feature and
deserves its own PR.

### 3. Transfer

- **T1. Proof-producing tactic** (Isabelle's `transfer`). `transfer(G)`
  returns `|= G == G°`, where G° is the standard formula. It recurses on G:
  atoms by definition; ¬, ∧, ∨, → and = by the U lemmas; ∃ and ∀ by
  pointwise choice (`kernel.obtain`). It needs no axiom beyond U. It is
  spiked and works.
- **T2. Kernel axiom schema.** A trusted syntax check that then asserts the
  instance. Only B or C would need it.
- **T3. Deep embedding.** A `Form` datatype with `holds`, and Łoś's theorem
  as one theorem by induction on `Form`; transfer is then reflect and
  instantiate. It would make a good capstone; too heavy for now.

So transfer is not stuck at the metalevel. In the ultrapower each instance is
a kdrag theorem (T1), and over a deep embedding it is a single theorem (T3).
It is an axiom schema only in the axiomatic presentations (B, C).

## Spike results (`scratch/star_spike.py`)

U is a constant `U : Array(Array(ℤ, Bool), Bool)` with three axioms:
`U[λn. P[n] ∧ Q[n]] == U[P] ∧ U[Q]`, `U[λn. ¬P[n]] == ¬U[P]`, and
`eventually(P) → U[P]`. `U_const`, `U_mono`, `U_or`, `U_imp` and `U_iff`
each follow in one step. `transfer`, `los` and their helpers are about 140
lines. Times with
z3 5.5.0, stable over seeds 1–3:

| Star statement proved by transfer | Time |
| --- | --- |
| `∀X Y. hlt(X,Y) ∨ heq(X,Y) ∨ hlt(Y,X)` | 25 ms |
| `heq` is transitive | 31 ms |
| `∀X. ¬heq(X, 0*) → ∃Y. heq(X*Y, 1*)` | 32 ms |
| `heq(X*(Y+W), X*Y + X*W)` | 27 ms |

Also proved: ω = [n] exceeds every standard r (via `eventually`), and ω is
not `heq` to any standard r. The whole test section takes 0.15 s; importing
kdrag and rseq takes about 0.9 s.

Lessons:
- Keep star atoms folded as defined predicates (`heq`, `hlt`, `hle`). With
  inline `U[λn. …]` atoms, z3 has no E-matching trigger and the ∃ step timed
  out.
- Do the quantifier steps with explicit ∃-elim, ∃-intro and ∀-elim
  (`obtain`, `exists` at the choice sequence, `specialize`). z3 alone stalls
  on equalities between quantified formulas with nested quantifiers.
- Handle ∀ directly by choosing a counterexample sequence. Going through ¬∃¬
  left the standard side as ¬∃¬, and z3 could not re-fold it under U.
- When the standard side has an ∃, it still needs its own witness.
  z3 returns unknown on `∀x. x ≠ 0 → ∃y. x*y = 1` until it is given
  `exists(1/x)`.
- kdrag error message: after `have(X)` without `by=`, a proof whose main goal
  is still open fails in `qed` with "LemmaCallback failed … Countermodel".
  `qed` should first report the unfinished goal.

## Milestones (one PR each)

- **M0** `star.py`. Define `is_free_ultrafilter(U)` by Goldblatt's Facts
  2.5(1), (3) and (5). Assert one axiom, `exists_free_ultrafilter`
  (Goldblatt Corollary 2.6.2; needs approval). Then define U from it by
  choice with `kernel.obtain`, as Isabelle defines `FreeUltrafilterNat` with
  `SOME`. Add the U lemmas and `choice_seq`. Index by ℤ to reuse `RSeq`,
  `rseq.eventually` and the rseq notation for + − · /.
- **M1** `transfer.py`: T1 with tests. `star_of = rseq.const` and
  `starfun(f)(X) = Map(f, X)`.
- **M2** Goldblatt ch. 3–4 and Keisler §1C: `heq`, `hlt`, `hle`, ω and ε,
  with Keisler's Axioms A–E as theorems.
- **M3** Goldblatt ch. 5: `infinitesimal`, `infinite`, `≈`, `is_st` and `st`.
  Existence of the standard part is the one real proof: sup {r | r* < x} from
  `rset.exists_is_lub_of_bdd_above` (Mathlib `isSt_sSup`, Keisler Theorem 1.9).
- **M4** Goldblatt ch. 6–8, bridges to `contrib.analysis`. Hyperintegers
  `Star(Int)` and `*s(N) = λn. s[N[n]]`, then:
  - `has_lim` iff `*s(N) ≈ L` for every unlimited N;
  - continuity;
  - `has_deriv_at` iff the standard part of the difference quotient.

  Then reprove the chain rule nonstandardly and compare it with
  `contrib.analysis.deriv`. That comparison is the real test of whether
  nonstandard analysis pays off in kdrag.
- **M5** Goldblatt §2.6: prove `exists_free_ultrafilter`, removing the
  axiom. Zorn's lemma follows from kdrag's built-in choice (`kernel.obtain`),
  as in Isabelle's `Free_Ultrafilter.thy`. Port the tower proof in
  `contrib.zf.zorn` (Halmos §16, 640 lines in ZF) to HOL sets of filters.
  Because U is defined by choice from the existence statement, nothing
  downstream changes.
- **Later:** internal sets `Star(Set ℝ)` and overspill (Goldblatt ch. 11–12);
  T3; Q3. The kernel rule `cong_binder` (#173) may shorten the ∃ and ∀ steps
  of `los`.

## Decisions

Decided: index by ℤ.

Open:
1. Approve the axiom `exists_free_ultrafilter`, with U then defined by
   choice (M0).
2. Q1 setoid now, or Q3 typedef first.
3. Spine: Goldblatt, with Keisler's axioms as the student-facing interface?
4. Names: Goldblatt's `limited` and `unlimited`, or Mathlib's `Infinite`.
