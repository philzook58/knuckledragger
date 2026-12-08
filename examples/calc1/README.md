# Calculus homework in Knuckledragger

A simulated Calc I/II student (Stewart, 8th ed.) doing homework with
`kdrag.contrib.analysis`. The student guesses, runs `auto`, reads
`PTheorem`'s complaints, and tries `kd.suggest` and `l.search`. Comments in each
file record what failed first.

| File | Stewart | Problems |
| --- | --- | --- |
| `hw1_limits.py` | §§2.2–2.5 | ε-δ limits, squeeze, root of a cubic, `cos x = x` by the IVT, continuity |
| `hw2_derivatives.py` | §§2.7–3.4 | derivative from the definition, polynomial and product rules, chain rule from given values |
| `hw3_mvt.py` | §§4.2, 4.4 | unique root, Rolle for an arbitrary f, f' = 0 ⇒ constant, L'Hôpital |
| `hw4_integrals.py` | §5.3 | FTC for two polynomials |
| `hw5_series.py` | §§11.1–11.8 | a sequence limit, geometric series, ratio test for Σ n/2ⁿ and Σ xⁿ/n! |
| `hw6_applications.py` | §§3.1–3.2, 4.1, 4.3, 4.7 | quotient rule, tangent slope, critical numbers, the increasing test, optimization |

Each file runs in 2–4 s, mostly importing `contrib.analysis` (about 2 s for
any one module). All pass under `smt.random_seed` 0–5.

## What worked

- `PTheorem` plus the diagnosis on failure was the best part. After giving δ
  for a linear limit, `auto` said "z3 found a countermodel" and then
  "✅ passes with by=[real.abs.defn]". That message taught the student that
  definitions are opaque to z3.
- z3 decides real polynomial arithmetic, so the "show x³ + x − 1 has a root"
  and "exactly one root" problems need no IVT or Rolle. To practice those
  theorems, the problem has to involve an arbitrary f or a transcendental
  function.
- `kd.suggest` ranked `summable_of_ratio_test` and `pownat_succ` near the top
  for the series goal.

## Where the student got stuck

1. **Derivative rules don't chain.** `auto(by=[has_deriv_at_add, ...])` timed
   out: the rules are stated about lambdas, so z3 would have to guess the
   decomposition. Chaining by hand took six `have`s for 3x² + 5x − 7, and the
   last one failed because `has_deriv_at_sq` is about `t * t` and the problem
   wrote `x**2`. The same holds for continuity (`cont_at_add`, `cont_at_mul`).
   Fixed by `deriv_lemma` and `cont_lemma` (below).
2. **Search only sees imported modules.** `l.search(has_lim_at)` in a file that
   imported `theories.real` found only the definition; `has_lim_at_congr`,
   `has_lim_at_div` and every derivative rule live in modules the student
   hadn't heard of. `from kdrag.contrib.analysis.all import *` fixes discovery
   but takes 10 s.
3. **Two derivative worlds.** For a derivative goal, `kd.suggest` offers
   `real.deriv_add`, `real.deriv_sin`, … These are axioms about an
   uninterpreted `deriv` that is not connected to `has_deriv_at`. Conversely,
   `d/dx sin x = cos x` can't be proved for `has_deriv_at`: `real.sin` only has
   algebraic axioms (also satisfied by sin(2x)), and `contrib.analysis.sine`
   defines a separate `sin_series` with its derivative only at 0. This blocks
   every trig derivative problem and the |sin a − sin b| ≤ |a − b| MVT exercise.
4. **No quotient rule.** There was no `has_deriv_at_div`. Doing d/dx(1/x) from
   the definition also fails: (1/x − 1/p)/(x − p) = −1/(xp) is false at x = 0
   under z3's division by zero, and `has_lim_at_congr` asks for equality at
   every x ≠ p, not just near p. Fixed on this branch (below).
5. **Python numerals.** `== 1 / 3` is the float 0.333…, which z3 reads as
   3333333333333333/10000000000000000; the FTC homework was false as stated.
   `ToReal(n) / 2**n` silently becomes an integer power z3 can't reason about;
   the student needed `real.pownat` and found it only through `suggest`.
6. **Hypotheses vs. proofs in `by=`.** Passing a context hypothesis in `by=`
   raised `LemmaError: ... is not a Proof object`. `l.obtain(rolle(...))` was
   rejected (obtain wants an ∃ formula); `l.obtain(Exists(...), by=[rolle(...)])`
   works but means restating the conclusion.
7. **`cases` on one Boolean.** `l.cases(x == 0)` produces hypotheses
   `(x == 0) == True/False`, and then `with l.case(x == 0):` raises
   "Case label is not exactly a hypothesis". `l.cases(x == 0, x != 0)` works.
8. **Rule premises that are ∀s.** The FTC needs
   `∀x, a ≤ x ≤ b → has_deriv_at(F, f[x], x)`; one `auto` with the FTC and the
   derivative fact returned unknown. Stating the ∀ with `have` first works.
9. **Eventual equality.** The ratio test needs the limit of |aₙ₊₁/aₙ|, which
   equals a nice formula only for n ≥ 1 (at n = 0 z3's 1/0 is unspecified).
   There was only `has_lim_congr_nonneg` (n ≥ 0).
10. **Small instabilities.** The cancelled difference quotient x + p − 3 had its
    δ found by z3 in a scratch file but timed out in `hw2_derivatives.py`, where
    more modules are loaded. Splitting the squeeze proof into careful `have`s
    timed out where the one-shot `auto` passed.
11. **Star imports.** `from kdrag import prove` followed by
    `from kdrag.smt import *` replaced kdrag's `prove` with z3's, which prints
    "proved" and returns `None`; the next `by=[that_lemma]` failed with
    "'NoneType' object is not callable". Fixed on this branch.
12. **`obtain` returns a conjunction.** `l.obtain(Exists(d, And(d > 0, ...)))`
    gives one `And` fact; `specialize` on it fails with "expected a forall or
    implication" until it is split.
13. **Copying the fix.** The diagnosis sometimes proposes an instantiated
    lemma, printed as its formula (`Implies(n!3958 - 1 >= 0, pownat(0, n!...`),
    which can't be pasted back.

## Changes on this branch

- `contrib.analysis.deriv.deriv_lemma(e, x, by=[])` proves
  `∀p, has_deriv_at(Lambda(x, e), d, p)` and computes `d`. It recurses through
  sums, differences, constant multiples, products, numeral powers and
  compositions, like `rseq.lim_lemma`. Function variables (`g[u]`) and unknown
  functions (`exp(u)`) get a premise with a fresh derivative; facts in `by=`
  handle known functions. Typical calls take 2–13 ms.
- Quotient rule: `deriv.has_deriv_at_inv`, `has_deriv_at_div`, and
  `has_deriv_at_congr_near`, from `cont.has_lim_at_congr_near` (limits only
  depend on a punctured neighborhood) and `cont.exists_ne_zero_near`.
  `deriv_lemma(1 / x, x)` gives `p ≠ 0 → has_deriv_at(λx. 1/x, -1/p², p)`.
- `contrib.analysis.cont.cont_lemma(e, x, by=[])`, the same for `cont_at`;
  `cont_lemma(cos(x) - x, x, by=[cont_at_cos])` proves continuity everywhere.
  Both share the engine `contrib.analysis._lift.lift_lemma`.
- `rseq.lim_lemma`: beta-reduces `seq[n]` first and accepts
  `by=[has_lim(seq, y), ...]` for atoms it doesn't know, such as 1/(n + 1).
  (Main fixed the no-atom crash in #187.)
- `rseq.has_lim_congr_eventually`: sequences that eventually agree have the
  same limit (mathlib `Tendsto.congr'`).
- `powerseries.pownat_pos`: `x > 0 → n ≥ 0 → pownat(x, n) > 0`.
- `kdrag.smt` no longer re-exports z3's `prove`.
- `ProofState.exists` casts Python literals to the binder's sort, so
  `l.exists(0)` works for an `Int` binder.

## Would SymPy export (#73) have helped?

Merged onto this branch, `l.sympy(...)` worked as an answer oracle for the
parts where the student had to *know* something: `limit((n+1)/(2n), n, oo)`
is 1/2, `integrate(x**2)` is x³/3, `diff(x/(x+1))` is 1/(x+1)², the critical
points of x³ − 3x are ±1, and `solve(4x − 12 − ε)` suggests δ = ε/4. Those are
exactly the witnesses and closed forms the student typed by hand.

It did not touch the parts that took the time, which were proof steps
(congruence off p, eventual equality, side conditions, ∀ premises). It also
failed on most of the goals here: it can't export `pownat`, `fact`,
`has_deriv_at`, `integral`, or the sequence `has_lim`, and on `a[n + 1] / a[n]`
for a lambda `a` it hit `pownat(2, Var(0))`, a loose bound variable from not
beta-reducing first. Small additions would make it fit this homework:
beta-reduce before export; map `pownat` to `Pow` and `fact` to `factorial`;
export `has_deriv_at(f, d, p)` as `Eq(diff(f(x), x).subs(x, p), d)`,
`integral(f, a, b)` as `Integral`, and `has_lim(a, y)` as `Limit(a(n), n, oo)`.

## Proposed, not done

- Derivatives of `sqrt` (needed for linear approximation, Stewart §3.10)
  and of `pownat` with a variable base and integer exponent (only
  `has_deriv_at_pownat_succ` exists, inside `power_series_derivative`).
- An increasing test in the library, `strict_mono_of_deriv_pos`; the student
  proved it in `hw6_applications.py`.
- Connect `real.sin`/`cos`/`exp` to `has_deriv_at`. This needs an axiom (for
  example `real.sin = sin_series`) or a construction; your call. Until then,
  rename or document the axiomatic `real.deriv` so `suggest` doesn't steer
  students into it.
- Let search see unloaded modules: a static index of library theorem names and
  statement source, so `search` can say "also in
  `kdrag.contrib.analysis.cont` (not imported): has_lim_at_congr".
- A lighter `contrib.analysis.calculus` import (cont, deriv, mvt, connected,
  lhopital, ftc, rseq, series) instead of the 10 s `analysis.all`.
- `by=` could skip hypotheses already in the context instead of raising, or say
  "hypotheses are already available; `by=` takes Proof objects".
- Warn when a non-dyadic Python float becomes a real constant.
- `cases(p)` on a single Boolean could add `p` and `Not(p)` so `case(p)` works.
- `kernel.generalize([], pf)` could return `pf`, which would have prevented the
  `lim_lemma` crash.
- `pownat_ne_zero` next to `pownat_pos` (the student proved it in
  `hw5_series.py`).
- Search display: strip the `kdrag.` prefix as well as `kdrag.theories.`, and
  avoid unreduced beta-redexes and `₀` binder names in `theories.real.cont`
  statements (`has_lim_at(λx. x*x, p₀, (λx. x*x)[p₀])`).
