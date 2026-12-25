# contrib.sia: intuitionistic proofs from z3

Smooth infinitesimal analysis (SIA) is classically inconsistent, so it cannot use
`kd.Proof`. `IProof` is a separate judgement, and `iprove` calls z3 only on sequents
where a classical proof can be turned into an intuitionistic one.

- Gopalan Nadathur, *Correspondences between Classical, Intuitionistic and Uniform
  Provability*, TCS 2000, [arXiv cs/9809015](https://arxiv.org/abs/cs/9809015).
  Theorems 5, 6 and 8 each name rules that, if never used, make a classical proof
  intuitionistic. Rules correspond to connective polarities, so the condition can be
  checked on the formulas.
- [An Intuitionistic Micro Proof Assistant](https://www.philipzucker.com/kd_intu/), the
  nanoCoP-i version. Its SIA order lemmas are replayed in `tests/contrib/test_sia_bell.py`.

## What `iprove` accepts

1. Introduce the goal's leading `∀`, `→`, `¬`, `≠` and `∧` (always intuitionistic).
2. The rest must avoid the rules of one theorem, read off from polarities:

   | theorem | forbidden |
   |---|---|
   | 5 | `→` in the goal, `∨` in a hypothesis |
   | 6 | `→` or `∀` in the goal |
   | 8 | `→` in a hypothesis, `∨` or `∃` in the goal |

3. Terms use uninterpreted sorts and functions only, so z3 reasons with pure equality
   (a Horn theory). Arrays are allowed via `Select`, `K` and `Lambda`, only under
   Theorem 5, and never under a binder.

Hand rules, Hilbert style: `instan` (∀-elim), `modus` (modus ponens), `iweaken`,
`iforall` (generalize a schema variable) and `isubst` (instantiate one).

An `IProof` carries its schema variables `fvs` explicitly; there is no `FreshVar`
or `FreshConst`. `thm` holds however the symbols in `fvs` are reassigned, and every
other constant is rigid. Axioms have empty `fvs`. The one side condition is
weakening: a symbol may become schematic in a proof only if it does not occur in
that proof's theorem. Rules weaken automatically and refuse a symbol that is
schematic in one premise but rigid in another. A Bool schema variable can be
replaced by any formula, so a propositional schema proved once by `iprove` is
reusable.

## Why the restrictions: things z3 proves that SIA refutes

All of these are fine as far as formula shape goes. The classical principle comes in
through a theory.

| sequent | how it sneaks in |
|---|---|
| `x*x == 0 → x == 0` on `RealSort` | z3's reals are a classical field; contradicts Kock–Lawvere |
| `Store(K(0), x, 1)[y] == 0 ∨ … == 1` | read-over-write decides `x == y` |
| `(∀i. f[i] == g[i] ∨ A i) → f == g ∨ ∃i. A i` | extensionality + a disjunctive hypothesis = LPO |
| `(∀x∃y. P x y) → ∃f. P c f[c] ∧ P d f[d]` | Skolemize, then λ-abstract = choice. Vampire and E (HO) prove it; z3 happens not to |
| `g(x == c) == g(True) ∨ g(x == c) == g(False)` | a Bool argument (or an `If`) is excluded middle |

## Reformulate to avoid pain

- Use `<`, not `≤`. In SIA `<` is the primitive, with Horn and geometric axioms.
  `a ≤ b` is `¬(b < a)`: a negation, so it puts `→` in the wrong polarity. It is also not
  antisymmetric (every nilsquare `d` has `0 ≤ d ≤ 0`).
- Use function symbols, not `∃`, when the witness is unique: unique choice is
  intuitionistically valid, so Kock–Lawvere becomes
  `∀d. d·d = 0 → f[d] = f[0] + slope(f)·d`. A plain non-unique `∃` cannot be replaced by a
  function: that would be choice.
