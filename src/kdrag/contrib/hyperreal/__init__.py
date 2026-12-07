"""
Nonstandard analysis following Goldblatt's *Lectures on the Hyperreals*.

- `star`: the free ultrafilter U on ℤ and the large-set lemmas (ch. 2).
- `transfer`: Łoś's theorem and the transfer principle, as a tactic (ch. 4).
- `hyperreal`: *ℝ as ℤ-indexed real sequences mod U, ε and ω (ch. 3).
- `nsa`: infinitesimal, limited, ≈ and the standard part (ch. 5).
- `hseq`, `hlim`, `hderiv`: sequence limits, function limits, continuity and
  derivatives, as characterizations of the existing predicates (ch. 6–8).
- `hcont`: the intermediate and extreme value theorems by shadows of grid
  points (ch. 7).
- `hint`: continuous functions are integrable, since the upper and lower sums
  of an infinitely fine grid are infinitely close (ch. 9).

`README.md` maps Goldblatt section by section to these modules, Isabelle's
`HOL/Nonstandard_Analysis` and Mathlib. `PLAN.md` records the design choices.
"""
