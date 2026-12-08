# Complex analysis in Bak & Newman order

This guide maps results in Joseph Bak and Donald J. Newman, *Complex Analysis*
(third edition, Springer UTM, 2010) to Knuckledragger declarations, with the
corresponding mathlib and Isabelle/HOL names alongside. The section numbers
were written from memory of the table of contents and still need checking
against a copy.

The development reuses real analysis rather than redoing it. A complex number
is the `kdrag.Complex` record of two reals, and limits are reduced to limits
of the real and imaginary parts, so the limit algebra of
`kdrag.contrib.analysis.rseq` (and later `cont`, `deriv`, and `integral`)
does the ε–N work.

Mathlib: [`Mathlib/Analysis/Complex`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/Basic.html).
Isabelle: [`HOL/Complex.thy`](https://isabelle.in.tum.de/library/HOL/HOL/Complex.html) and
[`HOL-Complex_Analysis`](https://isabelle.in.tum.de/library/HOL/HOL-Complex_Analysis/index.html).

## Chapter 1. The Complex Numbers

| Bak & Newman | Knuckledragger | mathlib / Isabelle |
| --- | --- | --- |
| §1.2, the field ℂ | `kdrag.Complex` with `+`, `*`, `/` in `kdrag`; `basic.neg`, `basic.sub` add the missing operations. `kdrag.theories.real.complex` has the commutative ring laws. | `Complex.ext_iff`; Isabelle `complex_eq_iff`. |
| §1.3, conjugate and modulus | `basic.conj`, `basic.norm_sq`, `basic.norm` (`= √norm_sq`). `mul_conj`, `norm_sq_mul`, `norm_mul`, `norm_conj`. `norm_eq_of_mul_self` characterizes the modulus as the nonnegative root, so later proofs never unfold `√`. | `Complex.normSq`, `Complex.norm_def`, `Complex.mul_conj`, `Complex.normSq_mul`, `norm_mul`, `Complex.norm_conj`; Isabelle `cmod`, `cmod_power2`, `norm_mult`, `complex_mod_cnj`. |
| §1.3, coordinate bounds | `abs_re_le_norm`, `abs_im_le_norm`, `norm_le_abs_re_add_abs_im`. These are the two inequalities behind every reduction to real analysis below. | `Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`, `Complex.norm_le_abs_re_add_abs_im`; Isabelle `abs_Re_le_cmod`, `abs_Im_le_cmod`. |
| §1.3, triangle inequality | `norm_add_le`. Cauchy–Schwarz `re_mul_conj_le_norm_mul_norm` is proved as Re(z w̄) ≤ \|z w̄\| = \|z\|\|w\|, then the square of \|z + w\| is expanded. | `norm_add_le` (general normed groups); Isabelle `norm_triangle_ineq`. |
| §1.4, the cubic | Gap. | |
| §1.5, topology of ℂ: sequences | `cseq.has_lim` uses the modulus. `has_lim_iff_re_im` reduces it to `rseq.has_lim` of both coordinates. `has_lim_mul` then follows from the real product, sum, and difference rules in `contrib.analysis.rseq`. | mathlib works through `Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ`; Isabelle `tendsto_Complex`. |
| §1.5, open sets, compactness, connectedness | Gap. The real versions are in `contrib.analysis.topology`, `compact`, `connected`. | |
| §1.6, stereographic projection, ∞ | `kdrag.theories.real.complex.RSphere` declares ℂ ∪ {∞}; no theorems yet. | `OnePoint ℂ`. |

For a short read-through, start with `norm_eq_of_mul_self`, then follow
`norm_mul` and `re_mul_conj_le_norm_mul_norm` to see how the square root is
kept out of solver queries. Then read `has_lim_iff_re_im`: each direction is
one coordinate inequality plus `eventually_mono`.

## Roadmap

Later chapters, with the targets each one needs from real analysis. Names in
the last column are the anchors to compare against when the statement is
written.

| Bak & Newman | Plan | mathlib / Isabelle |
| --- | --- | --- |
| Ch. 2, analytic polynomials, power series, uniqueness of power series | Complex series via `has_lim_iff_re_im` and `contrib.analysis.series`; radius of convergence by comparison with `has_sum_geom`. | `FormalMultilinearSeries.radius`, `HasFPowerSeriesOnBall`; Isabelle `Powser`. |
| Ch. 3, analyticity and Cauchy–Riemann; eᶻ, sin z, cos z | `has_deriv_at` for ℂ → ℂ as a punctured `has_lim_at` of the difference quotient, mirroring `contrib.analysis.deriv`. Cauchy–Riemann as a theorem relating it to partial derivatives of the coordinate functions. `exp` from `contrib.analysis` exp/sin/cos via `exp(x + iy) = eˣ(cos y + i sin y)`. | `HasDerivAt.real_of_complex`, `HasDerivAt.complexToReal_fderiv`, `Complex.exp_add`, `Complex.exp_ne_zero`, `Complex.norm_exp`; Isabelle `exp_add`. |
| Ch. 4, line integrals; closed curve theorem for entire functions | Integral along a C¹ path as a pair of real integrals from `contrib.analysis.integral`; `ftc` gives ∫ f′ = f(end) − f(start). Rectangle/triangle version first. | `circleIntegral`, `circleIntegral_eq_zero_of_differentiable_on_off_countable`; Isabelle `Cauchy_theorem_triangle`, `Morera_triangle`. |
| Ch. 5, Cauchy integral formula, Liouville, fundamental theorem of algebra | | `two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`, `Differentiable.apply_eq_apply_of_bounded`, `Complex.exists_root`; Isabelle `Cauchy_integral_formula_weak`, `Liouville_theorem`, `fundamental_theorem_of_algebra`. |
| Ch. 6–7, power series of analytic functions, uniqueness, maximum modulus, Morera | | `hasFPowerSeriesOnBall_of_differentiable_off_countable`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`; Isabelle `holomorphic_power_series`, `analytic_continuation`, `maximum_modulus_principle`. |
| Ch. 8–10, simply connected domains, singularities, residues, argument principle, Rouché | | Isabelle `Cauchy_theorem_global`, `winding_number`, `Residue_theorem`, `argument_principle`, `Rouche_theorem`. |
