# Complex analysis in Bak & Newman order

This guide maps results in Joseph Bak and Donald J. Newman, *Complex Analysis*
(third edition, Springer UTM, 2010) to Knuckledragger declarations, with the
corresponding mathlib and Isabelle/HOL names alongside. Chapter 1 section
numbers follow the third edition.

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
| §1.1, the field ℂ | `kdrag.Complex` with `+`, `*`, `/` in `kdrag`; `basic.neg`, `basic.sub` add the missing operations, and `basic` proves the ring laws used below (`mul_comm`, `mul_assoc`, `mul_left_comm`, `mul_add`, `mul_sub`, …) on coordinates. Real arithmetic steps that are only stable as standalone lemmas (`mul_le_mul`, `exists_mul_eq`, …) are in `_real`. | `Complex.ext_iff`; Isabelle `complex_eq_iff`. |
| §1.2, conjugate and modulus | `basic.conj`, `basic.norm_sq`, `basic.norm` (`= √norm_sq`). `mul_conj`, `norm_sq_mul`, `norm_mul`, `norm_conj`. `norm_eq_of_mul_self` characterizes the modulus as the nonnegative root, so later proofs never unfold `√`. | `Complex.normSq`, `Complex.norm_def`, `Complex.mul_conj`, `Complex.normSq_mul`, `norm_mul`, `Complex.norm_conj`; Isabelle `cmod`, `cmod_power2`, `norm_mult`, `complex_mod_cnj`. |
| §1.2, coordinate bounds | `abs_re_le_norm`, `abs_im_le_norm`, `norm_le_abs_re_add_abs_im`. These are the two inequalities behind every reduction to real analysis below. | `Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`, `Complex.norm_le_abs_re_add_abs_im`; Isabelle `abs_Re_le_cmod`, `abs_Im_le_cmod`, `cmod_le`. |
| §1.2, triangle inequality | `norm_add_le`. Cauchy–Schwarz `re_mul_conj_le_norm_mul_norm` is proved as Re(z w̄) ≤ \|z w̄\| = \|z\|\|w\|, then the square of \|z + w\| is expanded. | `norm_add_le` (general normed groups); Isabelle `norm_triangle_ineq`. |
| §1.2, polar form | `polar.cis` is cos t + i sin t for the analytic `contrib.analysis.trig` sine and cosine. `cis_mul` follows from their addition formulas, and `rcis_mul` adds angles under multiplication. `norm_cis` and `norm_rcis` compute the modulus. `exists_rcis` gives an angle in (−π, π] with radius `norm(z)` from `contrib.analysis.inverse_trig.acos`, including the zero case. Polar division, powers and roots are open. | Mathlib [`Complex.exp_mul_I`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/Trigonometric.html#Complex.exp_mul_I), [`Complex.norm_mul_exp_arg_mul_I`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Complex/Arg.html#Complex.norm_mul_exp_arg_mul_I); Isabelle `cis`, `rcis`, `norm_cis`, `complex_mod_rcis`, `cis_mult`, `rcis_mult`, `rcis_cmod_Arg`, `DeMoivre2`. |
| §1.3, the cubic | `cubic.cubic_reduction` removes the quadratic term. `cardano_nonneg` and `cardano_neg` characterize all real roots of the depressed cubic. `exists_real_cubic_root` covers every real cubic with nonzero leading coefficient. `three_distinct_real_roots_iff` proves the book's discriminant criterion, and `bombelli` gives the three roots of x³ − 15x = 4. | Mathlib [`Theorems100.cubic_depressed_eq_zero_iff` and `cubic_eq_zero_iff`](https://leanprover-community.github.io/mathlib4_docs/Archive/Wiedijk100Theorems/SolutionOfCubicQuartic.html), [`Cubic.discr`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/CubicDiscriminant.html#Cubic.discr). Isabelle [`ccbrt`, `cubic_reduction`, `cubic_basic`, and `cubic`](https://isabelle.in.tum.de/library/HOL/HOL-ex/Cubic_Quartic.html). |
| §1.4, topology of ℂ: sequences | `cseq.has_lim` uses the modulus. `has_lim_iff_re_im` reduces it to `rseq.has_lim` of both coordinates. `has_lim_mul` then follows from the real product, sum, and difference rules in `contrib.analysis.rseq`. | mathlib works through `Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ`; Isabelle `tendsto_complex_iff`. |
| §1.4 I, Proposition 1.4 | `cseq.is_cauchy_iff_re_im` and `cseq.is_cauchy_iff_exists_has_lim` reduce completeness to the real Cauchy criterion. | Mathlib [`CauchySeq`, `cauchySeq_tendsto_of_complete`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/UniformSpace/Cauchy.html). Isabelle [`Cauchy_convergent_iff`](https://isabelle.in.tum.de/library/HOL/HOL/Series.html). |
| §1.4 I, series | `cseries.has_sum` uses ordered partial sums. `has_sum_add`, `has_sum_sub`, `has_lim_zero_of_has_sum`, and `is_summable_of_norm` cover the three series properties in the text. | Mathlib [`SummationFilter.conditional ℕ`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/InfiniteSum/SummationFilter.html#SummationFilter.conditional_filter_eq_map_range) and [`Summable.of_norm`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/InfiniteSum.html#Summable.of_norm) for absolute convergence. Isabelle [`sums`, `summable_Cauchy`, `summable_LIMSEQ_zero`, `summable_norm_cancel`](https://isabelle.in.tum.de/library/HOL/HOL/Series.html). |
| §1.4 II, discs, closed sets and closure | `topology.ball`, `closed_ball`, `sphere`, `is_open`, `is_closed`, `closure`, and `boundary`. Closure is the union of the set and its boundary, and `is_closed_iff_seq_limits` gives the sequential criterion. | Mathlib [`mem_closure_iff_seq_limit`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Sequences.html#mem_closure_iff_seq_limit). Isabelle [`closed_sequentially`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Elementary_Metric_Spaces.html). |
| §1.4 II, compact sets | `compact.bolzano_weierstrass` extracts a convergent subsequence in two coordinate steps. `is_compact_iff_is_closed_and_bounded` connects the sequential definition to the textbook definition. | Mathlib [`Metric.isCompact_iff_isClosed_bounded`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Bounded.html#Metric.isCompact_iff_isClosed_bounded). Isabelle [`compact_eq_bounded_closed`, `compact_eq_seq_compact_metric`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Elementary_Metric_Spaces.html). |
| §1.4 II, Proposition 1.7 | `connected.is_polygonally_connected_of_is_region` joins two points by a finite sequence of vertices whose successive straight segments are contained in the region. | Mathlib [`IsOpen.isConnected_iff_isPathConnected`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Connected/LocallyPathConnected.html#IsOpen.isConnected_iff_isPathConnected). Isabelle [`connected_open_path_connected`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Path_Connected.html). These counterparts use continuous paths. |
| §1.4 III, Definition 1.8 | `cont.cont_within_at_iff_seq` equates the ε–δ and sequence definitions. `cont_on_add` and `cont_on_mul` prove continuity of sums and products. | Mathlib [`tendsto_nhds_iff_seq_tendsto`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Sequences.html#tendsto_nhds_iff_seq_tendsto), applied on the subtype for points of the domain. Isabelle [`continuous_on_sequentially`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Elementary_Metric_Spaces.html). |
| §1.4 III, Theorem 1.9 | `funseries.weierstrass_m_test` proves uniform convergence from a summable norm majorant. `continuous_uniform_sum_of_majorant` also gives continuity of the pointwise sum. | Mathlib [`tendstoUniformlyOn_tsum_nat` and `continuousOn_tsum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/FunctionSeries.html). Isabelle [`Weierstrass_m_test` and `uniform_limit_theorem`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Uniform_Limit.html). |
| §1.4 III, Theorem 1.10 | `partial.eq_of_zero_partials_on_region` applies the real mean value theorem on a horizontal and a vertical segment in each disc, then uses connectedness to propagate the resulting local constancy. | Related full-derivative statements are mathlib [`IsOpen.is_const_of_fderiv_eq_zero`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/MeanValue.html#IsOpen.is_const_of_fderiv_eq_zero) and Isabelle [`has_derivative_zero_unique_connected`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Derivative.html). |
| §1.5, stereographic projection, ∞ | `stereographic.embed` and `project` (points of the sphere in `r3`, a small three-space module) are inverse on the punctured sphere. `from_extended` and `to_extended` extend the bijection using `RSphereSort`, with infinity at the north pole. `tends_to_infinity_iff_embed_tends_to_north` proves the sequence criterion in Definition 1.11. | Mathlib [`stereographic`, `stereo_left_inv`, `stereo_right_inv`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/Instances/Sphere.html) and [`onePointHyperplaneHomeoUnitSphere`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Compactification/OnePoint/Sphere.html#onePointHyperplaneHomeoUnitSphere). Isabelle [`homeomorphic_punctured_sphere_affine`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Homeomorphism.html). |
| §1.5, Proposition 1.12 | `circles.plane_section_equation` gives equation (4). Sections through the north pole give line equations, and sections away from it give circle equations. `line_is_projected_plane_section` and `circle_is_projected_plane_section` prove the converse. | |

For a short read-through, start with `norm_eq_of_mul_self`, then follow
`norm_mul` and `re_mul_conj_le_norm_mul_norm` to see how the square root is
kept out of solver queries. Then read `has_lim_iff_re_im`: each direction is
one coordinate inequality plus `eventually_mono`.

`exists_rcis` uses `acos (Re z / |z|)` and chooses the sign that recovers
`Im z`. The proof keeps π when the angle is π, matching the principal range
of `Complex.arg` and Isabelle's `Arg`. A named argument function and its
uniqueness theorem are still open.

For the book's convention x³ + px = q, the Cardano radicand is
Δ = q² + 4p³/27. The usual polynomial discriminant, as in mathlib's
`Cubic.discr`, is −27Δ for x³ + px − q. The mathlib and Isabelle
radical formulas scale the depressed equation to y³ + 3Py − 2Q = 0,
so P = p/3 and Q = q/2 turn their radicand Q² + P³ into Δ/4.
Knuckledragger proves real cube-root existence, and a real root of every
depressed cubic, by the intermediate value theorem. For Δ < 0 the book
pairs complex cube roots with their conjugates; here, one real root r
factors the cubic as (x − r)(x² + r x + r² + p), whose discriminant
−3r² − 4p is positive, giving the other two roots without trigonometry.
`cardano_neg` still states the book's formula for a given complex cube
root of the radicand.

Complex series use prefixes 0 through n − 1, as in the real series
library. On natural indices this agrees with mathlib's `HasSum f s
(SummationFilter.conditional ℕ)` and Isabelle's `f sums s`. The absolute
convergence proof applies the real comparison test to each coordinate.
The real and complex M-tests share
`contrib.analysis.series.uniform_cauchy_tail_of_summable_majorant`.
The complex proof applies that same cutoff to both coordinate series
with half the requested error.

The connectedness predicate uses disjointness relative to the set and
includes the empty set, as does mathlib's `IsPreconnected`. For a region, intersecting the two open sets in a separation with the region
gives disjoint open subsets of the plane as in the book. Polygonal lines
are represented by a sequence of vertices with a finite final index.

The stereographic model uses the book's radius-1/2 sphere centered at
(0, 0, 1/2), with the projection plane at height zero. Mathlib uses the
unit sphere and a hyperplane through its center. The Knuckledragger maps
give a coordinate bijection and prove convergence at the north pole.
The circle equation uses a squared radius, and the metric circle
statement takes its square root when that squared radius is nonnegative.

## Chapter 2. Functions of the Complex Variable z

| Bak & Newman | Knuckledragger | mathlib / Isabelle |
| --- | --- | --- |
| §2.1, Definition 2.2 and the Cauchy–Riemann equations (1) | Partial derivatives are real `contrib.analysis.deriv.has_deriv_at` of the real and imaginary parts along a line. `cauchy_riemann.has_deriv_at_along_line` restricts the complex quotient to the line z + t w for \|w\| = 1, giving directional derivative d w. `cauchy_riemann` takes w = 1 and w = i: f_x = d and f_y = i d, so u_x = v_y and u_y = −v_x. | Mathlib [`HasDerivAt.comp_ofReal`, `HasDerivAt.real_of_complex`, `HasDerivAt.complexToReal_fderiv`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/RealDeriv.html). |
| §2.1, Definition 2.1 and Proposition 2.3, analytic polynomials | Necessity follows from Proposition 2.6 and `cauchy_riemann`. Sufficiency, that P_y = i P_x forces a polynomial in x + iy, needs polynomials in two real variables and is open. | |
| §2.1, Definition 2.4 | `deriv.has_deriv_at(f, d, x)` is the punctured limit `has_lim_at` of the difference quotient, with the derivative value before the base point as in `contrib.analysis.deriv`. | Mathlib [`hasDerivAt_iff_tendsto_slope`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/Slope.html#hasDerivAt_iff_tendsto_slope). Isabelle `field_differentiable`. |
| §2.1, slopes | `slope(f, x, d)` patches the difference quotient to `d` at `x`. `sub_eq_slope_mul` factors every increment through it, `cont_within_at_slope_of_has_deriv_at` makes it continuous, and `has_deriv_at_of_factorization` is the converse. `cont_within_at_of_has_deriv_at` follows. | Mathlib [`HasDerivAt.continuousAt`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/Basic.html#HasDerivAt.continuousAt). Isabelle `CARAT_DERIV`, `field_differentiable_caratheodory_at`, `field_differentiable_imp_continuous_at`. |
| §2.1, Proposition 2.5 | `has_deriv_at_add` and `has_deriv_at_mul` add or combine the slopes and use `cont.cont_within_at_add` and `cont_within_at_mul`. `has_deriv_at_inv` uses the slope (1/g(y))(1/g(x))(−s_g(y)), which factors the increment only where g ≠ 0, so it goes through `cont.exists_ne_zero_radius` and the local `has_deriv_at_of_factorization_near`. `has_deriv_at_div` is the product rule for f · (1/g) and `has_deriv_at_congr_near`. Continuity of 1/g is `cont.cont_within_at_inv`, from `cseq.has_lim_inv`. | Mathlib [`HasDerivAt.add`, `HasDerivAt.mul`, `HasDerivAt.inv`, `HasDerivAt.div`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/Mul.html). Isabelle `field_differentiable_add`, `field_differentiable_mult`. |
| §2.1, Proposition 2.6 | `polynomial.has_deriv_at_eval` factors the increment by Horner divided differences. The derivative is `divided_difference(a, n, z, z)`; the explicit formula α₁ + 2α₂z + ⋯ is open. | Mathlib [`Polynomial.hasDerivAt`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/Polynomial.html#Polynomial.hasDerivAt). |
| §2.2, lim sup | `contrib.analysis.limsup.has_limsup(a, L)` is a relation with `L` in its own extended reals `limsup.EReal`. For finite L it states the book's properties (i) and (ii); L = ∞ means unbounded above and L = −∞ means tending to −∞. `eventually_lt_of_has_limsup` and `frequently_gt_of_has_limsup` expose the two directions, and `has_limsup_unique` shows the relation is functional. Existence of the lim sup is open. | Mathlib [`Filter.limsup`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/LiminfLimsup.html), `Filter.eventually_lt_of_limsup_lt`, `Filter.frequently_lt_of_lt_limsup`. Isabelle `limsup` on `ereal` in `HOL-Library.Liminf_Limsup`. |
| §2.2, Theorem 2.8 | `powerseries.is_root_seq(r, b)` says r_k ≥ 0 and r_k^k = b_k for k ≥ 1. `contrib.analysis.root.root(x, k)` is a k-th root chosen through the intermediate value theorem, and `is_root_seq_roots` shows `roots(C)`, the sequence \|C_k\|^{1/k}, satisfies it, so the theorems below apply to the book's lim sup \|C_k\|^{1/k}. The root test is `root_test_convergence` (eventually r_k < m < 1) and `root_test_divergence` (r_k ≥ 1 infinitely often). `is_summable_of_norm_mul_limsup_lt_one` gives parts 1 and 3 for \|z\| L < 1, and `not_summable_of_one_lt_norm_mul_limsup` gives parts 2 and 3 for L = ∞ or \|z\| L > 1. Writing \|z\| L instead of \|z\| < 1/L covers L = 0 without a separate case. | Isabelle [`root_test_convergence'`, `root_test_divergence`, `abs_summable_in_conv_radius`, `not_summable_outside_conv_radius`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Summation_Tests.html), with `conv_radius` defined through an `ereal` lim sup. Mathlib [`FormalMultilinearSeries.radius_inv_eq_limsup`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/RadiusLiminf.html). |
| §2.3, Theorem 2.12 | `powerseries.eq_zero_of_vanishes_along`: if Σ\|C_k\| ρ^k converges for some ρ > 0 and the series sums to 0 at nonzero points z_i → 0 with \|z_i\| ≤ ρ, every C_k is 0. `first_coeff_eq_zero` bounds \|C_0\| ≤ \|z\| Σ\|C_(k+1)\| ρ^k through `norm_first_coeff_le`, and `has_sum_shift_eq_zero` passes to the shifted series, so induction on n kills every coefficient. The book's points need not lie in a fixed disc; here they are assumed to, which a tail of any sequence tending to 0 satisfies. | Mathlib [`HasFPowerSeriesAt.eq_zero`, `HasFPowerSeriesAt.eq_formalMultilinearSeries`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Uniqueness.html) assume the function vanishes on a neighborhood; the sequence version is closer to Isabelle's identity theorem `analytic_continuation`. |

The derivative proofs never divide inside a limit. The slope form turns
each rule into continuity of a sum or product of slopes. Division is
handled once in `field`: `mul_div_cancel` and `div_mul_cancel` instantiate
real coordinate identities stated with the denominator already cleared, and the remaining lemmas
(`mul_right_cancel`, `eq_div_of_mul_eq`, `div_eq_mul_inv`, `inv_sub_inv`)
only cancel. Equalities involving quotients are proved by multiplying
through by the nonzero denominator.

## Roadmap

Later chapters, with the targets each one needs from real analysis. Names in
the last column are the anchors to compare against when the statement is
written.

| Bak & Newman | Plan | mathlib / Isabelle |
| --- | --- | --- |
| §2.3, Theorem 2.9 | `powerseries_deriv.has_deriv_at_tsum`: if Σ\|C_n\| ρ^n converges and \|z\| < ρ, then w ↦ Σ C_n w^n (as `cseries.tsum`) has derivative Σ n C_n z^(n−1) at z. The proof uses the slope form of `deriv`: with the divided differences D_n(w, z) = w^(n−1) + w^(n−2) z + ⋯ + z^(n−1), `tsum_sub_eq_mul_slope` gives f(w) − f(z) = (w − z) Σ C_n D_n(w, z), and `norm_dd_sub_le` bounds \|D_n(w, z) − D_n(z, z)\| ≤ \|w − z\| n² r^(n−2), which `is_summable_sq_majorant` makes summable for r < ρ, so the slope is continuous at z. `dd_self` gives D_n(z, z) = n z^(n−1). The book bounds the difference quotient directly with binomial coefficients instead. | Mathlib `HasFPowerSeriesOnBall.hasFDerivAt`; Isabelle [`termdiffs`, `termdiffs_strong`](https://isabelle.in.tum.de/library/HOL/HOL/Transcendental.html). |
| §2.3, Corollaries 2.10–2.11 | `powerseries_higher`. `deriv_coeffs(C)_n = (n + 1) C_(n+1)` and `iterated_deriv_coeffs(C, m)` its m-fold iterate. `is_summable_majorant_deriv_coeffs` (from `contrib.analysis.differentiated_power_series_summable`) keeps absolute convergence on every smaller disc, and `has_sum_derivative_terms` reindexes Σ n C_n z^(n−1) as Σ D(C)_n z^n. Corollary 2.10 is `has_deriv_at_iterated_deriv_series`: the m-th series has the (m+1)-th as derivative inside the radius. Corollary 2.11 is `iterated_deriv_series_zero`: the m-th series at 0 is m! C_m, from `fact_mul_iterated_deriv_coeffs` (n! D^m(C)_n = (n+m)! C_(n+m)), which avoids division. | Mathlib `HasFPowerSeriesOnBall.fderiv`, `HasFPowerSeriesAt.factorial_smul`, `Complex.taylorSeries_eq_on_ball`; Isabelle `termdiffs`, `diffs`, `higher_deriv_power_series`. |
| Ch. 3, analyticity and Cauchy–Riemann; eᶻ, sin z, cos z | `has_deriv_at` for ℂ → ℂ as a punctured `has_lim_at` of the difference quotient, mirroring `contrib.analysis.deriv`. Cauchy–Riemann as a theorem relating it to partial derivatives of the coordinate functions. `exp` from `contrib.analysis` exp/sin/cos via `exp(x + iy) = eˣ(cos y + i sin y)`. | `HasDerivAt.real_of_complex`, `HasDerivAt.complexToReal_fderiv`, `Complex.exp_add`, `Complex.exp_ne_zero`, `Complex.norm_exp`; Isabelle `exp_add`. |
| Ch. 4, line integrals; closed curve theorem for entire functions | Integral along a C¹ path as a pair of real integrals from `contrib.analysis.integral`; `ftc` gives ∫ f′ = f(end) − f(start). Rectangle/triangle version first. | `circleIntegral`, `circleIntegral_eq_zero_of_differentiable_on_off_countable`; Isabelle `Cauchy_theorem_triangle`, `Morera_triangle`. |
| Ch. 5, Cauchy integral formula, Liouville, fundamental theorem of algebra | | `two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`, `Differentiable.apply_eq_apply_of_bounded`, `Complex.exists_root`; Isabelle `Cauchy_integral_formula_weak`, `Liouville_theorem`, `fundamental_theorem_of_algebra`. |
| Ch. 6–7, power series of analytic functions, uniqueness, maximum modulus, Morera | | `hasFPowerSeriesOnBall_of_differentiable_off_countable`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`; Isabelle `holomorphic_power_series`, `analytic_continuation`, `maximum_modulus_principle`. |
| Ch. 8–10, simply connected domains, singularities, residues, argument principle, Rouché | | Isabelle `Cauchy_theorem_global`, `winding_number`, `Residue_theorem`, `argument_principle`, `Rouche_theorem`. |
