# Real analysis in Abbott order

This guide maps results in Stephen Abbott's [*Understanding Analysis*, second edition](https://faculty.randolphcollege.edu/mordower/math443/Abbott_Understanding_Analysis.pdf)
to Knuckledragger declarations and related library proofs. Use the section
numbers to read along with the book.

## Chapter 1. The Real Numbers

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §1.1, irrationality of √2 | `kdrag.contrib.analysis.rational.irrational_sqrt_two`. The integer descent halves the numerator and denominator of a hypothetical ratio. | [mathlib's `irrational_sqrt_two`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Real/Irrational.html#irrational_sqrt_two) uses a theorem about prime square roots. |
| §1.3, completeness | `kdrag.real.rset.exists_is_lub_of_bdd_above` axiomatizes the existence of an `is_lub` witness. `is_ub_of_is_lub` and `le_of_is_lub_of_is_ub` expose its two defining properties. | [mathlib's `exists_lt_of_lt_csSup`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/ConditionallyCompleteLattice/Basic.html#exists_lt_of_lt_csSup) gets an element above a proposed smaller bound. [Isabelle/HOL's `cSup_upper` and `cSup_least`](https://isabelle.in.tum.de/website-Isabelle2025-2/dist/library/HOL/HOL/Conditionally_Complete_Lattices.html) expose the corresponding properties for `Sup`. |
| Theorem 1.4.1, nested intervals | `kdrag.real.rset.nonempty_iinter_icc_of_nested`. The proof first orders every lower endpoint below every upper endpoint, then applies `exists_between_seq` to take the least upper bound of the lower endpoints. | [mathlib's `exists_between_of_forall_le`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/ConditionallyCompleteLattice/Basic.html#exists_between_of_forall_le) isolates the same common-interpolant argument for two sets. |
| Theorem 1.4.2, Archimedean property | `kdrag.real.archimedes` chooses an integer using the real floor operation. Abbott derives the property from completeness. | [Isabelle/HOL's `reals_Archimedean3`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Real.thy) states the product-bound form for an Archimedean field. |
| Theorem 1.4.3, rational density | `kdrag.contrib.analysis.rational.exists_rational_between`. Choose a denominator finer than the interval width, then take the floor of the scaled left endpoint plus one. | [mathlib's `exists_div_btwn`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Archimedean/Basic.html#exists_div_btwn) uses the same numerator. [Isabelle/HOL's `Rats_dense_in_real`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Real.thy) starts with the ceiling of the scaled right endpoint minus one. |
| Corollary 1.4.4 and Exercise 1.4.5, irrational density | `kdrag.contrib.analysis.rational.exists_irrational_between` translates a rational from the shifted interval by √2. The separate `is_rational_sub` lemma handles rationality. | [mathlib's `exists_irrational_btwn`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Real/Irrational.html#exists_irrational_btwn) uses the same translation and a rational-translation lemma for irrationality. |
| Theorem 1.4.5, existence of √2 | `kdrag.real.sqrt_square` gives the identity for every nonnegative input through the SMT real-power operation. Abbott proves existence using a supremum. | The completeness interface above is the starting point for Abbott's version. |
| §§1.5–1.6, cardinality | The real-analysis modules have integer pairing and diagonal enumeration. The countability of ℚ, the uncountability of ℝ, and Abbott's decimal argument are gaps in the development. | [mathlib's `Data.Rat.Denumerable`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Rat/Denumerable.html) enumerates the rationals. [`Analysis.Real.Cardinality`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Cardinality.html) embeds Boolean streams in the reals by a base-three series. |

The density comparison suggests a proof structure that works with the current
real-only API. State the interval or order step directly and give the algebra
its own lemma when it has a clear statement and can be reused.

## Chapter 2. Sequences and Series

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §§2.2–2.3, sequence limits and their algebra | `kdrag.real.rseq.has_lim` and `has_lim_iff` provide the cutoff and eventual formulations. `kdrag.contrib.analysis.rseq` provides additional limit rules, including products and quotients. | [Isabelle/HOL's `lim_sequentially`](https://isabelle.in.tum.de/library/HOL/HOL/Topological_Spaces.html) exposes a cutoff from a filter limit. |
| §2.4, monotone convergence | `kdrag.real.rseq.exists_has_lim_of_monotone_of_bdd_above` chooses a least upper bound of the range. `kdrag.contrib.analysis.series.has_sum_geom` evaluates the geometric series. | [Isabelle/HOL's `LIMSEQ_incseq_SUP`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Limits.thy) also uses the supremum of the range. Its order-limit criterion lets it state the cutoff step directly. |
| §2.5, subsequences and Bolzano–Weierstrass | `kdrag.contrib.analysis.subsequence.bolzano_weierstrass` separates finding a cluster point from choosing increasing indices that approach it. | [mathlib's sequence compactness interface](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Sequences.html) uses strictly increasing index maps and eventual or frequent membership. |
| §2.6, the Cauchy criterion | `kdrag.contrib.analysis.cauchy.is_cauchy_iff_exists_has_lim` uses Bolzano–Weierstrass and the fact that a convergent subsequence of a Cauchy sequence determines the whole limit. | [mathlib's `cauchySeq_tendsto_of_complete`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/UniformSpace/Cauchy.html#cauchySeq_tendsto_of_complete) packages limit existence in the completeness interface. Its [`tendsto_nhds_of_cauchySeq_of_subseq`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/UniformSpace/Cauchy.html#tendsto_nhds_of_cauchySeq_of_subseq) is the direct analogue of the whole-sequence step. |
| §2.7, series tests | `kdrag.contrib.analysis.series` derives its finite-tail criterion from the Cauchy criterion on partial sums. Comparison and absolute convergence use that finite-tail estimate. | [Isabelle/HOL's `summable_Cauchy`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Series.thy) exposes the same ordered finite tails. [mathlib's `summable_iff_cauchySeq_finset`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/InfiniteSum/Group.html#summable_iff_cauchySeq_finset) indexes partial sums by arbitrary finite sets. That is an unconditional notion of summability, and Abbott's ordered series may converge conditionally. |
| §2.8, double summations | `kdrag.contrib.analysis.double_sum.finsum_diagonal_le_row_bounds` bounds each finite prefix of the diagonal enumeration of a nonnegative array. The general exchange of absolutely convergent iterated sums is a gap. | The finite-set formulation above places no order on the indices. |

## Chapter 3. Basic Topology of ℝ

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §3.2, open and closed sets | `kdrag.real` defines openness with balls and closedness by open complement. `kdrag.contrib.analysis.topology` translates between closure and sequence limits. `mem_of_has_lim_of_eventually_mem` uses the open complement to rule out a limit outside the closed set. | [mathlib's `mem_closure_iff_seq_limit` and `isSeqClosed_iff_isClosed`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Sequences.html) expose the same sequence interface. [Isabelle/HOL's `closed_sequentially`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Topological_Spaces.thy) uses eventual membership to retain the limit. |
| §§3.3.1–3.3.4, sequential compactness | `kdrag.contrib.analysis.compact.is_compact` uses convergent subsequences. The closed-and-bounded characterization uses Bolzano–Weierstrass in one direction and uniqueness of limits and boundedness of convergent sequences in the other. | [mathlib distinguishes `IsCompact` from `IsSeqCompact`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Sequences.html). [Isabelle/HOL's sequential compactness theory](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Analysis/Elementary_Topology.thy) also uses strictly increasing subsequence indices. |
| Theorem 3.3.5, nested compact sets | `nonempty_iinter_of_nested_closed_of_is_compact_first` extracts one convergent subsequence in the first set. Closedness then retains its limit in every set where the subsequence eventually lies. `nonempty_iinter_of_nested_compact` gives Abbott's statement. | [Mathlib's nested-sequence theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Compactness/Compact.html#IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed) has the same split between the compact first set and the closed family. |
| Theorem 3.3.8, Heine–Borel | The general open-cover equivalence is a gap. `kdrag.contrib.analysis.null_cover.exists_finite_prefix_of_compact_interval_cover` supplies the countable open-interval cover case used in §7.6. | [Mathlib's `IsCompact.elim_finite_subcover`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Compactness/Compact.html#IsCompact.elim_finite_subcover) applies to an arbitrary open cover. |
| §3.4, connected sets | `kdrag.contrib.analysis.connected.is_connected` forbids a partition into two nonempty, disjoint sides whose closures miss each other's side. `is_connected_iff_seq` turns contact with the closure into a convergent sequence. The two order lemmas characterize connected sets by containing points between their endpoints. | [Mathlib's `IsPreconnected`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Connected/Basic.html#IsPreconnected) also includes the empty set. [`isPreconnected_iff_ordConnected`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Order/IntermediateValue.html#isPreconnected_iff_ordConnected) is the order characterization. |
| §§3.1, 3.4–3.5, Cantor set, perfect sets, and Baire's theorem | The Cantor set construction, perfect-set results, and Baire's theorem are gaps in this development. | [Mathlib's Baire theorem for complete metric spaces](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Baire/CompleteMetrizable.html) uses a nested closed-ball construction. |


## Chapter 4. Functional Limits and Continuity

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §§4.2–4.3, limits and continuity | `kdrag.real.has_lim_at` uses a punctured neighborhood. The predicates `cont_within_at` and `cont_on` in `kdrag.contrib.analysis.cont` restrict the nearby inputs to the given set and use the function value at the center. | [Mathlib's `Metric.continuousWithinAt_iff`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Pseudo/Defs.html#Metric.continuousWithinAt_iff) exposes the same ε–δ test from a neighborhood-based definition. [Isabelle's `continuous_on_subset` and `continuous_on_compose`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Topological_Spaces.thy) show how the domain restriction travels through those rules. |
| Theorem 4.4.1, compact images | `kdrag.contrib.analysis.compact.is_compact_image` chooses a preimage for each sequence term, extracts a convergent subsequence in the domain, and carries the same indices back to the image. | [Mathlib's `IsCompact.image_of_continuousOn`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Compactness/Compact.html#IsCompact.image_of_continuousOn) transfers a cluster point through a continuous map using filters. |
| Theorem 4.4.2, extreme values | `extreme_value_theorem` finds the least and greatest values in the compact image, then chooses input points that attain them. Read `exists_extrema_of_is_compact` for the use of completeness. | [Mathlib's `IsCompact.exists_isMinOn`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Order/Compact.html#IsCompact.exists_isMinOn) and [Isabelle's `continuous_attains_sup`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Topological_Spaces.thy) use the same compact-image argument. |
| Theorem 4.4.7 and Exercise 4.4.9, uniform continuity | `uniform_cont_on_of_is_compact` fixes one tolerance at which uniform continuity would fail and extracts a convergent subsequence from one side of the resulting pairs. Then local continuity rules out the failure. `uniform_cont_on_of_lipschitz_on` and the square-root example distinguish the two conditions. | [Isabelle's `compact_uniformly_continuous`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Analysis/Elementary_Metric_Spaces.thy) uses the finite-cover argument through its equicontinuity lemma. [Mathlib's `IsCompact.uniformContinuousOn_of_continuous`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/UniformSpace/HeineCantor.html#IsCompact.uniformContinuousOn_of_continuous) applies Heine–Cantor to the domain subtype. |
| Theorems 4.5.1–4.5.2, the intermediate value theorem | `kdrag.contrib.analysis.connected.intermediate_value` applies connectedness to the image of the interval. `kdrag.contrib.analysis.ivt.intermediate_value_of_nested_intervals` follows Abbott's second proof on p. 138. | [Isabelle's `IVT'`](https://isabelle.in.tum.de/website-Isabelle2023/dist/library/HOL/HOL/Topological_Spaces.html) also uses the connected image. [Mathlib's `intermediate_value_Icc`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Order/IntermediateValue.html#intermediate_value_Icc) states the result as inclusion of the interval of values in the image. |
| §4.6, sets of discontinuity | `kdrag.contrib.analysis.oscillation` proves that fixed oscillation sets on a closed domain are closed and that their countable union is the discontinuity set. The same lemmas feed into §7.6. The one-sided limit and jump-discontinuity development is a gap. | The proof is organized around Abbott's α-continuity and the sets of points that fail it. |

For a short read-through, start with the extreme-value theorem and trace its
two witnesses from the image back to the domain. Then read the two IVT proofs
side by side. In the bisection proof, follow `_bisection_invariant` to see what
is preserved, then `_level_of_mem_every_bracket` to see where continuity is
used. The target level remains bracketed at every step, so both endpoint
values cannot be closer to the limiting value than the level itself is.


## Chapter 5. The Derivative

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §5.2, the derivative and its rules | `kdrag.contrib.analysis.deriv.has_deriv_at` is the punctured limit of the difference quotient. `has_deriv_at_iff_remainder` expresses the same derivative by how well the tangent line approximates the function. The chain rule extends each slope continuously to the base point before composing. | [Mathlib's `hasDerivAt_iff_tendsto_slope`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/Slope.html#hasDerivAt_iff_tendsto_slope) and [Isabelle's `has_field_derivative_iff`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Deriv.thy#L736) recover the slope-limit characterization from a linear approximation. |
| Theorem 5.2.6, interior extrema | `deriv_eq_zero_of_interior_extremum` takes a short step to each side of the point. A nonzero derivative gives a higher value on one side and a lower value on the other. | [Isabelle's `DERIV_local_max` and `DERIV_local_min`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Deriv.thy) apply local increase and decrease lemmas to rule out both signs of the derivative. |
| Theorem 5.2.7, Darboux | `kdrag.contrib.analysis.darboux.darboux` subtracts a line with the target slope. Opposite endpoint derivatives force an extremum into the interior. The step that rules out each endpoint uses the same directional lemma as the interior-extremum proof. | [Mathlib's `exists_hasDerivWithinAt_eq_of_gt_of_lt`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Darboux.html#exists_hasDerivWithinAt_eq_of_gt_of_lt) makes the same line subtraction. It uses derivatives within the closed interval, so its endpoint argument only needs directions into the interval. |
| Theorems 5.3.1–5.3.2, Rolle and mean value | `kdrag.contrib.analysis.mvt.rolle` finds an interior extremum from equal endpoint values. `mean_value_theorem` first subtracts the secant line's slope, then applies Rolle. `abs_increment_le_of_abs_deriv_le` turns the conclusion into a bound on increments. | [Mathlib's `exists_hasDerivAt_eq_zero`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/LocalExtr/Rolle.html#exists_hasDerivAt_eq_zero) uses a separate interior-extremum existence lemma. [Isabelle's `mvt`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Deriv.thy#L1531) also applies Rolle to the function after subtracting a line. [Mathlib's mean value proof](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/MeanValue.html#exists_hasDerivAt_eq_slope) specializes Cauchy's theorem to the identity function. |
| §5.4 and related gaps | The continuous nowhere-differentiable example and Cauchy's mean value theorem are gaps. `kdrag.contrib.analysis.lhopital.lhopital_of_secant` transfers a limit once given the secant identity. | [Mathlib's Cauchy mean value theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/MeanValue.html#exists_ratio_hasDerivAt_eq_ratio_slope) states the secant identity after clearing denominators. |

For a short read-through, start with
`exists_nearby_value_in_derivative_direction`. Its remainder estimate uses
half the magnitude of the derivative as the error tolerance, so the
remainder cannot reverse the sign of the linear term. Then compare the two
uses. Fermat takes steps to both sides of one proposed extremum. Darboux
takes steps inward from both endpoints to locate an interior extremum.

## Chapter 6. Sequences and Series of Functions

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §6.2, uniform convergence and the Cauchy criterion | In `funseq.has_uniform_lim_on`, the cutoff sits outside the quantifier over points of the domain. The Cauchy criterion first finds the pointwise limit by real completeness, then passes a common tail bound to that limit. | [Mathlib's `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/UniformSpace/UniformConvergence.html#UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto) packages the second step on its own. [Isabelle's `uniformly_convergent_eq_cauchy`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Uniform_Limit.html#:~:text=lemma%20uniformly_convergent_eq_cauchy) states the full criterion in cutoff form. |
| §6.3, continuity and differentiation of limits | `funseq.cont_on_of_has_uniform_lim_on` spends a third of the error on each of two approximations and the continuity of one approximant. In `diff_limit`, the mean value theorem bounds increments of differences of approximants. This estimate gives both the derivative of the limit and the uniform Cauchy property from convergence at one point. | [Isabelle's `uniform_limit_theorem`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Uniform_Limit.html#:~:text=theorem%20uniform_limit_theorem) lets continuity hold eventually. [Mathlib's `uniformCauchySeqOnFilter_of_fderiv` and derivative limit theorems](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/UniformLimitsDeriv.html#uniformCauchySeqOnFilter_of_fderiv) use the same increment estimate locally. |
| §6.4, function series | `funseries` states the limit theorems for the sequence of partial sums. The M-test applies the uniform Cauchy criterion after bounding a finite tail by the corresponding tail of the real majorant. | [Mathlib's `tendstoUniformlyOn_tsum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/FunctionSeries.html#tendstoUniformlyOn_tsum) and [Isabelle's `Weierstrass_m_test_ev`](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Uniform_Limit.html#:~:text=proposition%20Weierstrass_m_test_ev) prove convergence to the pointwise sum. Isabelle bounds the infinite tail directly and allows the majorant bound to start partway through the series. |
| §6.5, power series | `powerseries` uses a geometric majorant on smaller intervals and `abel.abel_tail_bound` at a convergent endpoint. In `power_series_derivative`, choosing a strictly smaller radius absorbs the factor of `n + 1` before applying the differentiable limit theorem. | Compare [Mathlib's uniform convergence on smaller balls](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Basic.html#HasFPowerSeriesOnBall.tendstoUniformlyOn) and [its finite summation-by-parts identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Module.html#Finset.sum_Ico_by_parts). |
| §6.6, Taylor series | `taylor.taylor_formula` recovers the coefficients of a convergent power series from iterated derivatives. For `lagrange_remainder`, fix the evaluation point, vary the polynomial's center, and apply Rolle to the error after subtracting a multiple of the remainder weight. | [Mathlib's `taylor_mean_remainder_lagrange`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Taylor.html#taylor_mean_remainder_lagrange) fixes the evaluation point and varies the center in its general remainder theorem, then chooses the Lagrange weight. |
| §6.7, approximation | `weierstrass` builds Bernstein polynomials by repeated linear blending. `interpolation` uses a fine grid and linear interpolation between adjacent grid values. Both use uniform continuity to choose the grid scale. | [Mathlib's `bernsteinApproximation_uniform`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Bernstein.html#bernsteinApproximation_uniform) writes the blend as a binomial sum and controls the far samples by its variance. |

Read `exists_uniform_cauchy_cutoff` and
`has_uniform_lim_on_of_uniform_cauchy_on_of_has_pointwise_lim_on` together.
Fix a late index and a point, then pass the other index to infinity in the
closed bound `eps / 2`. The cutoff was chosen before the point, so the bound
works across the domain. The completeness part of Theorem 6.2.5 only supplies
the pointwise limit used by this argument.

## Chapter 7. The Riemann Integral

| Abbott | Knuckledragger | Related proofs |
| --- | --- | --- |
| §7.2, Darboux sums and integrability | `darboux_integral.has_darboux_integral` asks for a common value of the supremum of lower sums and the infimum of upper sums. The small-gap criterion uses a common refinement. For continuous functions, uniform continuity supplies a single positive radius that works across the interval. | [Mathlib's box integral Cauchy criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/BoxIntegral/Basic.html#BoxIntegral.integrable_iff_cauchy_basis) compares two tagged sums. Its [Riemann integration parameters](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/BoxIntegral/Partition/Filter.html#BoxIntegral.IntegrationParams.RCond) require a constant gauge. |
| §7.3, examples and endpoint trimming | `darboux_interval` spends part of the error budget on a short cell at the troublesome endpoint. For the Dirichlet function, `darboux_discontinuity` bounds every partition gap below by the interval length because the function takes both values in each positive-width cell. | Compare [Mathlib's continuous box integrability theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/BoxIntegral/Basic.html#BoxIntegral.integrable_of_continuousOn) for the regular case. |
| §7.4, properties of the integral | `darboux_split` clips a partition at the split point. `darboux_algebra` handles linearity and order. `darboux_limit` widens the heights of an approximant's partition to prove integrability of the uniform limit, then bounds the error in the integral values. | [Mathlib's adjacent-interval identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.html#intervalIntegral.integral_add_adjacent_intervals) and [norm bound for the interval integral](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.html#intervalIntegral.norm_integral_le_of_norm_le_const) isolate the same identities for the oriented Lebesgue integral. |
| §7.5, fundamental theorem | In `darboux_ftc`, the mean value theorem bounds each increment of an antiderivative between its lower and upper rectangles, and the increments telescope. In the other direction, subtract two prefix integrals and bound the integral on the short interval by comparing the integrand to its value at the base point. | [Isabelle's Henstock–Kurzweil FTC](https://isabelle.in.tum.de/library/HOL/HOL-Analysis/Henstock_Kurzweil_Integration.html#:~:text=theorem%20fundamental_theorem_of_calculus) telescopes local derivative estimates for a gauge-fine tagged partition. [Mathlib's `integral_hasDerivAt_right`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.html#intervalIntegral.integral_hasDerivAt_right) differentiates the oriented interval integral at its upper endpoint. |
| §7.6, Lebesgue criterion | `oscillation` expresses discontinuities as a countable union of closed bad sets, one per positive oscillation scale. `lebesgue_necessity` covers the large-gap cells and the finitely many vertices of a small-gap partition. `lebesgue_criterion` uses compactness to get a short finite cover at a chosen scale. Its fine partition spends the error budget on small oscillations outside the cover and short total length inside it. | [Mathlib's box integrability from boundedness and continuity almost everywhere](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/BoxIntegral/Basic.html#BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt) makes the same two estimates for a common refinement of tagged partitions, using an open set of small measure. It corresponds to the sufficiency direction. |

For §7.5, read `abs_darboux_integral_sub_const_le` before
`has_deriv_at_of_darboux_prefix_integrals`. The width in the error bound is
exactly the factor needed for the derivative remainder. The same estimate
applied to the difference of two functions controls the integral in §7.4.

In §7.6, follow one positive oscillation scale through both directions.
A small Darboux gap forces the cells with large oscillation to have small
total width. Conversely, a short cover of the bad set lets the proof choose
a fine partition with a small gap. The proof uses
`exists_tagged_partition_is_fine` from the gauge development to obtain
that partition. The integral value in the criterion is defined by Darboux
sums. The gauge FTC in `ftc` uses the separate `has_integral` predicate.

## Tactic ideas

Collect automation ideas from the chapter reviews here. For an operation
specific to a theory, start with a Python function that takes the proof state
and calls existing tactics. Put it next to the lemmas it uses so the proof
can import it directly.

### Combine eventual hypotheses

`kdrag.contrib.analysis.rseq.eventually_from(l, hp, hq)` takes two
hypotheses `eventually(P)` and `eventually(Q)` for a goal `eventually(R)`.
It returns a fresh index `j` and leaves the pointwise goal `R[j]` under
`P[j]` and `Q[j]`, using `eventually_and` and `eventually_mono`. The
product and quotient limit proofs use it to separate tail management
from the pointwise algebra.

[Lean's `filter_upwards`](https://leanprover-community.github.io/mathlib-phrasebook/Filters/Proving-limits/) ·
[Isabelle's `eventually_elim`](https://isabelle.in.tum.de/website-Isabelle2025-1/dist/library/HOL/HOL-Analysis/Uniform_Limit.html) ·
[Original Knuckledragger discussion](https://github.com/philzook58/knuckledragger/issues/147)

### Apply continuity rules to compound expressions

Mathlib's `fun_prop` and Isabelle's `continuous_intros` rules compose basic
continuity lemmas. A small Knuckledragger experiment could follow the shape
of `lim_lemma` for real sequences, using an explicit table of rules for
constants, arithmetic, and composition. Domain membership and nonzero
denominators should remain visible as premises. The continuity step in
`has_deriv_at_comp` and the limit arithmetic in the derivative rules provide
places to measure whether a helper earns its keep.

[Mathlib's `fun_prop`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/FunProp.html) ·
[Isabelle's `continuous_on_compose` rule](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Topological_Spaces.thy)

Isabelle applies the same approach to derivative goals with
[`derivative_eq_intros`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/HOL/Deriv.thy#L514).
The derivative of the shifted function in the mean value proof is a small
example for comparing explicit rule application with a rule-table helper.

### Lift pointwise inequalities through weighted sums

Mathlib's box integrability proof uses `gcongr` for multiplying a pointwise
inequality by a nonnegative volume. For the Darboux proofs, a small experiment
would take an explicit cell inequality and apply the existing weighted-gap
comparison to generate the cell-width and index premises. Compare
`_weighted_gap_le` and `_gap_le_of_cell_budgets` before adding a helper.

[Mathlib's box integrability proof](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Analysis/BoxIntegral/Basic.lean) ·
[Mathlib's `gcongr` tactic](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/GCongr/Core.html)


## Defined real functions

`sine.sin_series` and `cos.cos_series` are the sums of their factorial series. The
lemmas in `trig` use these same functions and prove their derivatives, addition
laws, parity, and the Pythagorean and half-angle identities. `inverse_trig`
defines π as twice the zero of cosine between 3.14159/2 and 3.14160/2.
Rational partial sums and geometric tail bounds certify the endpoint signs.
The intermediate value theorem and monotonicity characterize the principal
inverse sine and cosine.

`exp.exp` is the sum of the exponential series. `log.ln` selects its unique
inverse on the positive reals, and `log.pow` defines real powers via
`exp(y * ln(x))` for positive bases. For limits and derivatives use `cont.lim`
and `differentiable.deriv`; their specifications use the punctured limit and
difference quotient. The global sum and product rules require differentiable
operands. `polynomial` proves the closure laws for functions represented by
polynomial expressions, and `sqrt.sqrt_bnd` proves the Babylonian bounds at a
given refinement depth, including for zero.

These are analysis definitions. The uninterpreted declarations in `kdrag.real`
and their opt-in legacy axioms have separate SMT symbols.
