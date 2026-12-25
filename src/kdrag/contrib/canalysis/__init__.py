"""Quantitative analysis and proof-producing exact rational approximations.

>>> from kdrag.contrib.canalysis.bounds import refine, sine_bounds, sqrt_bounds
>>> refine(sine_bounds("1/2"), "1/1000000")
|= RSet.icc(74228879/154828800, 74228881/154828800)[analysis.sin_series(1/2)]
>>> next(sqrt_bounds(2))
|= RSet.icc(2/3, 3)[Real.sqrt(2)]

Each stream yields ordinary proofs. The tolerance is the full interval width.
Use integers, fraction strings, Fraction or SMT real numerals for inputs.
Sine uses the odd-power series on [-1, 1]. Newton iteration proposes rational
endpoints, checked independently using the square and sign of the root.

The modulus module gives explicit witnesses for continuity, composition and
inverse estimates. Its forgetful lemmas recover the usual analysis predicates.
"""
