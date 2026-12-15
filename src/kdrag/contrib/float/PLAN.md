# contrib.float — plan

Status: in progress, 2026-12-09. Branch `contrib-float`, off main 64af61ad.
The spike scripts behind the measurements below were run locally and are not in the repository.

## Goal

A theory of binary floating point (and fixed point) connected to `RealSort`, good enough to

1. state and prove the classic exactness and error-bound theorems (Sterbenz, 2Sum, Fast2Sum, TwoProd, Veltkamp, `|RN(x) - x| <= 2^-p |x| + 2^(emin-1)`),
2. do round-off error analysis of small straight-line programs (the Gappa/FPTaylor/VCFloat problem),
3. later: say what a concrete numpy / arb / C computation guarantees.

## Shape of the theory (recommended)

Two layers plus bridges. The real-side layer is the theory; the bit-level layer is for brute force.

```
 reals (z3 RealSort)                       bits (z3 FPSort / BitVec)
 ───────────────────                       ─────────────────────────
 bpow, binades (mag)                       z3 fp.add/mul/... on FPSort(e, s)
 formats: FIX(e), FLX(p), FLT(p, emin)     contrib.float.fixed BV fixed point
 rounding *relations* is_rnd_dn/up/n       exhaustive / bit-blasted facts
 standard model |f - x| <= u|x| + eta      (Sterbenz, Fast2Sum, FP8 tables)
          ▲                                          │
          └──────────── bridge (per format/op) ──────┘
             fixed point: provable;  IEEE: axiom or tested, see D5
```

### D1. Follow Flocq, radix 2 only

Flocq (Boldo & Melquiond) is the best-documented formal theory, it has a textbook (below), and Gappa uses the same notions.
Keep its names in snake_case (`bpow`, `mag`, `cexp`, `generic_format`, `Rnd_N_pt` → `is_rnd_n`, `ulp`, `succ`, `pred`).
Fix β = 2. This keeps the arithmetic concrete for z3 (see the abstraction-level preference). Decimal floats are out of scope.

Mathlib has no floats, but `Int.log 2 x` is Flocq's `mag x - 1`, and `Int.zpow_log_le_self` / `Int.lt_zpow_succ_log_self` are `exists_bpow_le_lt` below.

### D2. Relational first

Flocq's rounding predicates are already relations:

```
is_rnd_dn(F, x, f) := F f ∧ f <= x ∧ ∀ g, F g → g <= x → g <= f
is_rnd_n(F, x, f)  := F f ∧ ∀ g, F g → |f - x| <= |g - x|
```

An IEEE operation is "the result f satisfies `is_rnd_ne(FLT(53, -1074), a + b, f)`". A float program becomes a conjunction of such constraints on fresh intermediate variables (SSA).
Most theorems never need a rounding *function*, nor a `mag` *function*. For the bridge, the witness is the actual float.
A functional `round` comes later via `kd.tactics.choose_fun` on the existence theorem, only when a statement needs it.

There are two strengths of relation:

- exact: `is_rnd_n` / `is_rnd_dn`. Needed for exactness theorems (Sterbenz, error-free transformations).
- approximate, Higham's "standard model": `|f - x| <= u * |x| + eta`. It is linear in f when u and eta are numerals, so it is z3-friendly. Use it for error analysis of larger programs. The bridge theorem `is_rnd_n(FLT(p, emin), x, f) → |f - x| <= 2^-p |x| + 2^(emin-1)` is why3's `round_bound_ne` (already quoted in `contrib/junk_drawer/theories/float.py`).

### D3. Formats as concrete existential predicates first

Flocq has both `generic_format fexp` (needs `mag`/`cexp`) and per-family existential formats:

```
is_fix(e, x)      := ∃ m:Int, x == m * bpow(e)
is_flx(p, x)      := ∃ m e:Int, x == m * bpow(e) ∧ |m| < 2^p
is_flt(p, emin, x):= ∃ m e:Int, x == m * bpow(e) ∧ |m| < 2^p ∧ e >= emin
```

Start with these; they need no `mag`. Add `generic_format`/`cexp`/`ulp` only when a theorem needs them, then prove the equivalence as Flocq does (`FLT_format_generic`).
Key reuse (Flocq's trick): inside one binade `[2^e, 2^(e+1))`, FLX(p) coincides with FIX(e - p + 1). Rounding in FLX/FLT therefore reduces to fixed-point rounding, which is a `ToInt` (floor). That is why fixed point comes first (M1).

Open technical point: symbolic `p` vs numerals. `bpow(53)` needs a lemma `bpow(53) == 2**53` (repeated `bpow_add`, or a small computation tactic). Prove the parametric theorems for symbolic `p, emin`. Then instantiate them for binary16/32/64 and the FP8 formats.

### D4. Bit level = brute force that is a real proof

z3 bit-blasts `FPSort` statements. For small formats it amounts to exhaustive checking, and the result is a genuine `kd.prove` theorem with no axioms.
Uses:
- exhaustive facts about tiny ML formats (FP8/FP6/FP4);
- exactness facts that stay inside FP, up to F64. Exactness is stated as "RTN and RTP results agree" (use `fpEQ`, not `==`, or −0 ≠ +0 bites);
- counterexample search before investing in a parametric proof (quickcheck/nitpick role).

Non-IEEE ML formats (OCP E4M3FN: no infinities, a single NaN pattern) are not z3 `FPSort`s. They need a BV decoding to reals, using gfloat as the reference semantics.

### D5. The IEEE bridge: trust story (decision needed)

Spike result: z3 cannot prove `fpToReal(fpAdd(RNE,a,b)) == fpToReal(fpRealToFP(RNE, R(a)+R(b), S))` beyond an 8-bit add (17 s). 8-bit mul and F16 time out at 60 s.
So the IEEE bridge cannot be a proved theorem for real formats. Options:

- **A. Axiom schema** `fp_add_spec(S, rm)`: `finite(a), finite(b), finite(a⊕b) → is_rnd(rm, FLT(p,emin), R(a)+R(b), R(a⊕b))`. This is literally the SMT-LIB FP semantics (Brain–Tinelli–Rümmer–Wahl 2015), so it says "z3 implements its spec".
  Validate it by (i) an exhaustive ground-evaluation check for 8-bit formats (Python `Fraction` vs `z3.simplify`, not a kdrag proof), and (ii) differential testing on F32/F64 against z3 `simplify` and hardware.
  Needed when mixing with bit-level code, e.g. `contrib.cbmc` C floats.
- **B. No bridge.** Theorems are about anything satisfying the IEEE rounding relations. Runtime trust is "the platform follows IEEE 754" (true for numpy/Python on SSE2; false for x87 extended, FMA contraction, `-ffast-math`). This is the VCFloat/LAProof position (they trust Flocq's spec).

Recommendation: B by default; A as an opt-in `contrib.float.ieee` module only after you approve the axiom.

### D6. Fixed point unifies

`FIX(e)` is a Flocq format, and Gappa has `fixed<e, mode>`. contrib.float does **not** use the old theory modules (now `contrib.junk_drawer.theories`), so the BV fixed-point type is our own: a BitVec with `to_real = BV2Int(x) * 2^e`.
For fixed point the bridge *is provable*: `FIX_format(e)[to_real x]` is linear, and add/truncating-mul over BV are small enough to prove `rnd_dn_pt(FIX_format(e), exact, result)` without overflow.
The SMT fixed-point theory (Baranowski, He, Lechner, Nguyen, Rakamarić, IJCAR 2020; already cited in `fixed.py`) gives the op set: add/sub/mul/div × {truncate, round-nearest} × {wrap, saturate}.

### D7. Gappa: yes, as an oracle

Gappa 1.4.2 works from the PATH. Its Coq support library is not needed here.
It is the "auto" of this domain: interval bounds with built-in rounding operators. Plan:
1. Fix `kdrag/solvers/gappa.py`: use `shutil.which` instead of `binpath("gappa/src/gappa")`, a temp file instead of `/tmp/gappa.g`, and parse `in [lo, hi]` into `RealVal`s.
   Print our rounding ops as `float<p, emin, ne>(…)` / `fixed<e, dn>(…)`.
2. Use Gappa's numeric bounds as `have` targets that z3 checks.
3. Later, maybe replay. `gappa -Bcoq` on `a*b+c` (rel. error, binary64, inputs in [1,2]) is 437 lines using ~15 Gappa library lemmas (`rounding_float`, `rel_of_fix_float_ne`, `mul_pp`, `div_pp`, `abs_of_bnd_p`, `flt_of_float`, `fix_of_flt_bnd`, …).
   Proving those lemmas once in kdrag would make Gappa a certificate-producing tactic (Melquiond's design).

## Spike data (2026-12-09, z3 5.5.0, 60–120 s limits, 4–6 GB cap)

The pure-FP queries were run with z3; bitwuzla used the same queries exported to SMT-LIB.

| statement | E3M3 (7b) | F16 | BF16 | F32 | F64 |
|---|---|---|---|---|---|
| Sterbenz, pure FP (RTN==RTP) | 0.02 s | 0.06 s | 0.10 s | 0.21 s | 3.3 s |
| Fast2Sum both subtractions exact, pure FP | 0.12 s | 1.2 s | 1.3 s | 7.3 s | – |
| Sterbenz stated with `fpToReal` | 0.8 s | timeout | | | |
| add rel. error `<= 2^-p` with `fpToReal` | 16 s | timeout | | | |
| add rel. error via exact widening, z3 | 0.8 s | 55 s | timeout | timeout | |
| same, **bitwuzla** | OOM (>4 GB) | **7.6 s** | | | |
| add is nearest (widening), bitwuzla | OOM (>4 GB) | 11.5 s | | | |

Takeaways:
- anything mixing `fpToReal` with real arithmetic dies at 16 bits;
- exactness facts stated in FP scale to F64;
- bitwuzla is several times faster than z3 on F16 FP, though it ran out of memory on the odd 7-bit widened query (it is installed; kdrag's `prove(solver=...)` could gain a "bitwuzla" entry, but that is a trust decision);
- error bounds for F32/F64 must come from the real-side theory, not bit-blasting.

**cvc5 vs z3 vs bitwuzla** (42 queries, 60 s / 4 GB each, 5 jobs in parallel, so times are inflated).
cvc5 1.3.2 accepts only Float32/Float64 by default; other sizes need `--fp-exp` ("experimental, known issues").

| query | z3 5.5 | cvc5 | cvc5 --fp-exp | bitwuzla |
|---|---|---|---|---|
| Sterbenz pure FP, F64 | 1.1 s | 1.3 s | 1.3 s | **0.4 s** |
| Fast2Sum pure FP, F32 | 14 s | 9.8 s | 10 s | **3.7 s** |
| Fast2Sum pure FP, F64 | timeout | timeout | timeout | **10 s** |
| add rel. error by widening, F16 | timeout | n/a | 14 s | **5.5 s** |
| any `fp.to_real` query, F16 and up | timeout | timeout | timeout | n/a (no reals) |
| `fp.to_real` queries, 7-bit | 13–26 s on 3 of 6 | n/a | 35 s on 1 of 6 | n/a |

cvc5 is not better at floats here: about z3's speed on pure FP, and no better on FP + reals. Bitwuzla wins every pure-FP query. Nothing scales on FP + reals.

z3 also refuted two of my own first-draft statements:
- "every step of 2Sum is exact" is false, because `s - a` can round. Only the final error term is exact.
- in E3M3, `a = -1.5, b = 15` gives a finite `s` but an intermediate overflow to ∞ and a NaN error term. This is the 2Sum overflow non-robustness of Boldo–Graillat–Muller ("On the robustness of the 2Sum and Fast2Sum algorithms", TOMS 2017).

So brute force on tiny formats is a good sanity check before proving parametric statements.

kdrag real side (**0.38 s total**): `bpow` (recursive on Int), `bpow_succ`, `bpow_pos`, `bpow_add`, `bpow_neg`, `bpow_ge_succ`, `_exists_int_gt_inv` (Archimedes via `ToInt`), `exists_bpow_le_lt` (∀ x > 0, ∃ e, 2^e <= x < 2^(e+1)).
The binade lemma needed `x` fixed before inducting on `n`, so the IH is ground in `x`.

## Milestones

**M0 — scaffolding.** README with book-section ↔ kdrag ↔ Flocq ↔ Isabelle/Lean name map (like contrib/hyperreal). Gappa printer fix (could be its own small PR).

**M1 — fixed-point vertical slice.** `bpow` lemmas (spiked); `is_fix`; `is_rnd_dn/up/n/ne` relations; existence of FIX rounding via `ToInt`; `|rnd(x) - x| < 2^e` and `<= 2^(e-1)` for nearest.
Bridge to our own BV ops (`contrib.float.fixed`), *proved*: add exact, truncating mul is `is_rnd_dn`, saturation.
Challenge: Q15 multiply and saturating accumulate.

**M2 — FLX/FLT.** Binade lemma (spiked) → reduce to M1. Existence of RN/RD/RU in FLX and FLT. `relative_error_N` (`<= 2^-p |x|` in FLX), why3's `round_bound_ne` for FLT, monotonicity, idempotence (`round_generic`), Sterbenz parametric in p, emin.
Instantiate for binary16/32/64.
Every parametric theorem gets a bit-level twin checked on F16/F32 by `kd.prove` over FPSort as a regression test of the statement.

**M3 — error-free transformations (Boldo–Melquiond ch. on EFTs, Handbook).** Fast2Sum, 2Sum (with the overflow side condition z3 found), TwoProd via FMA, Veltkamp split, Dekker product. Optional: `ulp`, `succ`, `pred`.

**M4 — standard model and programs.** `std_model(u, eta, x, f)` composition lemmas; a small reflection from Python float functions / z3 terms with `fl(…)` markers to relational constraints; Gappa oracle.
Challenges (below, tier 1).

**M5 — IEEE bridge (needs your OK on D5).** `contrib.float.ieee`: z3 FPSort ops ↔ relations; validation harness (exhaustive 8-bit, random F32/F64 vs hardware); FP8/MX formats via gfloat semantics; hook for `contrib.cbmc` C floats.

**M6 — runtime meaning (later, per your "not yet").**
- numpy: elementwise `+ - * / sqrt` are correctly rounded. `exp`/`sin` are not: they need a k-ulp relation with k unknown or platform-specific. `np.sum` (pairwise, blocked) and `np.dot`/BLAS (unspecified order, maybe FMA) need *order-independent* bounds: Higham's γ_n bound holds for any summation tree.
- arb: a ball `[m ± r]` denotes `{x : |x − m| <= r}`; arb's inclusion principle is a relation, "∀ inputs in balls, output in ball". For `+ − ×` on dyadics z3 can re-check it, so arb acts as an untrusted oracle. Transcendentals need trust, i.e. the existing `contrib.junk_drawer.theories.real.arb` axiom generator.
- `kdrag.reflect` of Python float code into M4 constraints.

## Challenge problems

Tier 0, bit level, mostly done in the spike: Sterbenz F16→F64; Fast2Sum F16/F32; 2Sum exactness + overflow counterexample; FP8 tables (`x * 1 == x`, `(a + b) - b != a` witnesses, monotonicity of rounding); Boldo's average `(a+b)/2` overflow.

Tier 1, real side:
- why3 `round_bound_ne` / `round_bound`;
- Sterbenz (parametric);
- 2Sum/Fast2Sum/TwoProd/Veltkamp-Dekker;
- average of two floats (Boldo 2015);
- Kahan's accurate discriminant `b² − ac` with FMA (Toccata "Accurate discriminant");
- approximated cosine `1 − x²/2` for |x| <= 2^-5 in binary32 (Toccata/Gappa classic);
- Newton square root (Toccata);
- accuracy of log-sum-exp (Toccata; directly relevant to numpy/scipy/ML).

Tier 2, numerics: recursive summation γ_n for any order, then Kahan compensated summation; dot product (LAProof's statements); Horner; fixed-point FIR filter; a handful of FPBench FPCore benchmarks compared against published FPTaylor/Gappa bounds.

Out of scope: the wave-equation proof (Boldo et al.), CompCert-level compilation.

## References

Spine (recommend following one book, as with Goldblatt/Halmos):
- **Boldo & Melquiond, *Computer Arithmetic and Formal Proofs: Verifying Floating-point Algorithms with the Coq System*, ISTE/Elsevier 2017.** It is the textbook of Flocq + Gappa: formats, rounding, error-free transformations, automation, program verification. Recommended spine.
- Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser 2018: algorithms catalogue and challenge source. MinusGix/flean follows it.
- Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM 2002: standard model, γ_n, summation, dot products (the M6 numpy layer).
- Russinoff, *Formal Verification of Floating-Point Hardware Design*, Springer: ACL2 RTL, first-order and bit-level. Closest in spirit to kdrag.
- Harrison, "A Machine-Checked Theory of Floating Point Arithmetic" (TPHOLs 1999), HOL Light: a minimal-axiom reference.
- Melquiond, HDR "Formal verification for numerical computations, and the other way around" (2019); PhD (2006, Gappa). Boldo, HDR "Deductive formal verification: how to make your floating-point programs behave" (2014).
- Brain, Tinelli, Rümmer, Wahl, "An Automatable Formal Semantics for IEEE-754 Floating-Point Arithmetic" (ARITH 2015): the SMT-LIB FP semantics behind D5.
- Goldberg, "What Every Computer Scientist Should Know About Floating-Point Arithmetic" (1991).

Other systems:
- Rocq: Flocq; Gappa tactic; CoqInterval; VCFloat2 (Appel & Kellison, CPP 2024, automated round-off analysis: closest to M4); LAProof (Kellison, Appel, Tekriwal, Bindel, ARITH 2023: BLAS-level bounds, closest to M6).
- Why3: `ieee_float.mlw` (abstract `t`, `t'real`, `round` axioms, cloned per format; `contrib/junk_drawer/theories/float.py` follows it); `mach.fxp` fixed point; Toccata gallery (17 FP examples; the host didn't resolve from here, so the list above is from search snippets plus memory).
- Isabelle: AFP `IEEE_Floating_Point` (Lei Yu 2013; Hellauer, Immler, Weber; HOL4-style `('e,'f) float`, single-NaN SMT-LIB model 2023, used by CakeML); `HOL-Library.Float` (dyadics for `approximation`). HOL4 `binary_ieee` (Fox).
- Lean: core `Float`/`Float32` are opaque, and the docs say they are not meant as a library basis. MinusGix/flean is Handbook-based, sorry-free, ~47k lines, and largely written with Claude Code (author's own caveat). Others: josephmckinsey/flean; FloatSpec (a Flocq port); FLoPS (P3109 in Lean, arXiv 2602.15965).
- Tools: Gappa, FPTaylor, Daisy, PRECiSA (PVS), Herbie, Rival; FPBench / FPCore benchmarks (site moved to fptalks.org).

Python format libraries. None is installed in the kdrag venvs (numpy isn't either); `mpmath` and `python-flint` are installed.
- `gmpy2` (MPFR): exact emulation of any binary IEEE format incl. subnormals (`subnormalize`), correctly rounded transcendentals. Best oracle for differential tests.
- `gfloat` (Graphcore): readable pure-Python reference for P3109, OCP FP8/MX, bfloat16. Good *spec* for non-IEEE formats.
- `ml_dtypes` (JAX): fast numpy dtypes bfloat16, float8 variants, float4/6.
- `pychop` (Carson & Chen 2025): Higham-`chop`-style emulation of float/fixed/int formats in numpy/torch/jax.

## kdrag friction found so far

- `l.obtain(proof)` fails with `'Proof' object has no attribute 'get_id'`. It should accept a proof of an ∃ (or say "pass it via by=").
- `l.apply(h)` cannot apply `h : P → ∀x, A → B → C` to goal `C[x0]`. Lean's `apply` unifies through the ∀.
- `l.cases(a, b)` with non-exhaustive cases reports a raw countermodel; it should say "cases do not cover the context".

## Decisions (2026-12-09)

- Spine: Boldo–Melquiond.
- Do not import the old theory modules (`contrib.junk_drawer.theories`). Own `bpow`, own fixed-point BV type.
- Bitwuzla is in: `kd.prove(..., solver="bitwuzla")` via the PyPI bindings (`solvers.BitwuzlaSolver`).
- PyPI packages go in the `solvers` extra, never the minimal dependencies: added `bitwuzla`, `numpy`, `gmpy2`, `gfloat`, `ml_dtypes`.
- Fixed point first (my default; not objected to).

Still open: D5 (IEEE bridge axiom A vs relational-only B; default B).

## Progress

M1 real side done (`bpow.py`, `rnd.py`, `fix.py`; ~190 ms of proofs, 94 solver calls, max 10 ms over seeds 0–14; `tests/test_float_contrib.py`):
- §3.1.1: `bpow`, `bpow_add`, `bpow_lt`, `exists_mag`, `mag` (by choice), `mag_spec`, `mag_unique`.
- §3.2.1: `rnd_dn_pt`, `rnd_up_pt`, `rnd_n_pt`; monotone/unique/refl/idempotent; `only_dn_or_up`; `rnd_n_pt_dn_or_up`, `rnd_n_pt_of_dn/up`.
- §3.1.2.3 + FIX case of §3.2.2: `FIX_format`, `fix_floor`, `rnd_dn_pt_fix_floor`, `rnd_up_pt_fix_floor`, `exists_rnd_n_pt_fix`, `rnd_dn_pt_fix_error` (`x - 2^e < f <= x`), `rnd_n_pt_fix_error` (`|f - x| <= 2^(e-1)`).

M1 bit-vector side done:
- `bv.py`: two's-complement facts as per-width schemas (`sint_add`, `sint_ashr`, `sint_extract`, `sint_sign_ext`, `sint_mul_wide`), proved through `IntBlastSolver`. z3's default solver can't do `BV2Int` past 8 bits (issue #207).
- `fixed.py`: `fx_real(n)(v, e) = sint(v) * 2^e`. Proved per width: `fx_real_mem_fix`, `fx_add_exact`, `rnd_dn_pt_fx_mul_trunc` (shift-right multiply rounds down) and `rnd_n_pt_fx_mul_round` (add half, then shift, is a nearest rounding). Checked at Q4/8-bit, Q15/16-bit and Q16/32-bit.
- Lesson: keep arithmetic in lemmas without bit-vectors (`_rnd_of_div`, `_scale_add`). Bit-vector theorems only `unfold` and chain them. Default-z3 steps that merely mention a big BV term were seed-sensitive.

M2 (part) done in `flt.py`:
- `FLX_format`, `FLT_format`, `flt_mem`, `flx_of_flt`, `flt_of_fix`, `flt_straddle`;
- `rnd_n_pt_flt_error` (why3 `round_bound_ne`), `rnd_n_pt_flx_error` (Flocq `relative_error_N_FLX`), `sterbenz`;
- binary16/32/64 instances via `rnd_n_pt_error(fmt)`;
- new in `fix.py`: `fix_format_mono`, `fix_succ_le`, `fix_floor_straddle`, `rnd_n_pt_error_of_straddle`, `rnd_n_pt_fix_floor_half`;
- `bpow_val(k)` for numerals.

Totals: 338 solver calls, about 0.3 s, slowest 22 ms, over seeds 0–14.

2026-12-10:
- §3.2 finished for FLX/FLT: `rnd_dn_pt_flt/flx` and `rnd_up_pt_flt/flx` with explicit witnesses (floor/ceiling at the canonical exponent), `exists_rnd_n_pt_flt/flx`, `flt_neg`/`flx_neg`. The error theorems are now non-vacuous.
- `rnd.py`: `rnd_up_pt_of_neg`, `rnd_n_pt_neg`, `rnd_n_pt_ge_of_mem`/`le_of_mem`, `exists_rnd_n_pt_of_dn_up`.
- §5.1 in `eft.py`:
  - `flt_add_small` (Lemma 5.5) and `rnd_n_pt_add_eq_zero` (Lemma 5.4);
  - `rnd_n_pt_flt_mem_fix` (rounding keeps multiples of 2^c) and `plus_error` (Flocq);
  - `fast2sum` (Theorem 5.6), for any tie-breaking. Its bit-level twin is checked by bitwuzla on binary16 in the tests.
- Totals: 332 solver calls, about 0.23 s, slowest 23 ms over seeds 0–14 (float modules without the bit-vector schemas).

- `twosum` (Theorem 5.7). Only t = RN(rh - x) may be inexact. `_twosum_mid` shows rh - t and y - t are representable: Fast2Sum when |x| >= |y|, otherwise a sign/size case split that uses only Sterbenz and small-sum exactness (`_twosum_core`). The book gives no proof.
- The bit-level 2Sum twin (binary16, bitwuzla, about 20 s) is a `slow` test. bitwuzla's PyPI build rejects non-standard formats, and z3 takes 23 s even on a 7-bit format.

2026-12-13, M4 started:
- `prog.py`: rounding markers `rn(fmt)` and `relational(e)`, which turns a marked float expression into fresh reals plus `rnd_n_pt` hypotheses. Markers print as Gappa `float<p,emin,ne>`.
- `cosine.py`: Toccata `my_cosine`. For binary32 x with |x| <= 2^-5, the float program is within 2^-23 of cos x (27 solver calls, about 22 ms). The proof uses the method error `contrib.analysis.cos.cos_bound` (Mathlib `Real.cos_bound`, new) plus the standard model per operation.
- Gappa: the printer now handles unary minus and puts constants on the right of comparisons (`x >= c`, which Gappa can use). It bounds the cosine rounding error by 1025 * 2^-35.
- The standard model is `flt.rnd_n_pt_error(fmt)` itself; no separate relation was needed.

- `eft.py` multiplication (FLX): `sterbenz_flx`, `rnd_n_pt_flx_mem_fix`, `mult_error` (the error of a nearest product is representable), and `two_prod_fma`.
- `discriminant.py` (§6.7, FMA variant, FLX, branch test on the reals as in §6.7.1):
  - `discr_sub_exact` (Lemma 6.14);
  - `discr_naive`: |d - Δ| <= 5u |P - Q|;
  - `discr_accurate`: |d - Δ| <= u|Δ| + 2u^2 (b^2 + |ac|).
  - Each branch's final arithmetic is a lemma over plain reals (`_naive_arith`, `_accurate_arith`). Done in one `auto` with all the products of u in context, it took 1.2 s or failed on 3 of 5 seeds; now it is 37 calls, at most 0.12 s.
  - Still open: the 2-ulp bound (needs `ulp`, Lemma 6.15, the cases next to a power of two) and §6.7.2 (the floating-point test disagrees with the real one).

- `summation.py` (Higham §4.2), stated for any rounding that satisfies the standard model:
  - `rsum_error` (4.3): left to right, the error is at most ((1+u)^(n-1) - 1) sum |x_i|;
  - `pownat_mul_le_one` (Lemma 3.1): (1+u)^k (1 - ku) <= 1;
  - `rsum_error_gamma` (4.4): the same bound with gamma_{n-1};
  - `rsum_error_flx`: the FLX corollary.

  43 solver calls, about 0.07 s, max 21 ms over 8 seeds. That took three rounds of making the induction step's last moves syntactic: use the goal's own index terms (`k + 1 + 1`, not `k + 2`), and pass the next power to the arithmetic lemma. Each round changed the worst step from 1 s to 0.8 s to 0.02 s.

- `dot.py` (Higham §3.1, (3.5)): `dot_error`. Left to right, each product rounded once, then recursive summation: |s_n - x^T y| <= gamma_n sum |x_i y_i|. 25 solver calls, max 42 ms over 8 seeds. Use a flat lambda for |x_i y_i|; `abs_seq(prod_seq(...))` nests lambdas, and the step then times out.
- `anysum.py` (Higham §4.2, Algorithm 4.1): summation in any order as merges on an array of slots, with no tree datatype and no recursive definition. Step t rounds slot a[t] + slot b[t] into a[t] and clears b[t]. Ghost arrays S (exact sum), A (sum of |x_i|) and D (tree depth) are hypotheses, updated by the same stores. `merge_slot_bound` keeps |V - S| <= ((1+u)^D - 1) A in every slot, `merge_cumsum` keeps sum S and sum A, `merge_sum` is the integer induction over steps, and `merge_sum_error_gamma` gives gamma_D sum |x_i| once one slot r holds everything (A = 0 elsewhere). 62 solver calls, max 96 ms over 5 seeds.
- Following Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed. (SIAM 2002), for this track. Next: concrete schedules. Recursive summation (a[t] = 0, b[t] = t + 1, depth T) and pairwise summation (depth ceil(log2 n)) need the ghost arrays built and the schedule's emptiness and depth proved; then numpy's blocked pairwise `sum`.

Not yet:
- `ulp`; §5.2 Veltkamp/Dekker; overflow (FLT is unbounded above, as in Flocq, so these theorems assume no overflow).
