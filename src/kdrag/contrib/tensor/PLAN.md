# Tensors in knuckledragger: prototype plan

Branch `contrib-tensor` (from `origin/main` 0f3befa8). Code goes in
`src/kdrag/contrib/tensor/`. Finite-sum lemmas that don't depend on the tensor
representation go in `contrib/analysis/finsum.py`.

## Decisions

- **Zero outside the shape.** `has_shape(a, s)` means `a` vanishes outside `box(s)`. Tensor
  equality is plain z3 `==` (extensionality), with no setoid. A sum over `[0, N)` doesn't
  change once `N` is past the support. ATL uses the same convention: its Iverson guard
  returns the additive identity, and out-of-bounds access returns a typed zero.
- **The pitch is ATL in z3.** Take ATL's scheduling rewrites (Liu, Bernstein, Chlipala,
  Ragan-Kelley, POPL 2022) and see how much of its Coq proof engineering z3 makes
  unnecessary: rewriting under binders, guard contexts, and bounds side conditions. The
  end goal is a library of proven rewrite rules usable by `rw` or an e-graph.
- **The core rules come from Chlipala's post** "High-Level Algebra for Low-Level Tensor
  Optimization in ATL" (Structure and Guarantees, Oct 2026). Transpose is an involution;
  flatten and split are duals (with a truncation when the chunk size doesn't divide); and
  comprehension extraction. The recipe: introduce a dual pair, unfold *some* definitions,
  simplify. The reshapes that stay folded survive as layout directives for the compiler.
  The worked example is matmul to tiled matmul.
- **Curried representation only for Phase 1.** The seq-indexed representation (A) waits until
  a statement actually needs symbolic rank.
- **Finite sums only.** No `has_sum`.
- **Broadcasting is elaborated in the Python front end.** The logic has explicit ops only.

## What ATL is (from the paper)

- Types: `τ ::= R | [τ]`, i.e. nested lists. The ops are polymorphic over `τ`, so ATL is
  agnostic about rank: `⊕`, `Σ`, access `e[I]`, and the guard `[p]·e` each have a scalar
  case and a pointwise tensor case.
- Constructs: `gen i<n. e` (comprehension), `Σ i<n. e`, the guard `[p]·e`,
  `let x := e1 in e2`, access `e[I]`, `e ⊕ e`, `e * e`. Index expressions include `* / % ⌈/⌉`.
- Reshape ops are *defined* in terms of gen and guard: concat `◦`, transpose, flatten,
  `split k`, `padl/padr k`, `truncl/truncr k`. They also act as lowering directives.
- Rewrites are equations between programs, possibly with premises:
  - `let` inlining.
  - `get_gen`: `(gen i<n. e)[k] = e[k/i]` when `0 ≤ k < n`.
  - Splitting a gen with concat: `gen_{0..n} = gen_{0..k} ◦ gen_{k..n}`.
  - `[true]·e = e`.
  - `tensor_add` normalization and gen eta (`v = gen i<n. v[i]` when `shape v = n::_`).
  - Fig. 7 dual introductions: `truncr n (padl k v) = v`, `truncl n (padr k v) = v`,
    `(vᵀ)ᵀ = v`, `split k (flatten v) = v`, `truncr n (flatten (split k v)) = v`.
- Most of the proof effort goes into context lemmas: rewriting under gen/sum/guard binders
  with the bound or the guard predicate as a hypothesis. Shape uses a `consistent` relation
  (nonempty, uniform) with one lemma per construct. The arithmetic is affine except where
  tiling introduces `*` and `⌈/⌉`.
- Case studies: blur (the Halide-core schedules), scatter-to-gather, and im2col. The last
  two need sum reordering.

## What this changes for us

1. **A curried representation becomes a main candidate.** ATL's nested lists correspond to
   `Int -> (Int -> ... -> Real)` in z3. Rank polymorphism over `τ` becomes Python-level
   dispatch on the z3 sort, and partial access `e[i]` (a row) is just `Select`.
2. **The ATL constructs in z3:**
   - `gen(n, i ↦ e)` is `Lambda(i, If(0 <= i < n, e, zero(τ)))`.
   - The guard is `If(p, e, zero(τ))`.
   - `Σ` is `finsum`, lifted pointwise at tensor sorts.
   - `let` is Python substitution and comes for free. If it's needed as a schedule marker,
     add a defined `let_`.
3. **Hypothesis to test, and the core of the pitch:** ATL's context lemmas mostly disappear,
   because z3 does case analysis under `If` and `Lambda` when it proves a pointwise
   equality. `get_gen`, `simpl_guard` and the guard-context lemma should each be one-shot
   proofs, or not needed at all.
4. **Sizes are not intrinsic.** ATL reads lengths off lists (`|e|`). Our functions have no
   length, so ops that need sizes take them as arguments: `concat(e1, n1, e2)`,
   `flatten(e, m)`, `split(k, e)`. `has_shape` replaces `consistent`. In curried form:
   `has_shape(a, n::s) := ∀i, (0 <= i < n → has_shape(a[i], s)) ∧ (¬(0 <= i < n) → a[i] = 0)`,
   by Python recursion on a static rank.

## Sorts: how heterogeneous does this get?

- **The core language needs one sum.** Keep `Σ` bodies scalar: a tensor-valued sum is
  `gen j. Σ_k e[j]`, the same normalization ATL does. Then `finsum : (Int -> Real) -> Int -> Real`
  is the only sum, and tensor sorts appear only as the sorts of `Lambda` terms, which z3
  handles natively. `gen`, the guard and access are `Lambda`, `If` and `Select`. `zero(τ)`
  comes from Python recursion on the sort.
- **Reshapes as Python macros** need no symbols per sort at all.
- **Reshapes as folded symbols** (`define`d, so they can stay folded) are used at several
  element sorts. z3 type variables don't cover this in 5.3.3. z3py refuses to apply a
  `define` over `DeclareTypeVar("T")` to a concrete sort. At the SMT-LIB level, the
  polymorphic defining axiom is not instantiated, and `tr(tr(A)) != A` comes back `sat`
  (`scratch/typevar.smt2`). That's a candidate upstream report. The fallback is the
  existing `Seq(T)` / `Vec0(N)` idiom: a `functools.cache`d family per element sort, with
  each rule proved per instance by the same Python function.

## Spike: matmul tiling in z3 (`scratch/atl_spike.py`)

Reshapes as macros over curried arrays, with symbolic `n m p`:

| statement | result |
|---|---|
| `(Vᵀ)ᵀ == gen i<n. gen j<m. V[i][j]` | 1ms |
| `truncr n (flatten (split 4 matmul)) == matmul` | 8ms |
| same with symbolic tile size `t > 0` | 17ms |
| tile `j` by 8 with transpose/split/flatten/transpose | 3ms |
| `matmul ==` hand-written tiled endpoint, in one shot | **times out (5s)** |
| endpoint `==` the same with `matmul[io*4 + ii]` kept folded | 7ms |
| that folded form `== matmul` | 14ms |

Finding: folding matters for z3 too, not just for the compiler. With `matmul` kept as a
subterm, equality goes through first-order congruence on `matmul[x]`. Unfolding it needs
congruence under the `finsum` lambda binder, which z3 doesn't find. So a derivation as a
chain of `eq` steps through folded intermediates is the natural kdrag shape. Robust folding means
`define`d symbols, not Python terms that happen to still contain a beta-redex.

## Candidates

| | sort | role |
|---|---|---|
| **E'** curried | `Array(Int, Array(Int, ... Real))` | Mirrors ATL. Rank-1 is `RSeq`, as in contrib-linalg. |
| **A** seq-indexed | `Array(Seq Int, Real)` | The only option for symbolic rank. Rows are `Lambda(ix, a[Unit(i) ++ ix])`. |
| E multi-arity | `Array(Int, Int, Real)` | Used for *statements* such as `finsum_comm` (see Phase 0). Can't express rows, so it's not a tensor representation. |
| C struct | `Struct(shape, data)` | Dropped unless A and E' both fail. ATL doesn't need shape as data. |
| D strided view | `Struct(shape, strides, offset, buf)` plus `denote` | Phase 3, built on the winner. |

## Phases

0. **Finite-sum prerequisites: done.** These are in `contrib/analysis/finsum.py`; the new
   lemmas add about 50ms, and they pass on 20 seeds.
   - `finsum_range_zero`
   - `finsum_congr` (Mathlib's `Finset.sum_congr`)
   - `finsum_range_add` (`Finset.sum_range_add`)
   - `finsum_eq_of_vanish` (compare `Finset.sum_subset`)
   - `finsum_comm` (`Finset.sum_comm`)

   `rw` with `finsum_comm` solves the higher-order pattern `F[i, j]` on a matmul-shaped
   double sum (test in `tests/test_real_cont.py`). Things found along the way:
   - `pmatch` treats `F[i, j]` as a higher-order pattern only when `F` is a variable applied
     directly. A curried `F[i][j]` is not matched, so rw-able sum lemmas take a multi-arity `F`.
   - After higher-order instantiation, `rw` leaves `Select(Lambda(...), i, j)` beta-redexes
     in the goal. This is a kdrag improvement: beta-reduce the instantiated side.
   - `rw` with a self-symmetric rule (`finsum_comm`) rewrote the right-hand side, not the
     left. Occurrence control would help.
   - Unrelated: `theories/real/rset.py:150 exists_is_glb_of_bdd_below` fails under
     `smt.random_seed=9`. It is not yet reported.
1. **ATL core: done** (`contrib/tensor/atl.py`; adds well under 0.1s on top of rseq;
   passes on 30 seeds).
   - Core constructs as Python helpers. Reshapes (transpose, flatten, split, truncr, concat)
     are per-sort `define`d families. Rules: `transpose_transpose`, `split_flatten`,
     `truncr_flatten_split`, all z3 one-liners.
   - Comprehension extraction and `[true]·e = e` need no lemma, because z3 beta-reduces
     and simplifies `If`.
   - `l.eq(new, at=old)`, the counterpart of ATL's `rw`: each step proves a local
     equation with z3, then lifts it through the folded context. The congruence
     `x == y -> C[x] == C[y]` (`tactics.cong`) is proved for fresh constants and
     instantiated at the lambdas.
   - `pipeline_fused`: ATL's running example (fuse, split off `i = 0`, drop the guard).
   - `matmul_tiled`: Chlipala's example. Tile rows by 4, interchange `ii` and `j` behind a
     folded transpose, tile `j` by 8.

   Findings:
   - z3 can't do congruence through lambda equalities. With `λ1 == λ2` asserted,
     `f(λ1) == f(λ2)` comes back `unknown`; with named constants it's `unsat`. This blocks
     plain equational steps under folded context. Candidate z3 report.
   - Alpha-equivalent lambdas are different z3 terms. `gen` and `sum_` now name binders by
     nesting height (`_i1`, `_i2`, ...), so building the same program twice gives the same
     term.
   - Letting z3 instantiate a rule under a comprehension binder works but is
     seed-dependent: it failed on seed 14. The stable form is ATL's own context lemma:
     prove the step for a fresh `io`, then generalize.
   - Built-in `rw` can't run these derivations yet:
     - `pmatch` treats any `v[t]` as a higher-order pattern, even when `t` isn't a bound
       variable. `v[k]` against `V[4]` gives `v := Lambda(k, V[4])`, so folding with a
       reversed definition never matches. Fix: use first-order matching unless the
       arguments are distinct bound variables.
     - `pmatch_rec` never descends under binders.
     - Its worklist is last-in-first-out, so the right-hand side is tried first.
     - Reversed rules with extra variables (dual introduction, where `n` and `k` don't
       occur in `v`) fail with a `KeyError` instead of asking for them.

2. **Reductions on the winner:** sum_axis, matmul, `matmul_assoc`, `(AB)ᵀ = BᵀAᵀ`,
   trace_mul_comm, sum of a flatten equals the double sum. Then ATL's blur, im2col and
   scatter-to-gather schedules.
3. **Strided views (D)** with `denote`. A NumPy-style Python builder that elaborates
   broadcasting. Possibly export the proven rules to an e-graph (microegg).
4. **NumPy front end: started** (`trace.py`, `flash.py`). Unmodified NumPy code runs on
   `trace.Sym` through NumPy's override protocols, with symbolic sizes. This replaces
   the builder in phase 3: broadcasting is elaborated by the tracer. Elementwise fusion
   comes free (index functions compose), so the rewrites worth proving are algebraic:
   online softmax, KV caching, split reductions.
   - Lambda lifting is what makes traced terms usable by z3. Each lambda becomes
     `lam_h(t1, ..., tk)` over the maximal subterms without the bound variable, one
     `define` per body. Lemmas instantiated at the subterms a program uses (a block's
     max, a view `truncl(k, s, n)`) then give the program's own terms, and congruence is
     first-order.
   - `flash_row_eq_attention_row`: two-block online softmax (FlashAttention) equals
     softmax attention for one query row, over the reals, with `exp_add` and `exp_pos`
     as premises. Lemma statements are traced NumPy too.
   - Next: n blocks by induction (the block statistics form a monoid and merging
     respects concatenation), then the matrix version pointwise, then a C backend from
     the lifted terms.

Metrics per theorem: line count; wall time (a file should run in under 0.5s); stability
across seeds; how many instantiated definitions `by=` needs; whether the statement reads
like the math; and, for ATL rules, the size of our proof against ATL's Coq proof.

## z3 sub-problems likely to come up

- Higher-order instantiation of `∀F` sum rules. kdrag's `pmatch` covers Miller patterns.
  Upstream z3 has no equivalent for e-matching.
- Nonlinear index arithmetic (`m*i + j`, div/mod, ceil-div from tiling) inside inductive sum
  proofs. Plain round trips are already instant (`scratch/tensor_probe.py`).
- Seqs and quantifiers together, in the symbolic-rank box predicate for A.

## Related work

- ATL: https://adam.chlipala.net/papers/AtlPOPL22/ (artifact: github.com/ChezJrk/verified-scheduling)
- Chlipala, "High-Level Algebra for Low-Level Tensor Optimization in ATL":
  https://stng.substack.com/p/high-level-algebra-for-low-level
- Chlipala, "Automatic Checking of Compiler Correctness with E-Graphs" (Pyrosome, a verified
  e-graph prover inside Rocq; not tensor-specific):
  https://stng.substack.com/p/automatic-checking-of-compiler-correctness
- TensorLean (Columbia/CertiK, Nov 2026): verifies compiled PTX GPU kernels against a
  tensor-level spec. It targets kernel correctness, not algebraic rewriting. We haven't read
  details; the news article blocked fetching.
- TensorLib (Lean, NumPy-compatible), SuperTensor (Lean tensor-graph optimizer), SciLean, Dex.
