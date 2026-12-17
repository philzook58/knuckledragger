# contrib.wasm plan

Two prongs that meet in the middle:

1. **Compile** kdrag terms to wasm, run them with wasmtime (`WasmFunction`).
2. **Reflect** wasm into kdrag: a wasm semantics as kdrag definitions, so the
   compiled code can be reasoned about.

The meeting point is `native_decide`: today it trusts `_compile.py` and
wasmtime. With prong 2, each compiled term gets a translation-validation
proof `eval(compile(t), v) = t(v)`. Then the trusted base shrinks to the axiom
schema "what wasmtime returns is what `eval` says". That matches Rocq's
`vm_compute`/`native_compute` and Lean's `native_decide` (`Lean.ofReduceBool`).

## Status (spike, 2026-12-14)

- `_compile.py`: `Bool`, `BitVec(w <= 64)`, `Int` (as i64, trapping on
  overflow), `ite`, defined and recursive functions (`return_call` in tail
  position), CSE of shared subterms. Quantifier enumeration is on the
  `contrib-wasm-quantifiers` branch. z3's total semantics for division by zero, INT_MIN/-1
  and over-wide shifts lives in small runtime helpers.
- `tests/test_wasm.py` compares results with z3 `simplify` at widths 1–64 on
  edge values. Its first run caught a real bug: `udiv` by 0 was not masked to
  the width.
- `native_decide(goal)` returns
  `kd.axiom(goal, by=["native_decide", "wasmtime <ver>", sha256(wat), *defns])`,
  where `defns` are the `.ax` of the definitions the module compiled.

Measurements (wasmtime 47.0.1, z3 5.5.0):

| check | z3 / kdrag today | wasm |
|---|---|---|
| ∀x:BV16 odd, x·inv(x)=1 (3 Newton steps) | `kd.prove(by=[inv.defn])`: timeout 60s; unfolded: 0.72s | ms |
| same at BV32 (4 steps) | unfolded: unknown at 60s | 7.4s (2³¹ cases) |
| `sum_to(n)` tail-recursive | `kd.prove(by=defn)`: timeout at n=100; `full_simp`: 1.8s at n=3·10⁴ | 0.48s at n=10⁸ |
| compile + instantiate | | ~2 ms |

The BV16 row also shows a separate solver issue: the quantified definition
axiom knocks z3 off its fast QF_BV path.

## Status: the reference interpreter port (2026-12-15)

Philip chose to port all of the OCaml reference interpreter: a Wasm
verification framework is useful whether or not we compile to Wasm.

- `eval.py` ports `exec/eval.ml`'s `step` for all of Wasm 3.0 except SIMD:
  control, calls (direct, indirect, `call_ref`, tail calls), exceptions,
  memories (incl. memory64), tables, bulk operations, references, and GC
  (`struct.*`, `array.*`, casts, i31). `numerics.py` ports
  `ixx.ml`/`fxx.ml`/`convert.ml`, with the reference NaN payload rules.
  `decode.py` reads the binary format; `runtime.py` instantiates and invokes;
  `wast.py` runs spec scripts.
- **One body, two definitions** (`_semantics.py`). Each body becomes a
  `kd.define` for proofs, and a z3 `RecFunction` copy in a separate
  `z3.Context`, which `smt.simplify` evaluates. RecFunctions never reach a
  solver in the main context.
- Evaluation needs every argument of a definition to be a value, so stores
  are `K`/`Store` chains (never `Lambda`), and `run`'s guard is inlined.
- Where the reference interpreter's behaviour depends on the host, the
  semantics picks the reference's deterministic part: `table.grow` fails
  past OCaml's array limit (2^54 - 1); `memory.grow` succeeds up to the page
  limit. An axiom relating wasmtime to this interpreter must exclude growth,
  where wasmtime may fail for other reasons.
- `tests/test_wasm_interp.py` checks against wasmtime (integers, memory,
  tables, traps, floats, NaN payloads) and runs the proof examples.

### Spec testsuite

Convert with the reference interpreter
(`wasm -d X.wast -o X.bin.wast`, every file in `test/core` except `simd`), then
`wast.run(text, max_steps=10_000)` per file, each capped at 300 s.

Result, 2026-12-15 (194 files):

| outcome | count |
|---|---:|
| assertions passed | 23,749 |
| assertions failed (wrong result) | 0 |
| cut off by the 10,000-step budget | 43, in 12 files (bulk fills/copies of 64 KiB, deep recursion, grow-then-scan) |
| errors | 4, in 2 GC files: arrays of `v128` (SIMD) |
| skipped `assert_invalid`/`malformed`/`unlinkable` (there is no validator) | 2,859 |
| skipped `assert_exhaustion` (no call-depth limit) | 13 |
| files that hit the 300 s cap | 4: `memory_copy`, `memory_copy64`, `call_indirect`, `float_exprs` |

176 files are clean. Every file that stops short does so because of the cost
below, not a wrong answer: large data segments and memory loops in
`float_exprs`, a big module in `call_indirect` (4–5 ms per step).

### Performance

About 300–400 µs per step with an empty memory, rising by about 1.1 µs per
stored byte. z3 re-checks that every argument of a RecFunction call is a
value, by walking it, on every unfolding (knuckledragger #237, with a z3py
reproducer). Instantiation copies each data segment a byte per step, so it
is quadratic. A cache of known values in z3's recfun rewriter would fix both.

## Proofs about Wasm programs (`verify.py`)

Wasm is structured: every backward jump is a `br` to a `loop` label, so the
`loop` instructions are the only cut points. pcode2's CFG machinery isn't
needed.

- `correct_within(n, c, post)`: if `c` halts within `n` steps, it finished
  normally and `post` holds of the final configuration. Lemmas `correct_step`,
  `correct_finished` and `correct_neg` are proved from the definitions.
- `prove_func(m, func, args, post, pre, invariants)`:
  - Explores symbolically by unfolding `step`, forking on undecided `If`s.
  - At a `loop`, it generalizes the numeric locals to variables and takes
    the user's invariant for that loop index. It adds equalities for locals
    the loop never writes.
  - It then proves every path by instantiating the definition axioms it
    unfolded, and closes loops by strong induction on fuel
    (`kdrag.int.induct_nat_strong`).
- Examples (`tests/test_wasm_interp.py`): `add3` (0.3 s), a counting loop
  with invariant `i ≤ n ∧ acc = 3i` (1.8 s), and division needing `y ≠ 0`. A
  wrong invariant fails with the path condition in the error.
- Not yet supported: loops that write memory or globals (the configuration at
  the back edge no longer matches the template), and loops inside callees.

## `native_norm` (open terms; branch `contrib-wasm-native-norm`)

`native_norm(t)` proves `t == t'` for open `t`, like `norm_num`. Closed
subterms fold by z3 or run natively (each native result is a closed
`native_decide`-style axiom `e == v`, so nothing new is trusted). A call with
open arguments unfolds through its `.defn` while every `If` it reaches has a
closed condition, and otherwise stays folded; `fuel` bounds unfolding,
`opaque` decls never unfold, and a closed call that traps raises. One ground `kd.prove` with the collected facts
checks the result. `x + sum_to(100000, 0) > x` normalizes in 7 ms; z3 alone
with `sum_to.defn` times out at 5 s even for `sum_to(20, 0)`.

Rocq's `vm_compute` does this inside the VM: free variables run as
"accumulators" that record what is applied to them, and readback turns values
into terms (normalization by evaluation). Because our fragment is first-order,
readback is trivial: a result is a literal or a term. If the symbolic skeleton
gets slow, values could become "literal or handle" inside wasm (`externref` or
`i32` atom indices) with host imports that build terms. Reflection (atoms as
indices into an environment, a checker over closed syntax) needs datatypes in
wasm first.

## Prong 1 next steps

- **Datatypes via Wasm GC.** Wasm 3.0 has GC, typed function refs and tail
  calls, and wasmtime-py 47 exposes them. A 10⁷-cell cons list built and summed
  with `struct.new`/`br_on_cast`/`return_call` took 0.56s. Mapping: sort →
  abstract `(sub (struct))`, constructor → final subtype, recognizer →
  `ref.test`, accessor → `ref.cast` + `struct.get` (wrong constructor → trap),
  `=` → generated structural equality. Keep the Python boundary scalar: build
  and inspect values through exported constructor and accessor functions.
- **Arrays.** Start with closures: a `funcref` plus a GC env struct; `store`
  makes a new closure. This is always correct but `select` is O(stores). Later,
  a linear-memory fast path when stores form a single chain (pcode2's `mem`).
- **Seq** → GC arrays. **FP** → f32/f64 with RNE; NaN payloads and `=` vs
  `fpEq` need care. **Big Int** → GC arrays of limbs, only if a use needs it.
- Compared with the C printer: no gcc, wheels on every platform, sandboxed
  (traps instead of segfaults), no UB, and a formal spec. The formal spec is
  what makes prong 2 possible.

## Prong 2 options

- **Port the OCaml reference interpreter** (`interpreter/exec/eval.ml`,
  Apache-2.0). Its `step : config -> config` is deterministic and
  pattern-matches the head instruction and the top of the value stack, using
  admin instructions `Label`/`Frame`/`Breaking`/`Returning`/`Trapping`. That
  is the shape of the kdrag function we want. `exec/ixx.ml` (380 lines) gives
  complete integer numerics, including the exact trap conditions, where the
  SpecTec IL leaves bitwise ops undefined. Cite the SpecTec rule name on each
  case.
- **Hand-written semantics for what we emit** (recommended first): i32/i64
  numerics as z3 BV, locals, block/loop/br/br_if/if, call/return_call,
  unreachable. Shape it like pcode2: functional `next(state)`, a `kd.trans`
  run, invariants at loop heads. Loop-free translation validation is then one
  z3 call per term. Recursive functions need per-function simulation lemmas
  (induction on fuel).
- **SpecTec import** (authoritative, larger): `spectec --ast` in
  WebAssembly/spec dumps the official Wasm 3.0 spec IL as s-expressions.
  Execution is ~1.8k lines of `.spectec`, numerics 444. Hard parts: numerics
  are over ℕ mod 2^N (bridge them to z3 BV with proved lemmas), `$binop_`
  returns a set (NaN nondeterminism), rules are inductive relations
  (contrib.recursion indrel), and `*`-iterations become Seq. Use it to check
  the hand-written semantics, or replace it.

### SpecTec findings (2026-12-14, spec commit of 2026-12-11)

- Build: in `spectec/`, copy `../interpreter` to
  `src/backend-interpreter/reference-interpreter` (the Makefile's `$(CLONEDIR)`
  step), then `dune build src/exe-spectec/main.exe`. That takes 11s on the
  opam 5.5.0 switch, which already has dune, menhir and zarith. Skip
  `make exe`: it runs `opam install`.
- `main.exe ../specification/wasm-3.0/*.spectec --ast -o wasm3.ast` takes 10s
  and produces 1.5 MB / 65k lines of s-expressions, 78 KB xz-compressed.
- The IL contains 197 types, 462 defs, 125 relations, ~450 rules and 218
  binary/text grammar productions. It uses 42 distinct IL constructs
  (`var exp tup case iter list dom call sub ...`). `instr` has 116
  constructors.
- 93 defs have no clauses (`hint(builtin)`): every bitwise, shift, rotate,
  count, float and byte-encoding op, plus `hostcall`. SpecTec's own
  interpreter implements them in OCaml (`numerics.ml`, 1181 lines). So the
  formal spec is only partly formal, and we would hand-write those as z3
  BV/FP anyway.
- Type families are dependent (`iN(N)`, `num_(numtype)`, `binop_(numtype)`).
  For z3 they must be erased or monomorphized: `num_` becomes a 4-way sum,
  and `N` becomes 32/64.
- Execution is relational, over instruction lists: `Step/ctxt-instrs` splits
  `val* instr* instr_1*`. Proving a step means z3 must find a Seq split. That
  is fine as a reference but bad as the thing you symbolically execute.
- License: `specification/` is under the W3C Software and Document License
  (permissive, keep the notice). `spectec/` and `interpreter/` are
  Apache-2.0.

Packaging, if we do it: pin `wasm-3.0` (a W3C Recommendation; it changes only
by errata). Add a maintainer script that runs spectec and a Python IL→kdrag
translator, and check in the generated `.py` so the generated definitions go
through `kd.define` and spec updates show up as diffs. Don't ship SMT-LIB:
loading `define-fun-rec` would make the definitions axioms, and SMT-LIB has no
inductive relations. Don't parse the sexp at import time either.
- **Lean projects**: Talos (cajal-technologies) is an executable interpreter
  with WP tactics that runs the spec testsuite, but it is AGPL-3.0
  (read it, don't copy into MIT kdrag). T-Brick/lean-wasm is GPL-3.0, has no
  interpreter and no floats. Neither is generated from SpecTec.
- **Oracles for differential testing**: the OCaml reference interpreter
  (current, covers 3.0 GC/tail calls/exceptions), `spectec --interpreter`,
  wasmtime, and the spec testsuite `.wast` files.

## Trust knobs for native_decide

- Run on two wasmtime backends (Cranelift and Winch or Pulley) and require
  agreement. This is cheap N-version checking of the backend.
- Reflection targets where it pays: LRAT/DRAT checkers (stop trusting
  kissat), Pratt primality certificates, exhaustive BV16 lemmas for
  contrib.float/bitvec, interval bounds for contrib.analysis numerics.
- Redefinition hazard: the module is compiled from `kd.kernel.defns` at call
  time. The axiom should record which definitions it used.

## Open questions for Philip

- Is a `native_decide` axiom acceptable at all, and if so, how should it be
  marked in proofs (like Lean's `#print axioms`)?
- SIMD (`v128` lanes in `exec/v128.ml`) is deferred. The `kdrag/smt.py`
  decl-cache fix this needs is in #238.
