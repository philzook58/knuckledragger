# CBMC GOTO reflection

`kdrag.contrib.cbmc.reflect` turns a `cbmcpy.goto_modelt` into
Knuckledragger definitions: one step relation per basic block, and a
transition system built from them. It needs the nanobind
[cbmcpy](https://github.com/philzook58/cbmcpy) bindings, distribution
`kdrag-cbmc` on PyPI, which the `solvers` extra installs.

Start with `help(kdrag.contrib.cbmc)`: its docstring walks through the
whole workflow (instrument, check with CBMC, reflect, state, prove) on a
small function, and runs as a doctest. This file is the reference.

```python
from kdrag.contrib.cbmc import goto_model, reflect

model = goto_model("example.c", function="count_up")  # with pointer and bounds checks
program = reflect(model, entries=("count_up",))
f = program.functions["count_up"]
print(f.pretty())  # each block, its C source, and its equation
print(f.pretty(show_equations=False))  # control-flow overview
(head,) = f.loop_heads
print(f.blocks[head].step.defn.thm)
```

Prepare the model first. `reflect` itself only runs CBMC's
`rewrite_rw_ok`, as `cbmc` does, and renumbers locations. `goto_model`
covers the usual preparation: compiling, enforcing contracts, and
`goto_check_c`. Other cbmcpy passes can run on its result; for example,
`cbmcpy.link_to_library` supplies the bodies of `malloc` and `free`. `entries`
selects functions, their callees, and `__CPROVER_initialize`. Without it,
every available body is reflected.

## Model

- **PCs** are GOTO location numbers. `reflect` recomputes them, because
  passes such as `goto_check_c` leave duplicates. `f.blocks[pc]` is the
  basic block starting there, and `block.successors` its intraprocedural
  CFG edges. `RETURNED_PC` marks
  a frame after `END_FUNCTION`. Functions that must allocate a parameter
  or initialize a return value start at a negative entry-setup PC.
- **State** is `(frame, call_stack, world)`. `Frame` has one constructor per
  function, with its locals and `return_value`. A call pushes the caller
  at the PC of the call block. `END_FUNCTION` pops it and resumes at the
  block's successor.
- **World** holds CBMC-style object memory: `heap` bytes addressed by
  `(object, offset)` pointers, `object_size`, `live`, `dynamic`,
  `next_object`, and one field per global that is not address-taken.
  Address-taken locals and globals live in the heap. As in CBMC, loads and
  stores do not depend on validity; `goto_check_c`'s assertions check it,
  and `__CPROVER_r_ok` is lowered by CBMC itself. `program.pointer_object`
  and `pointer_offset` match the builtins.
- **Events.** `step(before, event, after)` uses event 0 for ordinary
  execution. Event `k > 0` is a failed assertion `program.properties[k]`.
  Event `-1` means object IDs ran out. A
  failing assertion still advances, so a later `assume` cannot hide it.

`trace`, `reach`, `no_fail`, and `no_stop` are definitions over
`step`. `program.meets_spec` states AutoCorres-style `validNF` (partial
correctness without failure) for a direct call. Under `requires`, the call has no failure, and every top-level
return satisfies `ensures(return_value, final_world)`. Running out of
object IDs (`2**object_bits - 2` monotonic allocations) stops execution at
`STOPPED_PC` with `STOPPED_EVENT` without failing; use `program.no_stop` (or a
larger `object_bits`) to rule out capacity truncation in code that allocates in
a loop. Quantify symbolic inputs yourself:

```python
from kdrag.smt import BitVec, ForAll

n = BitVec("n", 32)
spec = ForAll([n], program.meets_spec("count_up", n, ensures=lambda r, w: r == n))
```

### C contracts

CBMC's contract instrumentation (the `goto-instrument` mode without
dynamic frames) turns `__CPROVER_requires`, `__CPROVER_ensures`,
`__CPROVER_assigns` and `__CPROVER_old` into ordinary GOTO. Then the
contract is just `meets_spec` of the wrapped function:

```python
model = goto_model("bump.c", function="bump", enforce=["bump"])
program = reflect(model, entries=("bump",))
ok = And(allocated(program, world, p), null_or_valid(program, world, p))
spec = ForAll([p, world], program.meets_spec("bump", p, world=world, requires=ok))
```

`goto_model` adds CBMC's standard checks by default (`STANDARD_CHECKS`).
They found that `bump` overflows at `INT_MAX`, so the contract requires
`*p < INT_MAX`. Under `pointer-primitive-check`, even evaluating
`__CPROVER_rw_ok(p, ...)` asserts that `p` is NULL or valid, hence
`memory.null_or_valid` in the theorem's own precondition.

The wrapper `bump` assumes `requires`, saves `__CPROVER_old` values, calls
`__CPROVER_contracts_original_bump`, and asserts `ensures`. Each write in
the original asserts that it is assignable. `replace_calls` and
`apply_loop_contracts` likewise replace calls and loops by their
contracts. These need a cbmcpy with `code_contractst`.

Before proving, ask CBMC about the same model:
`kdrag.contrib.cbmc.cbmc_properties(model, "bump")` writes the
instrumented model, runs the `cbmc` bundled with cbmcpy on it
(CBMC does not instrument a GOTO binary again), and returns each
property's status. A wrong contract shows up in
milliseconds. Pass `"--unwind", "N"` for code with loops; CBMC's
unwinding assertion fails if `N` does not cover them.

`program.entry(name, *args, world=w)` is a direct call with a shared world.
To get initialized globals, run `__CPROVER_initialize` from
`program.zero_world`.

## What a proof means

A proof of `program.meets_spec(f, *args, requires=P, ensures=Q)` means:
for every input and world satisfying `P`, no assertion in the reflected
model fails on any run of `f`, and every run that returns satisfies `Q`.
That rests on:

- **The checks.** An undefined operation is only ruled out if a check
  asserts against it. Otherwise it gets CBMC's meaning: signed `+`
  without `signed-overflow-check` wraps, so a proof can "verify" code
  that overflows. `goto_model` uses `DEFAULT_CHECKS`: CBMC's
  standard checks (bounds, pointer, div-by-zero, signed overflow,
  undefined shift, pointer primitives) plus pointer overflow. Checks
  passed to `checks=` replace them; the theorem then covers less.
- **Undefined behavior CBMC does not check**, which no proof here rules
  out: unsequenced side effects (`i = i++`), strict aliasing and effective
  types, misaligned access, reads of uninitialized memory (CBMC makes
  them nondeterministic, so a proof covers every value), data races, and
  stack overflow. `conversion-check` is left out because it also flags
  well-defined casts; out-of-range float-to-integer casts are therefore
  not checked.
- **CBMC's model of C**: objects plus offsets with 8 object-ID bits,
  little-endian layout, and library bodies only where linked
  (`cbmcpy.link_to_library`). Running out of object IDs stops a run
  without failing (unlike CBMC, which aborts with an error), so any code
  reached only after `2**object_bits - 2` allocations is vacuously
  covered by `meets_spec` unless `program.no_stop` is also proved.
- **Partial correctness.** Runs that never return satisfy `Q` vacuously.
- **The reflection matching CBMC.** This is tested, not proved: concrete
  traces are compared with native gcc and clang `-O2` runs, and failing
  assertions with CBMC's own verdicts. `cbmc_properties` re-checks any
  model against CBMC.
- **The spec.** A weak `Q` is still proved.

## Proofs

The usual proof states an invariant at each PC and lets
`kdrag.contrib.cbmc.proof.prove_invariant` check them:

```python
invariant: PCInvariant = prove_invariant(
    program, start, requires,
    invariants={"f": lambda state: {pc: inv, ...}, "g": ...},  # per active function
    call_stacks={"f": lambda stack: Length(stack) == 0, "g": ...},
    hints=lambda fn, block, before, event, after: [...],  # lemma instances, per block
)
finish_meets_spec(program, theorem, invariant, "f")
```

Each invariant and call-stack description becomes an opaque definition.
Every block gets two small z3 calls, "does not fail" and "keeps the
invariant", that assume only the invariant at its own PC. Small call-stack
descriptions are what keep these proofs
fast. The examples in [`examples/cbmc`](../../../../examples/cbmc/README.md)
are written this way, with `saved_caller` and `finish_meets_spec`.

`kdrag.contrib.cbmc.memory` holds the memory facts:
- `memory_lemmas` gives facts about the defined `load<n>`, `store<n>` and
  `fresh` operations, by width: `load_store[n]`, `load_store_of_ne[m, n]`
  and `load_fresh_of_ne[m]`. Iterate it to pass them all in `by=`.
- `valid_byte_range` is the precondition under which `goto_check_c`'s
  pointer checks pass.
- `indexed_byte_access` says byte `i` of a valid range is at `p + i`.
- `indexed_byte_bound` gives the bound CBMC's bounds check needs.

## CBMC GOTO coverage

Fixed-width integers, fixed arrays, packed structs and unions, globals,
direct calls, and little-endian object memory. Pass `object_bits` to
`reflect` when CBMC's differs from 8. Object IDs are assigned
monotonically. Running out raises event `-1` and stops, so `meets_spec` says
nothing about what happens after that. Pointer encodings,
allocation identity, and the effects of invalid accesses are
model-dependent. The checked properties are the ones present in the GOTO
model.

The tests compare concrete reflected executions with GCC and Clang at
`-O0` and `-O2`, and assertion outcomes with CBMC 6.11.0.

## EBMC transition systems

`kdrag.contrib.cbmc.ebmc.reflect(system)` takes an elaborated
`cbmcpy.transition_systemt` and defines `init(frame)`, `invar(frame)`, and
`step(before, after)` over an SMT frame datatype. Each frame holds the
registers, inputs, and wires. `step` constrains the wires in both frames.

The EBMC reflector covers a two-state Boolean and bitvector fragment, including
packed Verilog vectors and their bit selects and constant slices. Verilog
memories and unpacked arrays are outside this fragment. Supply clock discipline,
RTL assertions, and assumptions separately when stating a proof.

An out-of-range single-bit select allows either value in each frame. For some
negative signed indices, EBMC 6.4's native SAT backend aliases the index to an
in-range bit, so a reflected counterexample can differ from a native replay.

The EBMC integration tests run in the regular test suite with `kdrag-cbmc`
0.2.0 or later. To run them on their own:

```bash
python -m pytest tests/test_ebmc_reflect.py
```

## TLA+

`kdrag.contrib.cbmc.tla` reads TLA+ through the EBMC front end in
`kdrag-cbmc`, with no Java and no download. `tla.load("HourClock.tla")` uses
the TLC configuration next to the module, and its docstring proves the hour
clock. `prove_invariants` proves `Spec => []Inv` for all behaviors, by induction.

- **One finite instance.** The `.cfg` file fixes the constants, and integers
  become bitvectors. For a proof about all integers, or a spec that uses
  `Sequences`, use `kdrag.solvers.tla`. EBMC also refuses `RECURSIVE`, and
  `tla.reflect` refuses liveness properties.
- **PlusCal** works after `kdrag.solvers.tla.pluscal_translate(file)`, which needs
  Java and writes the translation into the file. Procedures are refused,
  because their call stack is a sequence.
- **`safe` is the whole claim.** EBMC assumes the type invariants in every
  state, and its properties hold trivially after an error. `safe` proves the
  types, that no error happens, and every property together.
- **Ask EBMC first.** `cbmcpy.ebmc_path` is the executable;
  `ebmc Spec.tla --bound 7 --trace` prints a counterexample. If it finds none,
  a failed `prove_invariants` usually needs `strengthen=`.

Examples are in `examples/cbmc/tla`: the hour clock against x86 code, an
interrupt race against a GDB trace, a byte copy, and a PlusCal algorithm.
