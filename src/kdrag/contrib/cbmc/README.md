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
import cbmcpy as cp
from kdrag.contrib.cbmc import reflect

model = cp.initialize_goto_model(["example.c"], {"function": "count_up"})
cp.goto_check_c({"pointer-check": True, "bounds-check": True}, model)
program = reflect(model, entries=("count_up",))
f = program.functions["count_up"]
print(f.pretty())                       # each block, its C source, and its equation
print(f.pretty(show_equations=False))   # control-flow overview
(head,) = f.loop_heads
print(f.blocks[head].step.defn.thm)
```

Prepare the model first. `reflect` itself only runs CBMC's
`rewrite_rw_ok`, as `cbmc` does, and renumbers locations. For example, `cp.goto_check_c` adds pointer and bounds properties, and
`cp.link_to_library` supplies the bodies of `malloc` and `free`. `entries`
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
  and `pointer_offset` match the builtins. `program.in_bounds` says a
  range lies in a live object.
- **Events.** `step(before, event, after)` uses event 0 for ordinary
  execution. Event `k > 0` is a failed assertion `program.properties[k]`.
  Event `-1` means object IDs ran out. A
  failing assertion still advances, so a later `assume` cannot hide it.

`trace`, `reach`, and `no_fail` are definitions over
`step`. `program.valid_no_fail` states AutoCorres-style `validNF` for a direct
call. Under `requires`, the call has no failure, and every top-level
return satisfies `ensures(return_value, final_world)`. Running out of
object IDs stops execution without failing, as it is a tool limit in CBMC.
Quantify symbolic inputs yourself:

```python
from kdrag.smt import BitVec, ForAll

n = BitVec("n", 32)
spec = ForAll([n], program.valid_no_fail("count_up", n, ensures=lambda r, w: r == n))
```

### C contracts

CBMC's contract instrumentation (the `goto-instrument` mode without
dynamic frames) turns `__CPROVER_requires`, `__CPROVER_ensures`,
`__CPROVER_assigns` and `__CPROVER_old` into ordinary GOTO. Then the
contract is just `valid_no_fail` of the wrapped function:

```python
model = cp.initialize_goto_model(["bump.c"], {"function": "bump"})
cp.remove_function_pointers(model)
cp.ensure_one_backedge_per_target(model)
cp.code_contractst(model, cp.loop_contract_configt()).enforce_contracts({"bump"})
cp.goto_check_c({"pointer-check": True}, model)
program = reflect(model, entries=("bump",))
spec = ForAll([p, world], program.valid_no_fail("bump", p, world=world))
```

The wrapper `bump` assumes `requires`, saves `__CPROVER_old` values, calls
`__CPROVER_contracts_original_bump`, and asserts `ensures`. Each write in
the original asserts that it is assignable. `replace_calls` and
`apply_loop_contracts` likewise replace calls and loops by their
contracts. These need a cbmcpy with `code_contractst`.

Before proving, ask CBMC about the same model:
`kdrag.contrib.cbmc.cbmc_properties(model, "bump")` writes the
instrumented model, runs the `cbmc` bundled with cbmcpy on it (with
`--no-standard-checks`, so only the model's own assertions count), and
returns each property's status. A wrong contract shows up in
milliseconds. Pass `"--unwind", "N"` for code with loops.

`program.entry(name, *args, world=w)` is a direct call with a shared world.
To get initialized globals, run `__CPROVER_initialize` from
`program.zero_world`.

## Proofs

The usual proof states facts at each PC and lets
`kdrag.contrib.cbmc.proof.prove_invariant` check them:

```python
proof = prove_invariant(
    program, start, requires,
    facts={"f": lambda s: {pc: fact, ...}, "g": ...},  # per active function
    contexts={"f": lambda stack: Length(stack) == 0, "g": ...},
    hints=lambda fn, block, s, e, t: [...],  # lemma instances, per block
)
discharge_call_safety(program, theorem, proof.reachable, proof.step)
```

Each fact and context becomes an opaque definition. Every block gets two
small z3 calls, "does not fail" and "keeps the invariant", that assume
only the facts at its own PC. Small contexts are what keep these proofs
fast. The examples in [`examples/cbmc`](../../../../examples/cbmc/README.md)
are written this way, with `saved_caller` and `discharge_call_safety`.

`kdrag.contrib.cbmc.memory` holds the memory facts:
- `memory_lemmas` covers the defined `load<n>`, `store<n>`, `fresh` and
  `alloc` operations.
- `valid_byte_range` is the precondition under which `goto_check_c`'s
  pointer checks pass.
- `indexed_byte_access` says byte `i` of a valid range is at `p + i`.
- `indexed_byte_bound` gives the bound CBMC's bounds check needs.

## Coverage

Fixed-width integers, fixed arrays, packed structs and unions, globals,
direct calls, and little-endian object memory. Pass `object_bits` to
`reflect` when CBMC's differs from 8. Object IDs are assigned
monotonically. Running out raises event `-1` and stops, so `valid_no_fail` says
nothing about what happens after that. Pointer encodings,
allocation identity, and the effects of invalid accesses are
model-dependent. The checked properties are the ones present in the GOTO
model.

The tests compare concrete reflected executions with GCC and Clang at
`-O0` and `-O2`, and assertion outcomes with CBMC 6.11.0.
