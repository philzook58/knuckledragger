# CBMC GOTO reflection

`kdrag.contrib.cbmc.reflect` turns a `cbmcpy.goto_modelt` into
Knuckledragger definitions: one step relation per basic block, and a
transition system built from them. Install the nanobind
[cbmcpy](https://github.com/philzook58/cbmcpy) bindings (distribution
`kdrag-cbmc`) with `python -m pip install /path/to/cbmcpy`.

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

Prepare the model first. `reflect` runs no CBMC passes except renumbering.
For example, `cp.goto_check_c` adds pointer and bounds properties, and
`cp.link_to_library` supplies the bodies of `malloc` and `free`. `entries`
selects functions, their callees, and `__CPROVER_initialize`. Without it,
every available body is reflected.

## Model

- **PCs** are GOTO location numbers. `reflect` recomputes them, because
  passes such as `goto_check_c` leave duplicates. `f.blocks[pc]` is the
  basic block starting there, `block.successors` its intraprocedural CFG
  edges, and `program.blocks` indexes every function. `RETURNED_PC` marks
  a frame after `END_FUNCTION`. Functions that must allocate a parameter
  or initialize a return value start at a negative entry-setup PC.
- **State** is `(frame, call_stack, world)`. `Frame` has one constructor per
  function, with its locals and `return_value`. A call pushes the caller
  at the PC of the call block. `END_FUNCTION` pops it and resumes at the
  block's successor.
- **World** holds CBMC-style object memory: `heap` bytes addressed by
  `(object, offset)` pointers, `object_size`, `live`, `dynamic`,
  `next_object`, and one field per global that is not address-taken.
  Address-taken locals and globals live in the heap. `program.r_ok`,
  `pointer_object`, and `pointer_offset` match the `__CPROVER_` builtins.
- **Events.** `step(before, event, after)` uses event 0 for ordinary
  execution. Event `k > 0` is a failed assertion `program.properties[k]`,
  whose `property_id` is CBMC's. Event `-1` means object IDs ran out. A
  failing assertion still advances, so a later `assume` cannot hide it.

`trace`, `reach`, `no_fail`, and `within_capacity` are definitions over
`step`. `program.valid_nf` states AutoCorres-style `validNF` for a direct
call. Under `requires`, the call has no failure and enough object IDs, and
every top-level return satisfies `ensures(return_value, final_world)`.
Quantify symbolic inputs yourself:

```python
from kdrag.smt import BitVec, ForAll

n = BitVec("n", 32)
spec = ForAll([n], program.valid_nf("count_up", n, ensures=lambda r, w: r == n))
```

### C contracts

CBMC function contracts written in the C source become definitions on
the function:

```c
void bump(int *p)
__CPROVER_requires(__CPROVER_rw_ok(p, sizeof(int)))
__CPROVER_ensures(*p == __CPROVER_old(*p) + 1)
{ *p = *p + 1; }
```

gives `f.requires(p, world)` and `f.ensures(p, old_world, world)`.
Non-void functions take `return_value` first in `ensures`. `valid_nf`
uses them for any clause you omit, and `program.contract(name)` is the
whole contract quantified over its inputs. Clauses may use
`__CPROVER_old`, `__CPROVER_return_value`, `__CPROVER_forall`/`exists`,
and the `__CPROVER_r_ok` family. Inside a contract, `r_ok` means what
`goto_check_c`'s pointer checks assert (`memory.valid_byte_range`).
`__CPROVER_assigns` is not read yet. This needs a cbmcpy build with
`to_code_with_contract_type`.

`program.entry(name, *args, world=w)` is a direct call with a shared world.
To get initialized globals, run `__CPROVER_initialize` from
`program.zero_world`.

## Proofs

`kdrag.contrib.cbmc.proof` has the generic pieces:

- `reachable_invariant` lifts an invariant to every reachable state, given
  its initial case and step preservation.
- `pc_assertions(program, f, state, {pc: assertion})` writes an invariant
  as one assertion per PC, in Floyd's style. `block_cases` proves a step
  claim block by block. Together they replace a hand-written case split
  over PCs.
- `step_at(program, f, block)` says `step` is `block.step` at that block's
  frame and PC. With `None`, it says no step leaves `RETURNED_PC`.
- `saved_caller` gives the suspended caller frame at a call site.
- `return_summary` gives the continuation of a non-void return.
- `discharge_call_safety` closes the safety half of an opened `valid_nf`
  goal.

`kdrag.contrib.cbmc.memory.valid_byte_range` is the precondition under
which `goto_check_c`'s pointer checks pass. `indexed_byte_access` turns it
into per-byte `r_ok` facts. The loop proof in
[the tests](../../../../tests/test_cbmc_reflect.py) is a small example.
[`examples/cbmc`](../../../../examples/cbmc/README.md) has larger ones:
two-call compositions and the AutoCorres `memcpy`.

## Coverage

Fixed-width integers, fixed arrays, packed structs and unions, globals,
direct calls, and little-endian object memory. Pass `object_bits` to
`reflect` when CBMC's differs from 8. Object IDs are assigned
monotonically. Running out raises event `-1`, so check `within_capacity`
when a theorem relies on continued execution. Pointer encodings,
allocation identity, and the effects of invalid accesses are
model-dependent. The checked properties are the ones present in the GOTO
model.

The tests compare concrete reflected executions with GCC and Clang at
`-O0` and `-O2`, and assertion outcomes with CBMC 6.11.0.
