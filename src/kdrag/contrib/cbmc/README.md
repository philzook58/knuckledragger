# CBMC GOTO reflection

`kdrag.contrib.cbmc.reflect` takes a `cbmcpy.goto_modelt` and exposes its
execution as named Knuckledragger definitions. Install the nanobind version
of `cbmcpy` from a checkout of [cbmcpy](https://github.com/philzook58/cbmcpy)
with `python -m pip install /path/to/cbmcpy`. The distribution is `kdrag-cbmc`.

```python
import cbmcpy as cp
from kdrag.contrib.cbmc import reflect

model = cp.initialize_goto_model(["example.c"], {"function": "count_up"})
program = reflect(model, entries=("count_up",))
f = program.functions["count_up"]
print(f.pretty())  # every PC, its C source context, and its equation
# Use f.pretty(show_equations=False) for an overview with checks and call targets.
# Use f.pretty(show_goto=True) to include the original GOTO instructions.

# Inspect just the loop header.
head, = f.loop_heads
block = f.blocks[head]
print(f.pretty(pc=block.pc))
print(block.relation.defn.thm)
for site in block.sites:
    print(site.instruction)
print(f.assertions)
```

`f.blocks` is indexed by original GOTO location. `program.blocks_by_pc`
looks up the separate integer PCs used in the equations. Each block has a
name derived from its source label, loop role, or instruction and source
line. For a quick control-flow listing, print the names of its CFG successors.

```python
for block in f.blocks.values():
    targets = [program.blocks_by_pc[pc].name for pc in block.successor_pcs]
    print(block.pc, block.name, "->", targets)
```

These are intraprocedural GOTO edges. A call's CFG successor is its return
continuation. The call equation itself enters the callee. In proofs, use
`block.pc` as the integer value of a named block.

`entries` selects functions, their transitive callees, and
`__CPROVER_initialize` when present. The default imports every available
body. Prepare the model first with the CBMC passes and library bodies you
want to reason about. For example, `cp.goto_check_c` adds pointer and bounds
properties and `cp.link_to_library` provides the GOTO bodies for `malloc` and
`free` when called from the CBMC entry. Reflection does not run either pass.

## State and proofs

Each definition `block(before, event, after)` describes one basic block or
one effect such as a call, assertion, or assumption. Its formula contains
ordinary SMT arithmetic, object memory, state updates, and local existential
choices. `program.step` dispatches to these definitions. `program.trace`
recognizes nonempty sequences of adjacent states, and `program.reach` means
there is such a sequence between two states.

`program.entry("__CPROVER__start")` constructs the ordinary CBMC startup
configuration when that body was reflected. To reason about a direct
function call, use `program.entry(name, *arguments, world=world)` with an
explicit shared world. For initialized globals, obtain the world from an
execution of `__CPROVER_initialize`. The default is the zero-initialized
world before those GOTO initialization instructions. `program.returned`
recognizes a normal top-level return, and a function's `result` selector
reads its value from the active frame.

Event zero is ordinary execution. A positive event indexes
`program.assertions` and identifies a failed GOTO assertion. The assertion
step still advances, so a later false assumption cannot erase a failure.
`program.no_bad(initial)` excludes all such events from finite execution
prefixes. Write the invariant and proof as ordinary Knuckledragger code. The
[handwritten loop proof](../../../../tests/test_cbmc_reflect.py) unfolds the
block equations and proves per-step preservation. `block_dispatch` in
`kdrag.contrib.cbmc.proof` identifies the applicable block at a known frame
and PC. It shares cached block guard proofs with `terminal_has_no_step`.
`reachable_invariant` lifts a user-proved initial and preservation
fact to every reachable state by induction over finite traces.

`program.safe_call` builds a statement for a direct call. If the precondition
holds, it requires both `no_bad` and `within_capacity`, and applies the
postcondition to every normal return. Its callback receives the C result
(`None` for void) and the final world. Quantify symbolic inputs explicitly.

```python
from kdrag.smt import BitVec, ForAll

n = BitVec("n", 32)
count_up_spec = ForAll(
    [n],
    program.safe_call("count_up", n, on_return=lambda result, world: result == n),
)
```

The [byte-sum proof example](../../../../examples/cbmc/sum_two_proof.py) uses
these lemmas with a symbolic buffer, length, and call stack. It checks
that each callee step is safe, preserves the world, and either stays in
the callee or resumes the caller with the sum modulo `2**32`.
`sum_two(p, n, q, m)` uses this contract twice. Its theorem quantifies
over both buffers and lengths and the initial world. Given both buffer
preconditions, it establishes `no_bad` and `within_capacity`. Any normal
top-level return preserves the initial world and returns the combined
byte sum modulo `2**32`. The concrete
`example()` in the C fixture exercises the same wrapper with two
initialized arrays. Read the
[standalone theorem](../../../../examples/cbmc/sum_two_spec.py) for the
statement and its assumptions.

The [AutoCorres copy example](../../../../examples/cbmc/memcpy_spec.py)
specifies a byte copy over live, disjoint ranges, including disjoint
interior slices of one object. Its postcondition describes the whole
world with only the destination bytes replaced. The
[proof](../../../../examples/cbmc/memcpy_proof.py) checks the loop once. It
uses that result in `memcpy_int` to prove equality of the four-byte
integer images, and twice in `memcpy_seq` to copy via an intermediate
buffer. The two calls each need disjoint ranges. The original source
and final destination may overlap.

See [Running the examples](../../../../examples/cbmc/README.md).

`kdrag.contrib.cbmc.memory.indexed_byte_access(program)` checks a
range-to-access lemma for the reflected program's pointer layout and
world. Reuse its instances at byte operations. The proof module also
provides `suspended_caller` to identify a saved call-site frame and
`discharge_call_safety` to use a checked invariant for the two safety
clauses of an opened `safe_call` goal.
`return_summary` builds a continuation relation from the reflected return
equation. The callee proof establishes that its reachable return frames
satisfy this summary.

## Coverage and correspondence

The fragment includes fixed-width integers, fixed arrays and packed
aggregates, globals, direct calls, and little-endian object memory. Supply
CBMC's object-bit setting to `reflect` when it differs from eight. Linked
allocation models use monotonically assigned object IDs. Exhausting the IDs
emits event `-1` and stops the model, so check `program.within_capacity`
when a theorem depends on continued execution. Pointer encodings, allocation
identity, and the effects of invalid memory operations are model-dependent.
The reflected properties are the checks in the supplied GOTO model.

The integration tests compare observable returns, global and caller-owned
values, and a loop's observation buffer with GCC and Clang at `-O0` and
`-O2`. They also compare selected assertion outcomes with CBMC 6.11.0.
Run them with `python -m pytest tests/test_cbmc_reflect.py` after installing
the bindings.
