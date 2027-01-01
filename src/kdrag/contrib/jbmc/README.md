# JBMC Java bytecode reflection

`kdrag.contrib.jbmc` loads JVM bytecode (`.class` / `.jar`) through
`cbmcpy`'s JBMC front end and reflects the lowered GOTO model into
Knuckledragger definitions using `kdrag.contrib.cbmc`.

## Workflow

1. **Compile or locate bytecode.** Use `compile_java("Foo.java", outdir=...)`
   (wraps `javac -g`) or pass existing `.class` / `.jar` files directly.
2. **Load and lower with JBMC.** `goto_model(..., function="Foo.countUp:(I)I")`
   runs JBMC's lazy loader and Java lowering passes (`remove_instanceof`,
   `remove_virtual_functions`, `replace_java_nondet`, `convert_nondet`,
   `remove_java_new`, `remove_exceptions`) while preserving `SET_RETURN_VALUE`.
3. **Check with bundled JBMC.** `jbmc_properties(model, "Foo.countUp:(I)I")`
   runs `jbmc --gb` on the exact same GOTO model so bad specs fail fast.
4. **Reflect and prove.** `reflect(model, entries=("Foo.countUp:(I)I",))`
   returns a standard `kdrag.contrib.cbmc.Program` ready for `meets_spec`,
   `prove_invariant`, and `finish_meets_spec`.

```python
import kdrag as kd
from kdrag import smt
from kdrag.contrib import jbmc
from kdrag.contrib.cbmc.proof import finish_meets_spec, prove_invariant

model = jbmc.goto_model("Demo.class", function="Demo.div:(II)I")
program = jbmc.reflect(model, entries=("Demo.div:(II)I",))
```

## Java-specific modeling details

- **No signed-overflow UB:** Java `int`/`long` wrap in two's complement, matching
  SMT bitvectors directly.
- **Runtime checks vs exceptions:** By default (`throw_runtime_exceptions=False`),
  JBMC emits null-pointer, array-bounds, divide-by-zero, and dynamic-cast checks
  as explicit GOTO `ASSERT` instructions reflected in `Program.properties`.
  Passing `throw_runtime_exceptions=True` models them as thrown exceptions
  lowered to `java::@inflight_exception`; use `jbmc.no_exception(program, world)`
  to assert no uncaught exception escapes.
- **Objects, virtual dispatch, and arrays:** `remove_virtual_functions` lowers
  virtual calls to `@class_identifier` comparisons (interned 32-bit `ID_string`
  constants), and `remove_java_new` lowers `new` and `new T[n]` to dynamic
  allocations (`allocate` / `java_new_array_data` + `ARRAY_SET`).
- **Scope:** Primitive arithmetic, loops, static/instance methods, inheritance,
  `instanceof`, `new` / arrays, and `try`/`catch` exceptions are supported.
  JBMC's string solver primitives (`cprover_string_*`) and multi-threading are
  outside the reflected fragment.
