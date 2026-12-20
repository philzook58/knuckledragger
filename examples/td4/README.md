# TD4 program execution

[`td4.py`](td4.py) is a standalone interpreter with a four-bit PC and one
switch sample per instruction. The specification covers the twelve documented
opcodes. Register transfers include the immediate addition, and JNC tests
the previous carry.

The [RTL files](rtl/) come from the [TD4 post and notebook](https://www.philipzucker.com/td4_ebmc/).
They are the revised behavioral design and the chip-level design, with
trailing whitespace removed.

[`proof.py`](proof.py) reflects the interpreter with `kdrag.reflect`. For each
design, it proves that reset establishes agreement and that a step executing
any documented instruction preserves agreement on A, B, PC, OUT, and carry.
It checks a feasible six-step counting trace and proves direct agreement
between the two frontends under the same sampled reset and input schedule.

Install a `kdrag-cbmc` wheel with `cbmcpy.get_transition_system` and put
`yosys` or `yowasp-yosys` on PATH. The respective backends can also be run
independently with `--backend ebmc` or `--backend yosys`.

```bash
python examples/td4/proof.py --backend both
```

With Icarus and cocotb 2.x installed, run a deterministic replay of
`ADD B,1; OUT B; JMP 0` after reset. The test samples both designs after the
rising edge settles and checks the five state fields against Python.

```bash
python examples/td4/simulate.py
```

To replay a different program, pass `--replay ROM_HEX SWITCH_HEX`. A ROM
instruction uses two hex digits, and each switch sample uses one hex digit.

## Execute in Wasm

[`wasm.py`](wasm.py) compiles the functional Yosys model and compares the
result against Python on the counting program and a carry-dependent jump.
Pass `--output-dir` to save each standalone Wasm module.

```bash
python examples/td4/wasm.py --output-dir build/td4-wasm
```

Each module exports `main(state, insn, switches, notreset)`. The result
holds the updated packed state in bits 16:0, and A, B, PC, OUT from most
to least significant in bits 32:17. Call with reset low to initialize
the packed state, then reuse the updated state on each released step.
The modules require Wasm GC for internal records.
