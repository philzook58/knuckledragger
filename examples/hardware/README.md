# Hardware as functions from state to state

- The state is a frozen dataclass.
- A **step** is a Python function from state to state. If it can not run now, it does nothing.
- A **cycle**, all that happens between two ticks of the clock, is some steps one after the other.
- The **spec** is a simpler function on a simpler state, and `view` says which of its states we are in.

[`reflect2`](../../src/kdrag/contrib/reflect2.py) turns these functions into definitions:

```python
@reflect
def pop(s: Top) -> Top:
    if not s.b.full:
        return s
    return replace(s, b=replace(s.b, full=False), total=s.total + s.b.data)
```

Each step is proved alone: it does one step of the spec, or nothing that `view` can see. A cycle is then proved
from those facts, without opening the steps. So the order of the steps is free, and it decides the hardware:

```python
execute(fetch(s, insn), switches)   # a whole instruction in one clock
fetch(execute(s, switches), insn)   # a pipeline: execute one instruction while fetching the next
```

What one step writes and a later step of the same cycle reads is a wire. What is read before it is written comes from
the cycle before, so it is a register. In the first line that makes `insn` a wire, in the second a register.

A module is a function from the state and the inputs to the outputs and the next state:

```python
@reflect
def pipeline_cpu(s: Cpu, switches: Nibble, insn: Byte) -> tuple[Out, Cpu]:
    after = execute(s, switches)
    return Out(s.regs.out, after.regs.pc), fetch(after, insn)
```

- [hardware.py](hardware.py) prints such a function. Each call of a function becomes wires with its name, like `pop_total`.
  Then it takes the text back into the logic, and proves that it is the same function:

  ```python
  text = verilog(FIFOS)
  implements(reflect_yosys(FIFOS, text), FIFOS)
  ```

  So the printer is not trusted, but Yosys and its SMT-LIB output are. `reflect_ebmc` is a second opinion on what the
  text means. It needs the `solvers` extra.
- [fifo.py](fifo.py): two fifos in a row. Start here.
- [td4.py](td4.py): the 4-bit TD4, as a single-cycle CPU and as a pipeline. Its instructions are proved equal to the
  [interpreter in Python](../reflect2/td4.py).

Run `python -m examples.hardware.fifo`. It needs the Knuckledragger `yosys` extra.

## A RISC-V pipeline

- [rv32i.py](rv32i.py), the spec: what a program does, one instruction after the other. It is plain Python, close to the
  tables of the manual.
- [pipeline.py](pipeline.py), the CPU: six steps. It guesses the next instruction, finishes instructions out of order, and has one
  port to a memory that answers when it likes.
- [pipeline_proof.py](pipeline_proof.py), the proofs.

The CPU needs more cycles than instructions, and not always the same number. So we compare what they write in a log, one
`Report` for each instruction that is done. A cycle in which no instruction leaves the pipeline adds nothing:

```python
@reflect
def log(n: int, rom: Mem, ready: When, x: Machine) -> list[Report]:
    """The pipeline after `n` cycles"""
    if n <= 0:
        return []
    before = log(n - 1, rom, ready, x)
    last = answers(rom, run(n - 1, rom, ready, x), ready(n - 1)).cpu
    return before + [says(last.r0)] if commits(last) else before
```

There is no log in the hardware. It is a function of the run, for the theorem:

```python
same_log = ForAll([rom, regs, mem, ready, n], n >= 0,
    log(n, rom, ready, on) == program_log(done(n, rom, ready, on), rom, first))
```

| question | answer |
|---|---|
| for which cases? | every program, registers and memory at power-on, number of cycles, and time when the memory answers |
| does it get anywhere? | `gets_on`: in each cycle an instruction is done, or `rank` goes down, or the memory did not answer |
| is it the Verilog? | `next_to_memory`: the module is the `cycle` of the theorem. `implements`: the Verilog is the module |
| what to read? | `rv32i.py`, and `Report`, `says`, `should_say`, `run`, `log`, `program`, `program_log`, `done`, `power_on`, `less` |
| what not to read? | `inv`, `view`, the steps. If they are wrong, a proof fails |
| what is left out? | traps (odd addresses, unknown instructions), `fence`, `ecall`, `ebreak`, and programs that write to themselves. Register 0 must be 0 at power-on, which the theorem does not say |

`rv32i.py` is written by hand, and a mistake in it is also in the CPU, because they share `result` and `next_pc`.

## What is not proved

- For the fifos and the TD4, many cycles: each theorem is about one cycle from a good state.
- That the three facts in the table hold together, in one theorem about the Verilog.
- Everything after Yosys: gates, placement, timing.

## Choices

| question | here | also tried |
|---|---|---|
| what is a module? | a function from state and inputs to outputs and next state | relations on one clock or on whole signals, Horn clauses, classes with methods |
| when can a step run? | it is total, and does nothing otherwise | a guard next to each step |
| who picks the steps of a cycle? | the designer, by composing them | a scheduler that finds conflicts, as in Bluespec |
| what is syntax? | nothing, only reflected functions | sequences, sets and trees of rules |

The others also worked, but needed more machinery than these designs use. There are no submodules, and
each memory is outside, behind ports.
