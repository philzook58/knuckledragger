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

## What is not proved

- That something happens. `cycle_ok` also holds for a cycle that does nothing. Here `keeps_going` and
  `one_instruction` say more, but that is written by hand for each design.
- Many cycles. Each theorem is about one cycle from a good state, and the induction over cycles is left out.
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
