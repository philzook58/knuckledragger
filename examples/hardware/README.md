# Hardware as functions from state to state

- The state is a struct.
- A **step** is a function from state to state. If it can not run now, it does nothing.
- A **cycle**, all that happens between two ticks of the clock, is some steps one after the other.
- The **spec** is a simpler function on a simpler state, and `view` says which of its states we are in.

Each step is proved alone: it does one step of the spec, or nothing that `view` can see. A cycle is then proved
from those facts, without opening the steps. So the order of the steps is free, and it decides the hardware:

```python
single   = execute(fetch(s))   # a whole instruction in one clock
pipeline = fetch(execute(s))   # execute one instruction while fetching the next
```

For Verilog, the cycle is written as a relation with a name for the wires after each step:

```python
pipeline_cpu = kd.define("pipeline_cpu", [switches, insn, leds, addr, s, s1], smt.Exists([after_execute], And(
    leds == s.regs.out,
    after_execute == execute(s, switches),
    addr == after_execute.regs.pc,
    s1 == fetch(after_execute, insn))))
```

- [hardware.py](hardware.py) prints such a relation, and proves that Yosys reads the same relation from the text.
  So the printer is not trusted, but Yosys and its SMT-LIB output are.
  `read_back(m, by_ebmc)` proves the same with EBMC as the reader. It needs the `solvers` extra.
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
| what is a module? | a relation of one clock | relations on whole signals, Horn clauses, classes with methods |
| when can a step run? | it is total, and does nothing otherwise | a guard next to each step |
| who picks the steps of a cycle? | the designer, by composing them | a scheduler that finds conflicts, as in Bluespec |
| what is syntax? | nothing, only z3 terms | sequences, sets and trees of rules |

The others also worked, but needed more machinery than these designs use. There are no submodules, and
each memory is outside, behind ports.
