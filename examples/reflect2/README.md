# Python functions reflected with `reflect2`

Each file writes a program as ordinary Python and reflects it with
[`kdrag.contrib.reflect2`](../../src/kdrag/contrib/reflect2.py). The one definition is used for proofs
and runs in WebAssembly.

- [td4.py](td4.py): the 4-bit TD4. Its state is a tuple of ints, so it also runs as Python. Proves that
  the registers stay four bits wide and that a program copies the switches to the output.
- [hack.py](hack.py): the Hack CPU of nand2tetris, over bitvectors and an array. Proves the ALU's table
  of functions, and that the book's `Max.asm` is correct on nonnegative inputs. It is not correct on
  all inputs, because its subtraction can overflow.
- [effects.py](effects.py): a generator that prints `0 .. n`, run with handlers in Python and in
  WebAssembly. Proves with a handler defined in the logic that it prints exactly `0 .. n` and returns.
