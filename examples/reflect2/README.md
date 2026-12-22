# Reflection examples

The CPU examples reflect Python step functions with
[`kdrag.contrib.reflect2`](../../src/kdrag/contrib/reflect2.py). The same definitions are used for
proofs and run in WebAssembly.

- [td4.py](td4.py): the 4-bit TD4. Its state is a tuple of ints, so it also runs as Python. Proves that
  the registers stay four bits wide and that a program copies the switches to the output.
- [hack.py](hack.py): the Hack CPU of nand2tetris, over bitvectors and an array. Proves the ALU's table
  of functions, and that the book's `Max.asm` is correct on nonnegative inputs. It is not correct on
  all inputs, because its subtraction can overflow.

[stress.py](stress.py) exercises list algorithms, edit distance, and persistent red-black insertion.
Run `python -m examples.reflect2.stress` from the repository root for the checks.
