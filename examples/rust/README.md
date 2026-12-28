# Knuckledragger to Rust

`kdrag.contrib.rust.emit(f)` prints a self-contained Rust module for a defined function and what it
calls. `kdrag.contrib.rust.machine.emit_machine` does the same for a register machine.

- `functional.py`: lists, a red-black tree, sequences, and arrays, as Rust
- `embedded/hack.py`: the Hack CPU on a bare RISC-V board (in QEMU), with no allocator

## Memory

The compiler moves a value at its last use, borrows parameters that are only read, and clones
otherwise. The generated code is the same for every heap. Only the support code differs.

- `heap="rc"`: `Rc` for recursive data, `Rc<Vec>` for sequences and tables. A write or append is in
  place if nobody else holds the value, and otherwise copies.
- `heap="static"`: no allocator. Tables are `&'static mut [V]` and cannot be cloned, so a program that
  needs two versions of a table is rejected by `rustc`. Recursive data and sequences are not available.

Alternatives, measured on 2026-12-28 (best times, in ms):

| | `Rc` | `Rc`, pool allocator | arena, never freed | `Box`, deep clones | wasm, wasmtime 47 |
|---|---|---|---|---|---|
| insertion sort, list of 1000 | 7.8 | 1.7 | 1.5 | 6.6 | 34 |
| 100,000 red-black inserts | 54 | 34 | 27 | 37 | 551 |
| 20,000 appends | 0.07 | 0.07 | 0.07 | 29 | 416 |
| 500,000 array steps | 0.8 | 1.0 | 0.8 | 0.9 | traps |
| parse 503 KB of JSON | 4.5 | 3.2 | 2.7 | | |

Reusing a node that is taken apart for the next one made is on the local branch `rust-node-reuse`. It
makes the insertion sort 6x faster, but does nothing for JSON, and helps the tree only if `balance` is
unfolded into `ins`. A faster allocator helps all three without changing the compiler.

An array write with `rpds::Vector` takes 42 ns if in place and 278 ns if not, against 1.6 ns for
`Rc<Vec>` in place. It only wins if old versions are kept all the time.

## Larger programs

| program | checked against | speed |
|---|---|---|
| JSON parser | Python, 3000 random documents | 4.5 ms for 503 KB (CPython's C parser: 3 to 4) |
| wasm interpreter | Python, 19 programs | about 4 µs per loop iteration, not profiled |
| 6502, nestest | its log, 5003 lines | 115M instructions/s |
| DOOM, RV32 | native build, first 1500 frames of demo 1 | 490 to 530 frames/s, 570 to 600 with `static` |

On a bare RISC-V board in QEMU: the Hack CPU is 5.5 KB of code, nestest passes without an
allocator, and the JSON parser is 22.5 KB of code and used 95 KB of heap for a 4.4 KB document.

## Limits

- `Int` is `i64` and panics on overflow.
- Refused: quantifiers, `==` on datatypes with floats in them, `fpMin`, `fpMax`, `fpRem`, and rounding
  modes other than nearest-even.
- Calls that are not tail calls to the function itself use the stack, and nothing bounds it.
- The compiler, the support code and `rustc` are trusted. Nothing here is a proof.
