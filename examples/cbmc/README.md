# CBMC proof examples

The statement files load their sibling C sources with `cbmcpy`, enable
pointer and bounds checks, and reflect the model. The inputs are symbolic
declarations and each `*_spec` value is a quantified formula. Each proof
states an invariant at every PC of the functions that can be active and checks
them with `prove_invariant`.

- [Sum two byte ranges](sum_two_spec.py), with [proof](sum_two_proof.py)
- [Copy bytes, copy an integer, and copy via a scratch buffer](memcpy_spec.py),
  with [proof](memcpy_proof.py)
- [A C contract checked through CBMC's instrumentation](bump_spec.py),
  with [proof](bump_proof.py)

The statement modules call the proof functions and check each returned
`kd.Proof` against its declared formula. The supporting definitions live in
[sum_two_model.py](sum_two_model.py) and [memcpy_model.py](memcpy_model.py).

From the repository root, with Knuckledragger and the optional
[`cbmcpy` bindings](https://github.com/philzook58/cbmcpy) installed, run

```sh
python -m examples.cbmc.sum_two_spec
python -m examples.cbmc.memcpy_spec
python -m examples.cbmc.bump_spec
```

Each command proves and prints its formulas, in about a second
(`memcpy`, three theorems, takes about four).

## TLA+

[`tla/`](tla) proves invariants of TLA+ modules read by EBMC, which comes with
`cbmcpy`:

- [The hour clock](tla/hour_clock.py), and x86 code that implements it
- [An interrupt race](tla/gindex.py): the atomic module is proved, and a GDB
  trace of the real code is not one of its behaviors
- [A byte copy](tla/memcpy.py) with a strengthened invariant
- [Finding duplicates](tla/duplicates.py), a PlusCal algorithm

```sh
python -m examples.cbmc.tla.hour_clock
```
