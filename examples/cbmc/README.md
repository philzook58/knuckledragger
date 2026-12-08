# CBMC proof examples

The statement files load their sibling C sources with `cbmcpy`, enable
pointer and bounds checks, and reflect the model. The inputs are symbolic
declarations and each `*_spec` value is a quantified formula.

- [Sum two byte ranges](sum_two_spec.py), with [proof](sum_two_proof.py)
- [Copy bytes, copy an integer, and copy via a scratch buffer](memcpy_spec.py),
  with [proof](memcpy.py)

The sum statement module calls the proof function and checks the returned
`kd.Proof` against `sum_two_spec`. The supporting byte-sum and buffer definitions live
in [sum_two_model.py](sum_two_model.py).

From the repository root, with Knuckledragger and the optional
[`cbmcpy` bindings](https://github.com/philzook58/cbmcpy) installed, run

```sh
python -m examples.cbmc.sum_two_spec
python -m examples.cbmc.memcpy
```

Add `--show-spec` to the sum command to print the checked theorem.
Run `python -m examples.cbmc.memcpy_spec` to print the copy formulas.
