# CBMC proof examples

The statement files load their sibling C sources with `cbmcpy`, enable
pointer and bounds checks, and reflect the model. The inputs are symbolic
declarations and each `*_spec` value is a quantified formula.

- [Sum two byte ranges](sum_two_spec.py), with [proof](sum_two_proof.py)
- [Copy bytes, copy an integer, and copy via a scratch buffer](memcpy_spec.py),
  with [proof](memcpy_proof.py)
- [A C contract checked through CBMC's instrumentation](bump_spec.py),
  with [proof](bump_proof.py). It is slow (about 30s).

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

Both commands prove and print their formulas.
