# CBMC proof examples

The statement files load their sibling C sources with `cbmcpy`, enable
pointer and bounds checks, and reflect the model. The inputs are symbolic
declarations and each `*_spec` value is a quantified formula.

- [Sum two byte ranges](sum_two_spec.py), with [proof](sum_two.py)
- [Copy bytes, copy an integer, and copy via a scratch buffer](memcpy_spec.py),
  with [proof](memcpy.py)

The sum proof returns a `kd.Proof` and checks its conclusion against the
imported `sum_two_spec`. The supporting byte-sum and buffer definitions live
in [sum_spec.py](sum_spec.py).

From the repository root, with Knuckledragger and the optional
[`cbmcpy` bindings](https://github.com/philzook58/cbmcpy) installed, run

```sh
python -m examples.cbmc.sum_two
python -m examples.cbmc.memcpy
```

Run the corresponding `_spec` modules to print the formulas.
