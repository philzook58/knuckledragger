"""Run the examples on NumPy and, compiled to wasm, on the z3 model, and compare.

python -m kdrag.contrib.ndarray.check
"""

import numpy

from kdrag.contrib.ndarray import examples
from kdrag.contrib.ndarray.evaluate import evaluate
from kdrag.contrib.ndarray.frontend import NumPy

DTYPES = {"int64": numpy.int64, "int32": numpy.int32}


def outputs(np, example, dt) -> list:
    outs = example(np, dt)
    return list(outs) if isinstance(outs, tuple) else [outs]


def run_model(example, dt) -> list[tuple[tuple[int, ...], list]]:
    """The outputs of ``example`` on the z3 model, as ``(shape, entries)`` pairs."""
    return [evaluate(out) for out in outputs(NumPy(), example, dt)]


def run_numpy(example, dt) -> list[tuple[tuple[int, ...], list]]:
    return [
        (tuple(numpy.shape(o)), numpy.asarray(o).ravel().tolist())
        for o in outputs(numpy, example, dt)
    ]


if __name__ == "__main__":
    for example in examples.EXAMPLES:
        for name, dt in DTYPES.items():
            got, want = run_model(example, dt), run_numpy(example, dt)
            print(
                f"{example.__name__:20} {name:6} {'ok' if got == want else 'MISMATCH'}"
            )
            for k, (g, w) in enumerate(zip(got, want)):
                if g != w:
                    print(f"    output {k}: got {g}\n              want {w}")
