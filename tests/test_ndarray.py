import pytest
import wasmtime

import kdrag.config as config
from kdrag.contrib.ndarray import check, examples, laws
from kdrag.contrib.ndarray.evaluate import evaluate
from kdrag.contrib.ndarray.frontend import NumPy


@pytest.mark.parametrize("dt", check.DTYPES)
@pytest.mark.parametrize("example", examples.EXAMPLES, ids=lambda e: e.__name__)
def test_examples_match_numpy(example, dt):
    dt = check.DTYPES[dt]
    assert check.run_model(example, dt) == check.run_numpy(example, dt)


def test_int64_overflow_traps():
    # NumPy wraps; Int has no int64 bound, so the compiled code traps instead.
    np = NumPy()
    with pytest.raises(wasmtime.Trap):
        evaluate(np.array([2**62]) * 4)


def test_shape_errors():
    np = NumPy()
    with pytest.raises(ValueError, match="do not broadcast"):
        np.arange(3) + np.arange(4)
    with pytest.raises(TypeError, match="float64"):
        np.zeros(3, "float64")


def test_laws_are_quick(monkeypatch):
    monkeypatch.setattr(config, "timing", True)
    monkeypatch.setattr(config, "perf_log", [])
    for rank in range(5):
        laws.transpose_transpose(rank)
    for rank in range(1, 5):
        laws.add_comm(rank)
    for rank in range(1, 4):
        for axis in range(rank):
            laws.sum_add_distrib_axis(rank, axis)
    laws.transpose_matmul()
    laws.reshape_reshape(3, 4)
    solves = [e for tag, _, e in config.perf_log if tag == "solver.check"]
    assert solves and max(solves) < 0.5
