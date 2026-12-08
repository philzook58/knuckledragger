"""Keep the runnable CBMC proof examples checked in CI."""

from importlib import import_module

import pytest

pytest.importorskip("cbmcpy")


@pytest.mark.parametrize(
    "example",
    [
        pytest.param("sum_two_spec", id="sum_two"),
        pytest.param("memcpy_spec", id="memcpy"),
    ],
)
def test_cbmc_example(example):
    import_module(f"examples.cbmc.{example}").main()
