"""Keep the runnable CBMC proof examples checked in CI."""

from importlib import import_module

import pytest

cp = pytest.importorskip("cbmcpy")
if not hasattr(cp, "code_contractst"):
    pytest.skip("cbmcpy is too old", allow_module_level=True)


@pytest.mark.parametrize(
    "example",
    [
        pytest.param("sum_two_spec", id="sum_two"),
        pytest.param("memcpy_spec", id="memcpy"),
        pytest.param("bump_spec", id="bump"),
    ],
)
def test_cbmc_example(example):
    import_module(f"examples.cbmc.{example}").main()
