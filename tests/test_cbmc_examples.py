"""Keep the runnable CBMC proof examples checked in CI."""

from importlib import import_module

import pytest

cp = pytest.importorskip("cbmcpy")
needs_contracts = pytest.mark.skipif(
    not hasattr(cp, "to_code_with_contract_type"),
    reason="cbmcpy build without function-contract bindings",
)


@pytest.mark.parametrize(
    "example",
    [
        pytest.param("sum_two_spec", id="sum_two", marks=needs_contracts),
        pytest.param("memcpy_spec", id="memcpy"),
    ],
)
def test_cbmc_example(example):
    import_module(f"examples.cbmc.{example}").main()
