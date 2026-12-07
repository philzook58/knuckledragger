import importlib

import pytest


@pytest.mark.parametrize(
    "name",
    ["constant_acceleration", "exponential", "integrating_factor", "sho", "forced_sho"],
)
def test_ode_example_proofs(name):
    importlib.import_module(f"examples.ode.{name}")
