import pytest

import subprocess
import tempfile


@pytest.mark.slow
def test_examples():
    import examples.soft_found.lf.indprop
    import examples.soft_found.lf.imp as imp
    #import examples.kt as ks
    imp.AExp


def test_lazy_queue():
    from examples.lazy_queue import fill_and_drain, fill_and_reuse

    assert fill_and_drain(1000) == 500500
    assert fill_and_reuse(1022) == 1000 * 1022
