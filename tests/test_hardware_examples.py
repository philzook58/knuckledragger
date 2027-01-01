"""The proofs run when the examples are imported."""

import pytest

pytest.importorskip("yowasp_yosys")

import examples.hardware.hardware as hardware
import kdrag as kd
from examples.hardware.fifo import FIFOS, START, cycle
from examples.hardware.td4 import PIPELINE, SINGLE


@pytest.mark.parametrize("module", [FIFOS, SINGLE, PIPELINE], ids=lambda m: m.name)
def test_yosys_reads_the_relation(module):
    hardware.read_back(module)


def test_ebmc_reads_the_relation():
    """A second opinion on what the Verilog means. The TD4 also needs `<` in `contrib.cbmc.ebmc`."""
    pytest.importorskip("cbmcpy")
    hardware.read_back(FIFOS, hardware.by_ebmc)


@pytest.mark.parametrize(
    "right, wrong", [("+ 8'd1", "+ 8'd2"), ("s_total = 8'd0", "s_total = 8'd1")]
)
def test_wrong_verilog_is_caught(monkeypatch, right, wrong):
    text = hardware.verilog(FIFOS)
    assert right in text
    monkeypatch.setattr(hardware, "verilog", lambda m: text.replace(right, wrong))
    with pytest.raises(kd.kernel.LemmaError):
        hardware.read_back(FIFOS)


def test_steps_run_as_python():
    state = START
    totals = [(state := cycle(state)).total for _ in range(8)]
    assert totals == [0, 0, 0, 1, 3, 6, 10, 15]
