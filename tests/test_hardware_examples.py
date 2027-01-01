"""The proofs run when the examples are imported."""

import pytest

pytest.importorskip("yowasp_yosys")

import examples.hardware.hardware as hardware
import kdrag as kd
from examples.hardware.fifo import FIFOS, out, s, s1
from examples.hardware.td4 import PIPELINE, SINGLE
from kdrag import smt


@pytest.mark.parametrize(
    "module", [FIFOS, SINGLE, PIPELINE], ids=lambda m: m.rel.name()
)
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


def test_each_wire_has_one_driver():
    def module(name, *equations):
        rel = kd.define(name, [out, s, s1], smt.And(out == s.total, *equations))
        return hardware.Module(rel, [], [out], s, s1, FIFOS.start)

    with pytest.raises(AssertionError, match="nothing drives s1_n"):
        hardware.solved(module("no_driver"))
    with pytest.raises(AssertionError, match="can not be driven"):
        hardware.solved(module("two_drivers", s1 == s, out == s.n))
    a, b = smt.BitVecs("a b", 8)
    loop = smt.Exists([a, b], smt.And(a == b + 1, b == a + 1, s1.n == a))
    with pytest.raises(AssertionError, match="depends on itself"):
        hardware.solved(module("loop", loop))
