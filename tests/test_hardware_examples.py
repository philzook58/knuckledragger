"""The proofs run when the examples are imported."""

from dataclasses import dataclass
from typing import Annotated

import pytest

pytest.importorskip("yowasp_yosys")

from examples.hardware.fifo import FIFOS, START, cycle
from examples.hardware.hardware import (
    Module,
    implements,
    reflect_ebmc,
    reflect_yosys,
    verilog,
)
from examples.hardware.td4 import PIPELINE, SINGLE
from kdrag import smt
from kdrag.contrib.reflect2 import reflect


@pytest.mark.parametrize("module", [FIFOS, SINGLE, PIPELINE], ids=lambda m: m.name)
def test_yosys_agrees(module):
    implements(reflect_yosys(module, verilog(module)), module)


def test_ebmc_agrees():
    """A second opinion on what the Verilog means. The TD4 also needs `<` in `contrib.cbmc.ebmc`."""
    pytest.importorskip("cbmcpy")
    implements(reflect_ebmc(FIFOS, verilog(FIFOS)), FIFOS)


@pytest.mark.parametrize(
    "right, wrong, name",
    [("+ 8'd1", "+ 8'd2", "s_n"), ("s_total = 8'd0", "s_total = 8'd1", "s_total")],
)
def test_wrong_verilog_is_caught(right, wrong, name):
    text = verilog(FIFOS)
    assert right in text
    model = reflect_yosys(FIFOS, text.replace(right, wrong))
    with pytest.raises(ValueError, match=f"{name}$"):
        implements(model, FIFOS)


type Byte = Annotated[int, smt.BitVecSort(8)]


@dataclass(frozen=True)
class Shifted:
    out: Byte


@reflect
def shifter(s: Byte, by: Byte, arith: bool) -> tuple[Shifted, Byte]:
    return Shifted(s), s >> by if arith else s & by


def test_signed_shift_next_to_unsigned():
    """In Verilog one unsigned branch makes `>>>` unsigned in the other"""
    m = Module(shifter, -128)
    text = verilog(m)
    implements(reflect_yosys(m, text), m)
    with pytest.raises(ValueError, match="s$"):
        implements(reflect_yosys(m, text.replace("$unsigned", "")), m)


@reflect
def total(s: Byte, by: Byte) -> Byte:
    return s + by


@dataclass(frozen=True)
class Total:
    total: Byte


@reflect
def adder(s: Byte, by: Byte) -> tuple[Total, Byte]:
    return Total(s), total(s, by)


def test_function_with_the_name_of_an_output():
    m = Module(adder, 0)
    implements(reflect_yosys(m, verilog(m)), m)


def test_steps_run_as_python():
    state = START
    totals = [(state := cycle(state)).total for _ in range(8)]
    assert totals == [0, 0, 0, 1, 3, 6, 10, 15]
