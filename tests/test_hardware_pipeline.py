"""The proofs run when `pipeline_proof` is imported. Here is only the Verilog."""

import pytest

pytest.importorskip("yowasp_yosys")

import examples.hardware.pipeline_proof  # noqa: F401
from examples.hardware.hardware import implements, reflect_yosys, verilog
from examples.hardware.pipeline import RISCV


def test_yosys_agrees():
    implements(reflect_yosys(RISCV, verilog(RISCV)), RISCV)


def test_wrong_verilog_is_caught():
    text, right = verilog(RISCV), "s_epoch <= retire_epoch"
    assert right in text
    model = reflect_yosys(RISCV, text.replace(right, "s_epoch <= !retire_epoch"))
    with pytest.raises(ValueError, match="s_epoch$"):
        implements(model, RISCV)
