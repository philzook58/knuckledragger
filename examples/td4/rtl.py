"""The two RTL variants from the TD4 example."""

from pathlib import Path

RTL = Path(__file__).resolve().parent / "rtl"
DESIGNS = (
    ("td4_high2.sv", "td4_cpu_high", "carry"),
    ("td4_low.sv", "td4_cpu_low", "prev_carry"),
)
