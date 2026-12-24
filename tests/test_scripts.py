import re
import subprocess
import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]


@pytest.mark.slow
@pytest.mark.parametrize(
    "script",
    [
        "examples/tutorial.py",
        "examples/nng.py",
        "examples/short_talk.py",
        "examples/LoVe/05_function.py",
        "examples/leroy_compiler/IMP.py",
        "examples/soft_found/lf/imp_demo.py",
        "examples/soft_found/lf/indprop_demo.py",
        "examples/soft_found/lf/Lists.py",
    ],
)
def test_script_execution(script):
    subprocess.run([sys.executable, script], cwd=ROOT, check=True, timeout=120)


def test_tactics_example():
    import examples.soft_found.lf.Tactics


def test_readme():
    content = (ROOT / "README.md").read_text(encoding="utf-8")
    python_code_blocks = re.findall(r"```python\n(.*?)```", content, re.DOTALL)
    assert python_code_blocks, "No Python code blocks found in README.md"

    for block in python_code_blocks:
        # Use one namespace for both top-level definitions and nested functions.
        exec(block, {})
