"""Run CBMC itself on a GOTO model, for example before attempting a proof."""

from __future__ import annotations

import json
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    import cbmcpy as cp


def cbmc_properties(
    model: cp.goto_modelt, function: str, *options: str, timeout: float | None = 60
) -> list[dict]:
    """CBMC's verdict for each property of this exact GOTO model.

    Writes the model (after any instrumentation, such as ``goto_check_c`` or
    ``code_contractst``) and runs ``cbmc`` on it with ``--no-standard-checks``,
    so CBMC checks the same assertions a reflected proof is about. Uses the
    ``cbmc`` bundled with cbmcpy, else the one on ``PATH``. ``options`` are
    extra CBMC arguments, e.g. ``"--unwind", "5"`` for code with loops.
    Returns CBMC's result for each property: a dict with ``property`` (the
    ID CBMC assigns), ``description`` and ``status`` (``SUCCESS``,
    ``FAILURE``, ...). In-process instrumentation leaves reflected
    properties without IDs, so match them by description.
    """
    import cbmcpy as cp

    bundled = getattr(cp, "cbmc_path", None)
    cbmc = bundled if bundled and Path(bundled).exists() else shutil.which("cbmc")
    if cbmc is None:
        raise FileNotFoundError("no cbmc: install cbmcpy with the bundled binary")
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "model.gb")
        cp.write_goto_binary(binary, model)
        run = subprocess.run(
            [cbmc, binary, "--function", function, "--no-standard-checks"]
            + ["--json-ui", *options],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    messages = json.loads(run.stdout)
    return [p for message in messages for p in message.get("result", [])]
