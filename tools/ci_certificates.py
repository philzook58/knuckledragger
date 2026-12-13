"""Export the required analysis proof objects as a Lean core project."""

import importlib
import json
from pathlib import Path
import sys

from kdrag.contrib import certificate


REFERENCE = Path(__file__).resolve().parents[1] / "certificates" / "analysis"


def proofs(names):
    targets = {}
    for name in names:
        namespace, _, key = name.partition(".")
        module, _, attr = key.partition("__")
        if namespace != "KDrag" or not module or not attr or key in targets:
            raise ValueError(f"Invalid or duplicate certificate target: {name}")
        mod = importlib.import_module(f"kdrag.contrib.analysis.{module}")
        targets[key] = getattr(mod, attr)
    if not targets:
        raise ValueError("Empty certificate target list")
    return targets


def generate(dest):
    config = json.loads((REFERENCE / "comparator.json").read_text())
    targets = proofs(config["theorem_names"])
    certificate.project(dest, targets, mode="steps", abstract_reals=True)
    print(f"Exported {len(targets)} complete proofs to {dest}")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
