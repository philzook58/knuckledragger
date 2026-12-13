"""Export the required analysis proof objects as Lean or SMT-LIB."""

import argparse
import importlib
import json
from pathlib import Path
import subprocess

from kdrag.contrib import certificate
from kdrag.contrib.certificate import replay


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


def export_queries(dest, targets):
    """Share identical proof objects across roots. Keep files for diagnostics."""
    dest.mkdir(parents=True)
    seen = set()
    for name, root in targets.items():
        for i, (step, rule) in enumerate(certificate._steps(root, {})):
            if rule != "prove" or id(step) in seen:
                continue
            seen.add(id(step))
            group = "both" if replay.cvc5_fragment(step) else "z3"
            path = dest / group / f"{name}_{i}.smt2"
            path.parent.mkdir(exist_ok=True)
            path.write_text(replay.smt2(step))


def check_queries(dest):
    for solver in ("z3", "cvc5"):
        files = sorted((dest / "both").glob("*.smt2"))
        if solver == "z3":
            files += sorted((dest / "z3").glob("*.smt2"))
        if not files:
            raise ValueError(f"No queries to check with {solver}")
        for path in files:
            result = subprocess.run(
                [solver, str(path)], capture_output=True, text=True, timeout=15
            )
            if result.returncode or result.stdout.strip() != "unsat":
                raise RuntimeError(
                    f"{solver} failed on {path}: {result.stdout} {result.stderr}"
                )
        print(f"{solver} confirmed {len(files)} solver calls")


def generate(dest, *, smt=False):
    config = json.loads((REFERENCE / "comparator.json").read_text())
    targets = proofs(config["theorem_names"])
    if smt:
        export_queries(dest, targets)
        check_queries(dest)
    else:
        certificate.project(dest, targets, mode="steps", abstract_reals=True)
        print(f"Exported {len(targets)} complete proofs to {dest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument(
        "--smt", action="store_true", help="Export and replay solver calls only"
    )
    args = parser.parse_args()
    generate(args.dest, smt=args.smt)
