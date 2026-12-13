"""Export and check complete proof DAGs from contrib.analysis in Lean core.

Run python tools/analysis_certificates.py NEW_DIRECTORY. Each .lean file is
independent. No axiom is automatically admitted as a premise.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import importlib
from pathlib import Path
import pkgutil
import subprocess
import sys

import kdrag as kd
from kdrag.contrib import analysis, certificate


def inventory():
    proofs = {}
    aliases = {}
    for _, module, _ in pkgutil.iter_modules(analysis.__path__):
        if module == "all":
            continue
        mod = importlib.import_module(f"{analysis.__name__}.{module}")
        for name, p in vars(mod).items():
            if not name.startswith("_") and isinstance(p, kd.Proof):
                proofs[id(p)] = p
                aliases.setdefault(id(p), []).append(f"{module}.{name}")
    for key, p in proofs.items():
        yield aliases[key], p


def check(path):
    try:
        result = subprocess.run(
            ["elan", "run", "leanprover/lean4:v4.35.0", "lean", "-j2", path.name],
            cwd=path.parent,
            capture_output=True,
            text=True,
            timeout=90,
        )
    except subprocess.TimeoutExpired:
        return "timeout"
    log = result.stdout + result.stderr
    path.with_suffix(".log").write_text(log)
    if result.returncode or "sorryAx" in log or "declaration uses `sorry`" in log:
        return "lean_failed"
    return "checked"


def run(dest):
    dest.mkdir(parents=True)
    counts = Counter()
    pending = []
    with (
        ThreadPoolExecutor(max_workers=4) as pool,
        (dest / "results.tsv").open("w") as out,
    ):
        print("name", "result", "aliases", "detail", sep="\t", file=out)
        for names, p in inventory():
            key = "analysis_" + names[0].replace(".", "_")
            try:
                source = certificate.lean({key: p}, mode="steps", abstract_reals=True)
            except (ValueError, NotImplementedError) as exc:
                detail = str(exc).splitlines()[0]
                reason = detail.split(":")[0]
                counts[reason] += 1
                print(
                    key, reason, ",".join(names), detail, sep="\t", file=out, flush=True
                )
                continue
            path = dest / (key + ".lean")
            path.write_text(source + f"#print axioms KDrag.{key}\n")
            pending.append((key, names, pool.submit(check, path)))
        print(len(pending), "generated", counts, flush=True)
        for key, names, future in pending:
            status = future.result()
            counts[status] += 1
            print(key, status, ",".join(names), "", sep="\t", file=out, flush=True)
    print(counts)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
