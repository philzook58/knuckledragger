"""Reprove individual solver calls in contrib.zf. No claims about their premises."""

import importlib
from pathlib import Path
import pkgutil
import re
import subprocess
import sys

import kdrag as kd
from kdrag.contrib import zf, certificate


def obligations():
    seen = set()
    for item in pkgutil.iter_modules(zf.__path__):
        module = importlib.import_module(zf.__name__ + "." + item.name)
        for name, root in vars(module).items():
            if name.startswith("_") or not isinstance(root, kd.Proof):
                continue
            todo = [root]
            while todo:
                pf = todo.pop()
                if id(pf) in seen:
                    continue
                seen.add(id(pf))
                todo.extend(certificate._dependencies(pf.reason))
                if pf.reason[:1] == ["prove"]:
                    yield item.name + "." + name, pf


def run(folder):
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / "Obligations.lean"
    header = [
        "open Classical",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "set_option maxErrors 10000",
        "set_option maxHeartbeats 45000",
    ]
    rows = {}
    for i, (origin, pf) in enumerate(obligations()):
        pr = certificate.Printer(definitions=False)
        args = [f"(h{j} : {pr.expr(a.thm)})" for j, a in enumerate(pf.reason[1:])]
        goal = pr.expr(pf.thm)
        rows[len(header) + i + 1] = (
            f"theorem s{i} {' '.join(pr.params + args)} : {goal} := by grind -- {origin}"
        )

    def check(lines):
        path.write_text("\n".join(header + list(lines)) + "\n")
        return subprocess.run(
            ["elan", "run", "leanprover/lean4:v4.35.0", "lean", "-j4", str(path)],
            capture_output=True,
            text=True,
        )

    def failures(candidates):
        r = check(candidates.values())
        errors = {int(i) for i in re.findall(r"^.*?:(\d+):\d+: error", r.stdout, re.M)}
        line_to_id = dict(enumerate(candidates, len(header) + 1))
        if r.returncode and (not errors or not errors.issubset(line_to_id)):
            raise RuntimeError(r.stderr + r.stdout[:500])
        return {line_to_id[line] for line in errors}

    failed = failures(rows)
    header[-1] = "set_option maxHeartbeats 300000"
    retry = {
        i: rows[i].replace(
            ":= by grind --", ":= by first | solve_by_elim | (simp_all <;> grind) --"
        )
        for i in sorted(failed)
    }
    rows.update(retry)
    failed = failures(retry)

    (folder / "Failed.lean").write_text(
        "\n".join(header + [rows[i] for i in sorted(failed)]) + "\n"
    )
    good = [s for i, s in rows.items() if i not in failed]
    r = check(good)
    if r.returncode:
        raise RuntimeError(r.stderr + r.stdout[:500])
    print(f"{len(good)} of {len(rows)} solver steps checked. {len(failed)} unresolved.")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
