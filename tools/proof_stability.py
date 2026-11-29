"""Measure Z3 checks in fresh Knuckledragger imports under reproducible variations."""

import argparse
from collections import defaultdict
from collections.abc import Iterator
from hashlib import sha256
import importlib
import importlib.util
import json
import os
from pathlib import Path
import random
import re
from statistics import median
import subprocess
import sys
from time import perf_counter
import traceback
from unittest.mock import patch


# Seed-only and order-only runs make it easier to reproduce a combined failure.
VARIATIONS = (
    (0, None),
    (1, None),
    (7, None),
    (11, None),
    (0, 1),
    (0, 7),
    (0, 11),
    (1, 1),
    (7, 7),
    (11, 11),
)
FRESH_NAME = re.compile(r"([\w.]+)!\d+\b")


def run_name(seed, order_seed):
    return f"seed-{seed}-order-{'sorted' if order_seed is None else order_seed}"


def package_root():
    return Path(importlib.util.find_spec("kdrag").origin).parent


def import_order(order_seed):
    root = package_root()
    modules = []
    # Discover files without executing package initializers and fixing their order.
    for package in ("theories", "contrib/analysis"):
        for path in (root / package).rglob("*.py"):
            parts = path.relative_to(root).with_suffix("").parts
            if not any(part.startswith("_") for part in parts):
                modules.append(".".join(("kdrag", *parts)))
    # Arb uses optional python-flint and has no import-time Z3 proofs.
    modules = sorted(name for name in modules if name != "kdrag.theories.real.arb")
    if order_seed is not None:
        random.Random(order_seed).shuffle(modules)
    return modules + ["kdrag.all"]


def fingerprint(formula):
    # Number fresh symbols by first occurrence, preserving which ones are equal.
    names = {}
    normalized = FRESH_NAME.sub(
        lambda m: f"{m[1]}!{names.setdefault(m[0], len(names))}", formula
    )
    return sha256(normalized.encode()).hexdigest()


def measure(seed, order_seed, output):
    import z3

    z3.set_param("smt.random_seed", seed)
    z3.set_param("sat.random_seed", seed)
    order = import_order(order_seed)
    root = package_root()
    label = run_name(seed, order_seed)
    checks = []
    check = z3.Solver.check

    def resource_count(solver):
        stats = solver.statistics()
        return (
            stats.get_key_value("rlimit count") if "rlimit count" in stats.keys() else 0
        )

    def timed_check(solver, *assumptions):
        if len(assumptions) == 1 and isinstance(
            assumptions[0], (list, tuple, set, z3.AstVector, Iterator)
        ):
            assumptions = tuple(assumptions[0])
        caller = sys._getframe(1)
        frame = caller
        stack = []
        proof = None
        location = None
        while frame is not None:
            module = frame.f_globals.get("__name__", "")
            if module.startswith("kdrag."):
                name = frame.f_code.co_qualname
                stack.append(f"{module}:{frame.f_lineno}:{name}")
                if location is None and module.startswith(
                    ("kdrag.theories.", "kdrag.contrib.")
                ):
                    filename = Path(frame.f_code.co_filename)
                    if filename.is_relative_to(root):
                        relpath = filename.relative_to(root)
                        location = f"src/kdrag/{relpath.as_posix()}#L{frame.f_lineno}"
                if (
                    proof is None
                    and module == "kdrag.tactics"
                    and name == "Theorem.<locals>.res"
                ):
                    func = frame.f_locals["f"]
                    filename = Path(func.__code__.co_filename)
                    if filename.is_relative_to(root):
                        relpath = filename.relative_to(root)
                        proof = {
                            "name": f"{func.__module__}.{func.__qualname__}",
                            "location": f"src/kdrag/{relpath.as_posix()}#L{func.__code__.co_firstlineno}",
                        }
            elif stack:
                # Imports above the current module depend on the chosen order.
                break
            frame = frame.f_back
        resources = resource_count(solver)
        start = perf_counter()
        result = check(solver, *assumptions)
        elapsed = perf_counter() - start
        resources = resource_count(solver) - resources
        if (
            caller.f_globals.get("__name__") == "kdrag.kernel"
            and "thm" in caller.f_locals
        ):
            formula = caller.f_locals["thm"].sexpr()
        else:
            bool_sort = z3.BoolSort(solver.ctx)
            formula = "\n".join(
                t.sexpr()
                for t in (*solver.assertions(), *map(bool_sort.cast, assumptions))
            )
        row = {
            "site": stack,
            "location": location,
            "proof": proof,
            "goal_hash": fingerprint(formula),
            "goal": " ".join(formula.split())[:240],
            "seconds": elapsed,
            "resources": resources,
            "result": str(result),
        }
        if result == z3.unknown:
            row["reason_unknown"] = solver.reason_unknown()
            path = output / f"{label}-check-{len(checks) + 1}.smt2"
            options = f"(set-option :smt.random_seed {seed})\n(set-option :sat.random_seed {seed})\n"
            if caller.f_globals.get("__name__") == "kdrag.kernel":
                options += f"(set-option :timeout {caller.f_locals['timeout']})\n"
            bool_sort = z3.BoolSort(solver.ctx)
            symbols = " ".join(bool_sort.cast(term).sexpr() for term in assumptions)
            query = (
                f"(check-sat-assuming ({symbols}))" if assumptions else "(check-sat)"
            )
            path.write_text(
                options + solver.sexpr() + "\n" + query + "\n", encoding="utf-8"
            )
            row["smt2"] = path.name
        checks.append(row)
        return result

    failure = None
    start = perf_counter()
    with patch.object(z3.Solver, "check", timed_check):
        for module in order:
            try:
                importlib.import_module(module)
            except Exception:
                failure = {"module": module, "traceback": traceback.format_exc()}
                print(failure["traceback"], file=sys.stderr)
                break
    (output / f"{label}.json").write_text(
        json.dumps(
            {
                "seed": seed,
                "order_seed": order_seed,
                "z3": z3.get_full_version(),
                "import_order": order,
                "seconds": perf_counter() - start,
                "failure": failure,
                "checks": checks,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    if not checks:
        print(f"{label} made no Z3 checks", file=sys.stderr)
    return int(failure is not None or not checks)


def source_link(label, location):
    repo = os.getenv("GITHUB_REPOSITORY")
    revision = os.getenv("PROOF_REVISION")
    if repo and revision and location:
        return f"[`{label}`](https://github.com/{repo}/blob/{revision}/{location})"
    return f"`{label}`"


def describe_outlier(row):
    _, site, fastest, slowest = row
    a, fast_run, first = fastest
    b, slow_run, last = slowest
    where = next(
        (s for s in site if s.startswith(("kdrag.theories.", "kdrag.contrib."))),
        site[0] if site else "unknown",
    )
    link = source_link(where, last.get("location"))
    return (
        f"- {link}: `{fast_run}` {a * 1000:.1f} ms ({first['resources']:,} Z3 resources)"
        f" → `{slow_run}` {b * 1000:.1f} ms ({last['resources']:,} Z3 resources)"
    )


def report(runs, output):
    groups = defaultdict(lambda: defaultdict(list))
    for label, run in runs.items():
        for row in run["checks"]:
            groups[tuple(row["site"]), row["goal_hash"]][label].append(row)

    compared = 0
    outliers = []
    for (site, _), samples in groups.items():
        # A site can issue several identical goals with different premises.
        # Only compare keys that identify a single check in every successful run.
        if len(samples) != len(runs) or any(
            len(rows) != 1 for rows in samples.values()
        ):
            continue
        compared += 1
        timings = sorted(
            ((rows[0]["seconds"], label, rows[0]) for label, rows in samples.items()),
            key=lambda entry: entry[:2],
        )
        fastest, slowest = timings[0], timings[-1]
        if slowest[0] - fastest[0] >= 0.1 and slowest[0] >= 2 * median(
            t[0] for t in timings
        ):
            outliers.append((slowest[0] - fastest[0], site, fastest, slowest))

    lines = [
        "## Proof stability",
        "",
        f"Compared {compared} checks across {len(runs)} successful runs.",
        f"Skipped {len(groups) - compared} unmatched or ambiguous check keys.",
        f"Timing outliers: {len(outliers)} (spread of at least 100 ms and maximum "
        "at least 2× the median). Timing outliers are advisory.",
    ]
    outliers.sort(key=lambda row: row[0], reverse=True)
    for row in outliers:
        lines.extend(
            ["", describe_outlier(row), f"  Goal excerpt: {row[-1][-1]['goal']}"]
        )
    text = "\n".join(lines) + "\n"
    print(text)
    with (output / "summary.md").open("a", encoding="utf-8") as stream:
        stream.write(text)
    return [describe_outlier(row) for row in outliers[:3]]


def compare(output):
    runs = {}
    failures = []
    for seed, order_seed in VARIATIONS:
        label = run_name(seed, order_seed)
        args = [sys.executable, __file__, "--output", str(output), "--seed", str(seed)]
        if order_seed is not None:
            args += ["--order-seed", str(order_seed)]
        print(f"Running {label}", flush=True)
        path = output / f"{label}.json"
        path.unlink(missing_ok=True)
        result = subprocess.run(args, env={**os.environ, "PYTHONHASHSEED": "0"})
        run = json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
        if result.returncode:
            error = run.get("failure") or {}
            module = error.get("module")
            unknown = next(
                (
                    row
                    for row in reversed(run.get("checks", []))
                    if row["result"] == "unknown"
                ),
                None,
            )
            detail = (
                f"- `{label}` failed importing `{module}`."
                if module
                else f"- `{label}` did not complete."
            )
            if unknown:
                check = source_link(
                    unknown["proof"]["name"]
                    if unknown.get("proof")
                    else module or "solver check",
                    unknown.get("location"),
                )
                detail += (
                    f" Last unknown check: {check} ({unknown['reason_unknown']}, "
                    f"{unknown['seconds'] * 1000:.0f} ms)."
                )
            failures.append((label, detail))
        else:
            runs[label] = run
    (output / "summary.md").write_text(
        f"Successful runs: {len(runs)}/{len(VARIATIONS)}.\n\n"
        + ("\n".join(detail for _, detail in failures) + "\n\n" if failures else ""),
        encoding="utf-8",
    )
    outliers = report(runs, output) if len(runs) >= 2 else []
    comment = []
    if failures:
        comment += [
            "**Failed stability runs**",
            "",
            *(detail for _, detail in failures),
        ]
        print(
            f"Failed runs: {', '.join(label for label, _ in failures)}", file=sys.stderr
        )
    if outliers:
        comment += ["", "**Timing outliers observed on this head**", "", *outliers]
    (output / "comment.md").write_text(
        "\n".join(comment).strip() + "\n", encoding="utf-8"
    )
    return int(bool(failures))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("proof-stability"))
    parser.add_argument("--seed", type=int, help="Run just this Z3 seed")
    parser.add_argument(
        "--order-seed", type=int, help="Shuffle module imports with this seed"
    )
    args = parser.parse_args()
    if args.order_seed is not None and args.seed is None:
        parser.error("--order-seed requires --seed")
    args.output.mkdir(parents=True, exist_ok=True)
    if args.seed is not None:
        return measure(args.seed, args.order_seed, args.output)
    return compare(args.output)


if __name__ == "__main__":
    sys.exit(main())
