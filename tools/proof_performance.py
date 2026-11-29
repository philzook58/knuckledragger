"""Compare library imports and proof costs on the same runner."""

import argparse
from collections import defaultdict
from importlib import import_module
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter

if __package__:
    from .proof_stability import import_order, source_link
else:
    from proof_stability import import_order, source_link


def plain_import(output):
    import z3

    z3.set_param("smt.random_seed", 0)
    z3.set_param("sat.random_seed", 0)
    order = import_order(None)
    start = perf_counter()
    for module in order:
        import_module(module)
    output.write_text(
        json.dumps({"seconds": perf_counter() - start, "modules": len(order)})
    )


def collect(output, base_python, head_python):
    samples = {"base": [], "head": []}
    env = dict(os.environ, PYTHONHASHSEED="0")
    pythons = {"base": base_python, "head": head_python}
    for trial in range(3):
        order = ("base", "head") if trial % 2 == 0 else ("head", "base")
        for side in order:
            folder = output / side / str(trial)
            folder.mkdir(parents=True, exist_ok=True)
            python = str(pythons[side])
            print(f"Measuring {side}, pair {trial + 1}", flush=True)
            subprocess.run(
                [python, __file__, "--plain", str(folder / "plain.json")],
                env=env,
                check=True,
            )
            subprocess.run(
                [
                    python,
                    str(Path(__file__).with_name("proof_stability.py")),
                    "--seed",
                    "0",
                    "--output",
                    str(folder),
                ],
                env=env,
                check=True,
            )
            plain = json.loads((folder / "plain.json").read_text())
            traced = json.loads((folder / "seed-0-order-sorted.json").read_text())
            samples[side].append({"plain": plain, "traced": traced})
    return samples


def proof_costs(samples):
    totals = defaultdict(list)
    locations = {}
    for sample in samples:
        costs = defaultdict(float)
        for row in sample["traced"]["checks"]:
            if proof := row.get("proof"):
                name = proof["name"]
                costs[name] += row["seconds"]
                locations[name] = proof["location"]
        for name, seconds in costs.items():
            totals[name].append(seconds)
    return {
        name: (median(values), locations[name])
        for name, values in totals.items()
        if len(values) == len(samples)
    }


def render(samples):
    base, head = samples["base"], samples["head"]
    metrics = []
    for title, get in (
        ("Import wall time", lambda s: s["plain"]["seconds"]),
        (
            "Time in Z3 checks",
            lambda s: sum(row["seconds"] for row in s["traced"]["checks"]),
        ),
    ):
        before = median(get(s) for s in base)
        after = median(get(s) for s in head)
        delta = median(get(h) - get(b) for b, h in zip(base, head))
        metrics.append((title, before, after, delta))
    table = [
        "| Metric | Base | Head | Paired change |",
        "| --- | ---: | ---: | ---: |",
        *(
            f"| {title} | {before:.3f} s | {after:.3f} s | {delta * 1000:+.0f} ms |"
            for title, before, after, delta in metrics
        ),
    ]
    before_cost = proof_costs(base)
    after_cost = proof_costs(head)
    expensive = sorted(after_cost, key=lambda name: after_cost[name][0], reverse=True)[
        :5
    ]
    regressions = sorted(
        (
            (seconds - before_cost[name][0], name)
            for name, (seconds, _) in after_cost.items()
            if name in before_cost
        ),
        reverse=True,
    )
    slower = [
        (delta, name)
        for delta, name in regressions
        if delta >= 0.1 and delta >= 0.25 * before_cost[name][0]
    ][:3]
    regressed = [
        f"- {source_link(name, after_cost[name][1])}: {before_cost[name][0] * 1000:.0f}"
        f" → {after_cost[name][0] * 1000:.0f} ms of Z3 time"
        for _, name in slower
    ]
    material = any(
        abs(delta) >= 0.1 and abs(delta) >= 0.05 * before
        for _, before, _, delta in metrics
    )
    summary = [
        "## Import performance",
        "",
        f"Three fresh-process pairs on the same runner. Import requests: "
        f"{base[0]['plain']['modules']} → {head[0]['plain']['modules']}.",
        "",
        *table,
        "",
        "**Most expensive theorem bodies on head**",
        "",
        *(
            f"- {source_link(name, after_cost[name][1])}: {after_cost[name][0] * 1000:.0f} ms of Z3 time"
            for name in expensive
        ),
    ]
    if regressed:
        summary += ["", "**Largest theorem regressions**", "", *regressed]
    comment = []
    if material or regressed:
        comment = ["**Import performance**", "", *table]
        if regressed:
            comment += ["", "**Largest theorem regressions**", "", *regressed]
        elif not expensive:
            comment += ["", "No named theorem timings were available."]
        elif (
            regressions
            and regressions[0][0] > 0
            and any(delta > 0.1 for *_, delta in metrics)
        ):
            delta, name = regressions[0]
            comment += [
                "",
                f"Largest increase in a named theorem: "
                f"{source_link(name, after_cost[name][1])} ({delta * 1000:+.0f} ms).",
            ]
    return "\n".join(summary) + "\n", "\n".join(comment)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plain", type=Path)
    parser.add_argument("--output", type=Path, default=Path("proof-performance"))
    parser.add_argument("--base-python", type=Path)
    parser.add_argument("--head-python", type=Path)
    args = parser.parse_args()
    if args.plain is not None:
        plain_import(args.plain)
        return 0
    if args.base_python is None or args.head_python is None:
        parser.error("both --base-python and --head-python are required")
    args.output.mkdir(parents=True, exist_ok=True)
    try:
        samples = collect(args.output, args.base_python, args.head_python)
    except subprocess.CalledProcessError:
        (args.output / "summary.md").write_text(
            "Base/head import comparison did not complete.\n"
        )
        return 1
    summary, comment = render(samples)
    (args.output / "summary.md").write_text(summary, encoding="utf-8")
    (args.output / "comment.md").write_text(comment, encoding="utf-8")
    print(summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
