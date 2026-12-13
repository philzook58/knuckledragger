"""Look for contradictions among the axioms the theory developments rest on.

Every `Proof` records its premises in `reason`, so walking `reason` from the
lemma database reaches the leaves the developments depend on. A contradiction
can only come from leaves that are not kernel rules: axioms, admits,
definitions, and axiom schemas. Those are checked in groups:

- symbol components: leaves are linked when they share an uninterpreted
  symbol. A minimal inconsistent set is symbol-connected, so each component can
  be checked on its own.
- SInE neighborhoods: for each axiom or admit, the leaves and lemmas that the
  SInE trigger relation (Hoder & Voronkov 2011) reaches from its symbols, as in
  Schulz, Sutcliffe, Urban & Pease, "Detecting Inconsistencies in Large
  First-Order Knowledge Bases" (CADE 2017). Derived lemmas are included as
  shortcuts for the solver; they add no new content.

Each group goes to z3 under increasing rlimits. `unsat` is an inconsistency
(its unsat core is printed), `sat` shows the group consistent, and `unknown`
shows nothing.

    python tools/consistency.py --rlimit 2000000 --rlimit 20000000
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from contextlib import redirect_stdout
import multiprocessing
from dataclasses import dataclass, field
from importlib import import_module
import io
import pkgutil
import sys
import time

import kdrag as kd
import kdrag.smt as smt
import kdrag.utils as utils

PACKAGES = [
    "kdrag.int",
    "kdrag.real",
    "kdrag.zf",
    "kdrag.contrib.analysis",
    "kdrag.contrib.zf",
    "kdrag.contrib.junk_drawer.theories",
]
# Leaf reasons of kernel rules. Their conclusions follow from their arguments
# (or introduce fresh symbols), so they cannot create a contradiction.
KERNEL_RULES = {
    "prove",
    "herbrand",
    "forall_elim",
    "unfold_defns",
    "obtain",
    "exists_intro",
    "ext",
    "subst",
}


def load(packages: list[str]) -> dict[str, kd.Proof]:
    """Import every public module under `packages` and return `lemma_db()`."""
    with redirect_stdout(io.StringIO()):  # some modules print while importing
        for name in packages:
            module = import_module(name)
            path = getattr(module, "__path__", [])
            for info in pkgutil.walk_packages(path, name + "."):
                if not info.name.rsplit(".", 1)[-1].startswith("_"):
                    import_module(info.name)
    return utils.lemma_db()


def premises(pf: kd.Proof) -> list[kd.Proof]:
    out = []

    def worker(x):
        if isinstance(x, kd.Proof):
            out.append(x)
        elif isinstance(x, (list, tuple)):
            for y in x:
                worker(y)

    worker(pf.reason)
    return out


def kind(pf: kd.Proof) -> str:
    if pf.admit:
        return "admit"
    r = pf.reason
    head = r if isinstance(r, str) else (r[0] if r else "")
    return head if isinstance(head, str) else type(head).__name__


@dataclass
class Fact:
    name: str
    kind: str
    pf: kd.Proof
    syms: frozenset[str] = field(default_factory=frozenset)

    @property
    def risky(self) -> bool:
        return self.kind not in KERNEL_RULES


def uninterpreted(thm: smt.BoolRef) -> frozenset[str]:
    return frozenset(
        str(d.name()) for d in utils.decls(thm) if d.kind() == smt.Z3_OP_UNINTERPRETED
    )


def short(thm: smt.BoolRef, width: int = 80) -> str:
    text = " ".join(str(thm).split())
    return text if len(text) <= width else text[: width - 1] + "…"


def leaves(db: dict[str, kd.Proof]) -> tuple[list[Fact], list[Fact]]:
    """Risky leaves reachable from `db`, and the database lemmas, as `Fact`s."""
    names = {id(pf): name for name, pf in db.items()}
    seen: set[int] = set()
    found: dict[int, Fact] = {}
    for pf in db.values():
        stack = [pf]
        while stack:
            p = stack.pop()
            if id(p) in seen:
                continue
            seen.add(id(p))
            ps = premises(p)
            if not ps or p.admit:
                k = kind(p)
                name = names.get(id(p)) or f"{k}: {short(p.thm)}"
                found[id(p)] = Fact(name, k, p, uninterpreted(p.thm))
            stack.extend(ps)
    risky = [f for f in found.values() if f.risky]
    lemmas = [
        Fact(n, "lemma", pf, uninterpreted(pf.thm))
        for n, pf in db.items()
        if id(pf) not in found
    ]
    return risky, lemmas


def components(facts: list[Fact]) -> list[list[Fact]]:
    """Group facts that are linked through shared uninterpreted symbols."""
    parent = list(range(len(facts)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    owner: dict[str, int] = {}
    for i, f in enumerate(facts):
        for s in f.syms:
            j = owner.setdefault(s, i)
            parent[find(i)] = find(j)
    groups = defaultdict(list)
    for i, f in enumerate(facts):
        groups[find(i)].append(f)
    return sorted(groups.values(), key=len)


def sine(seed: Fact, pool: list[Fact], depth: int, cap: int) -> list[Fact]:
    """SInE selection (tolerance 1) of `pool` from the symbols of `seed`."""
    count = Counter(s for f in pool for s in f.syms)
    triggers = defaultdict(list)
    for f in pool:
        if f.syms:
            rarest = min(count[s] for s in f.syms)
            for s in f.syms:
                if count[s] == rarest:
                    triggers[s].append(f)
    chosen = {id(seed): seed}
    frontier = set(seed.syms)
    for _ in range(depth):
        new = set()
        for s in frontier:
            for f in triggers[s]:
                if id(f) not in chosen and len(chosen) < cap:
                    chosen[id(f)] = f
                    new |= f.syms
        frontier = new - frontier
    return list(chosen.values())


def check(facts: list[Fact], rlimit: int, timeout: int) -> tuple[str, list[str], float]:
    s = smt.Solver()
    s.set("rlimit", rlimit)
    s.set("timeout", timeout)
    labels = {}
    for i, f in enumerate(facts):
        b = smt.Bool(f"fact_{i}")
        labels[str(b)] = f.name
        s.assert_and_track(f.pf.thm, b)
    start = time.perf_counter()
    res = s.check()
    elapsed = time.perf_counter() - start
    core = [labels[str(b)] for b in s.unsat_core()] if res == smt.unsat else []
    return str(res), core, elapsed


_GROUPS: list[list[Fact]] = []
_TIERS: list[int] = []
_TIMEOUT = 0


def _check_group(i: int) -> tuple[str, list[str], int, float]:
    """Check group `i` under each rlimit tier until the result is not unknown."""
    for rlimit in _TIERS:
        res, core, elapsed = check(_GROUPS[i], rlimit, _TIMEOUT)
        if res != "unknown":
            break
    return res, core, rlimit, elapsed


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument(
        "--rlimit",
        type=int,
        action="append",
        help="rlimit tiers, retried in order on unknown",
    )
    ap.add_argument(
        "--timeout",
        type=int,
        default=60_000,
        help="ms per check, a backstop for the rlimit",
    )
    ap.add_argument("--jobs", type=int, default=1, help="groups checked in parallel")
    ap.add_argument("--depth", type=int, default=3, help="SInE depth")
    ap.add_argument(
        "--cap", type=int, default=150, help="most facts in a SInE neighborhood"
    )
    args = ap.parse_args(argv)
    tiers = args.rlimit or [2_000_000, 20_000_000]

    start = time.perf_counter()
    db = load(PACKAGES)
    risky, lemmas = leaves(db)
    print("## Consistency check\n")
    print(f"Loaded {len(db)} lemmas in {time.perf_counter() - start:.1f}s.")
    print(
        "Risky leaves: "
        + ", ".join(f"{n} {k}" for k, n in Counter(f.kind for f in risky).most_common())
        + "\n"
    )

    # Components of definitions alone are conservative extensions; skip them.
    candidates = [
        (f"component of {len(c)}", c)
        for c in components(risky)
        if any(f.kind != "definition" for f in c)
    ]
    seeds = [f for f in risky if f.kind != "definition"]
    candidates += [
        (f"SInE around `{f.name}`", sine(f, risky + lemmas, args.depth, args.cap))
        for f in seeds
    ]
    groups, seen = [], set()
    for label, facts in candidates:
        key = frozenset(id(f) for f in facts)
        if key not in seen:
            seen.add(key)
            groups.append((label, facts))

    global _GROUPS, _TIERS, _TIMEOUT
    _GROUPS, _TIERS, _TIMEOUT = [g for _, g in groups], tiers, args.timeout
    if args.jobs > 1:
        # Forked workers inherit the loaded modules and z3 terms.
        with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
            results = pool.map(_check_group, range(len(groups)), chunksize=1)
    else:
        results = [_check_group(i) for i in range(len(groups))]
    tally = Counter()
    bad = []
    rows = []
    for (label, facts), (res, core, rlimit, elapsed) in zip(groups, results):
        tally[res] += 1
        rows.append((label, len(facts), res, rlimit, elapsed))
        if res == "unsat":
            bad.append((label, core))
    print(
        f"Checked {len(groups)} groups: "
        + ", ".join(f"{n} {r}" for r, n in tally.most_common())
        + "\n"
    )
    print("| group | facts | result | rlimit | time (s) |\n|---|---|---|---|---|")
    for label, n, res, rlimit, elapsed in rows:
        print(f"| {label} | {n} | {res} | {rlimit} | {elapsed:.2f} |")
    for label, core in bad:
        print(f"\n### Inconsistent: {label}\n")
        for name in core:
            print(f"- `{name}`")
    print(f"\nTotal {time.perf_counter() - start:.1f}s.")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
