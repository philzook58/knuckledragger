"""Look for contradictions in the theory developments with Vampire.

Asserting every proved lemma together should stay satisfiable. For each module,
the lemmas it proves, the axioms and definitions they rest on, and a few
witness definitions go to Vampire's CASC portfolio as one SMT-LIB problem.
Derived lemmas are included on purpose: they are shortcuts to a contradiction,
and they would expose a kernel or tactic bug.

The export lifts lambdas to named functions, adds array extensionality, and
replaces operators Vampire does not know with uninterpreted functions. Facts
using sorts Vampire cannot read are dropped. Both only weaken the problem, so
an `unsat` still means the original facts are contradictory.

Witness definitions (indicator and step functions) give the prover terms it
cannot invent, such as the counterexample function for a wrong derivative
axiom. Defining a fresh symbol is conservative, so they add no contradiction.

Vampire 5.1.0 can report unsat for satisfiable problems under unification
with abstraction (knuckledragger#225), so the search forces `uwa=off`, and
z3 checks each unsat core again.

    python tools/consistency.py --timeout 30
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from importlib import import_module
import io
import pkgutil
import re
import subprocess
import sys
import tempfile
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

# Operators Vampire's SMT-LIB front end understands. Others become uninterpreted.
SUPPORTED_OPS = {
    getattr(smt, "Z3_OP_" + name)
    for name in """UNINTERPRETED TRUE FALSE EQ DISTINCT ITE AND OR NOT IMPLIES IFF
    XOR ANUM LE GE LT GT ADD SUB UMINUS MUL DIV IDIV MOD TO_REAL TO_INT IS_INT
    SELECT STORE DT_CONSTRUCTOR DT_ACCESSOR DT_IS""".split()
}
SUPPORTED_SORTS = {
    smt.Z3_BOOL_SORT,
    smt.Z3_INT_SORT,
    smt.Z3_REAL_SORT,
    smt.Z3_UNINTERPRETED_SORT,
}
NUMERIC = (smt.Z3_INT_SORT, smt.Z3_REAL_SORT)
# SMT-LIB names a user symbol may not reuse.
RESERVED = set(
    "to_int to_real is_int abs div mod select store and or not ite distinct".split()
)


def load(packages: list[str]) -> dict[str, kd.Proof]:
    """Import every public module under `packages` and return `lemma_db()`."""
    with redirect_stdout(io.StringIO()):  # some modules print while importing
        for name in packages:
            module = import_module(name)
            path = getattr(module, "__path__", [])
            for info in pkgutil.walk_packages(path, name + "."):
                if not info.name.rsplit(".", 1)[-1].startswith("_"):
                    import_module(info.name)
    return proofs()


def proofs() -> dict[str, kd.Proof]:
    """Like `utils.lemma_db()`, but a lemma re-exported by an `all` module
    keeps its name in the module that defines it."""
    db = utils.lemma_db()
    best = {}
    for name, pf in db.items():
        best[pf.thm.get_id()] = name
    for modname, mod in list(sys.modules.items()):
        if not modname.startswith("kdrag.") or modname.endswith(".all"):
            continue
        for attr, pf in list(getattr(mod, "__dict__", {}).items()):
            if attr.startswith("_") or not isinstance(pf, kd.Proof):
                continue
            old = best.get(pf.thm.get_id())
            if old is not None and old.rsplit(".", 1)[0].endswith(".all"):
                best[pf.thm.get_id()] = modname + "." + attr
    return {best[pf.thm.get_id()]: pf for pf in db.values()}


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


def leaves(pfs: list[kd.Proof]) -> list[kd.Proof]:
    """Axioms, definitions, schema instances, and admits that `pfs` rest on."""
    seen, out, stack = set(), [], list(pfs)
    while stack:
        p = stack.pop()
        if id(p) in seen:
            continue
        seen.add(id(p))
        ps = premises(p)
        if not ps or p.admit:
            out.append(p)
        stack.extend(ps)
    return out


def sorts_of(t: smt.ExprRef) -> set[smt.SortRef]:
    out, todo = set(), [t]
    while todo:
        e = todo.pop()
        if smt.is_quantifier(e):
            out.update(e.var_sort(i) for i in range(e.num_vars()))
            todo.append(e.body())
        elif smt.is_app(e):
            d = e.decl()
            out.update([e.sort()] + [d.domain(i) for i in range(d.arity())])
            todo.extend(e.children())
    return out


def domains(s: smt.SortRef) -> list[smt.SortRef]:
    """Index sorts of an array sort."""
    n = smt.Z3_get_array_arity(s.ctx_ref(), s.ast)
    return [s.domain_n(i) for i in range(n)]


def readable(s: smt.SortRef, seen: set | None = None) -> bool:
    """Whether Vampire can read sort `s`."""
    seen = set() if seen is None else seen
    if s in seen:
        return True
    seen.add(s)
    if s.kind() == smt.Z3_ARRAY_SORT:
        ds = domains(s)
        return len(ds) == 1 and readable(ds[0], seen) and readable(s.range(), seen)
    if s.kind() == smt.Z3_DATATYPE_SORT:
        return all(
            readable(s.constructor(i).domain(j), seen)
            for i in range(s.num_constructors())
            for j in range(s.constructor(i).arity())
        )
    return s.kind() in SUPPORTED_SORTS


def simplify_ops(e: smt.ExprRef) -> smt.ExprRef:
    """Turn constant arrays into lambdas, small powers into products, and
    unknown operators into uninterpreted functions."""
    if smt.is_quantifier(e):
        # Rebuilt without patterns, which may mention renamed symbols
        vs, body = utils.open_binder(e)
        body = simplify_ops(body)
        if e.is_lambda():
            return smt.Lambda(vs, body)
        return (smt.ForAll if e.is_forall() else smt.Exists)(vs, body)
    if not smt.is_app(e):
        return e
    args = [simplify_ops(c) for c in e.children()]
    kind = e.decl().kind()
    if kind in (smt.Z3_OP_AND, smt.Z3_OP_OR) and not args:
        return smt.BoolVal(kind == smt.Z3_OP_AND)
    if smt.is_K(e):
        x = smt.FreshConst(e.sort().domain(), prefix="k")
        return smt.Lambda([x], args[0])
    if kind == smt.Z3_OP_POWER and smt.is_rational_value(args[1]):
        n = args[1].as_fraction()
        if n.denominator == 1 and 0 < n.numerator <= 4:
            r = args[0]
            for _ in range(n.numerator - 1):
                r = r * args[0]
            return r
    if kind == smt.Z3_OP_UNINTERPRETED and e.decl().name() in RESERVED:
        d = e.decl()
        sig = [d.domain(i) for i in range(d.arity())] + [d.range()]
        return smt.Function("user_" + d.name(), *sig)(*args)
    if kind not in SUPPORTED_OPS:
        sig = [a.sort() for a in args] + [e.sort()]
        name = "op_" + re.sub(r"\W", "_", e.decl().name())
        return smt.Function(f"{name}_{abs(hash(str(sig))) % 10**6}", *sig)(*args)
    return e.decl()(*args) if args else e


def witnesses(sorts: set[smt.SortRef]) -> list[smt.BoolRef]:
    """Indicator and step functions for each numeric function sort present."""
    out = []
    for s in sorts:
        if s.kind() != smt.Z3_ARRAY_SORT or len(domains(s)) != 1:
            continue
        if s.domain().kind() not in NUMERIC:
            continue
        ran = s.range()
        if ran.kind() == smt.Z3_BOOL_SORT:
            one, zero = smt.BoolVal(True), smt.BoolVal(False)
        elif ran.kind() in NUMERIC:
            one, zero = ran.cast(1), ran.cast(0)
        else:
            continue
        x = smt.Const("x", s.domain())
        for name, cond in [("indicator0", x == 0), ("step", x > 0)]:
            w = smt.Const(f"witness_{name}_{len(out)}", s)
            out.append(smt.ForAll([x], w[x] == smt.If(cond, one, zero)))
    return out


def diagonals(decls: set[smt.FuncDeclRef]) -> list[smt.BoolRef]:
    """Cantor's diagonal class `λx. ¬R(x, x)` for each binary predicate `R`,
    when its class sort `S -> Bool` appears. Russell-style arguments need it."""
    out = []
    for d in decls:
        if (
            d.arity() == 2
            and d.domain(0) == d.domain(1)
            and d.range() == smt.BoolSort()
        ):
            x = smt.Const("x", d.domain(0))
            w = smt.Const(
                f"witness_diagonal_{len(out)}",
                smt.ArraySort(d.domain(0), smt.BoolSort()),
            )
            out.append(smt.ForAll([x], w[x] == smt.Not(d(x, x))))
    return out


def extensionality(sorts: set[smt.SortRef]) -> list[smt.BoolRef]:
    out = []
    for s in sorts:
        if s.kind() == smt.Z3_ARRAY_SORT:
            a, b = smt.Consts("ext_a ext_b", s)
            xs = [smt.Const(f"ext_x{i}", d) for i, d in enumerate(domains(s))]
            ext = smt.Implies(smt.ForAll(xs, a[tuple(xs)] == b[tuple(xs)]), a == b)
            out.append(smt.ForAll([a, b], ext))
    return out


def label(name: str) -> str:
    return re.sub(r"\W", "_", name)


class Export:
    """SMT-LIB assertions of named facts, built once and rendered per seed."""

    def __init__(self, named: dict[str, smt.BoolRef]):
        self.header, self.items, self.dropped = _export(named)

    def text(self, seeds: frozenset[str] = frozenset()) -> str:
        """Seed facts are stated as goals, `(assert-not (not A))`, which means
        the same but lets Vampire's SInE axiom selection start from their symbols."""
        body = [
            f"(assert-not (! (not {t}) :named a{i}_{label(name)}))"
            if name in seeds
            else f"(assert (! {t} :named a{i}_{label(name)}))"
            for i, (name, t) in enumerate(self.items)
        ]
        return "(set-logic ALL)\n" + self.header + "\n".join(body) + "\n(check-sat)\n"


def export(
    named: dict[str, smt.BoolRef], seeds: frozenset[str] = frozenset()
) -> tuple[str, list[str]]:
    """SMT-LIB text asserting each fact under its name, and the names dropped."""
    e = Export(named)
    return e.text(seeds), e.dropped


# Keyed by term id; each entry holds the term so its id is not reused.
_TRANSLATED: dict[int, tuple[smt.BoolRef, tuple | None]] = {}


def translate(thm: smt.BoolRef) -> tuple | None:
    """The lifted formulas for `thm`, with their sorts and uninterpreted
    declarations, or None if Vampire cannot read its sorts. Cached, since
    modules share the leaves they rest on."""
    key = thm.get_id()
    if key not in _TRANSLATED:
        try:
            # Vampire's arrays take one index
            t, defs = utils.lambda_lift(simplify_ops(utils.curry_arrays(thm)))
        except smt.Z3Exception:
            # curry_arrays does not curry functions taking multi-index arrays
            t = None
        if t is None or not all(readable(s) for s in sorts_of(t)):
            _TRANSLATED[key] = (thm, None)
        else:
            ts = defs + [t]
            sorts = set().union(*(sorts_of(u) for u in ts))
            decls = {
                d
                for u in ts
                for d in utils.decls(u)
                if d.kind() == smt.Z3_OP_UNINTERPRETED
            }
            _TRANSLATED[key] = (thm, (ts, sorts, decls))
    return _TRANSLATED[key][1]


def _export(
    named: dict[str, smt.BoolRef],
) -> tuple[str, list[tuple[str, str]], list[str]]:
    facts, dropped, sorts, decls = [], [], set(), set()
    for name, thm in named.items():
        lifted = translate(thm)
        if lifted is None:
            dropped.append(name)
            continue
        ts, ss, ds = lifted
        facts += [(name, t) for t in ts]
        sorts |= ss
        decls |= ds
    facts += [("extensionality", t) for t in extensionality(sorts)]
    facts += [("witness", t) for t in witnesses(sorts)]
    facts += [("witness", t) for t in diagonals(decls)]
    s = smt.Solver()
    for _, t in facts:
        s.add(t)
    text = s.sexpr()
    header = text[: text.find("(assert")] if "(assert" in text else text
    return header, [(name, t.sexpr()) for name, t in facts], dropped


def vampire(text: str, timeout: int, cores: int) -> tuple[str, list[str], str]:
    """Run Vampire's CASC portfolio. Returns the SZS status, the labels the
    proof used, and the output. CASC draws fresh random seeds for its
    strategies on each run; forcing one seed made results worse."""
    from vampire import vampire_path

    with tempfile.NamedTemporaryFile("w", suffix=".smt2") as f:
        f.write(text)
        f.flush()
        cmd = [
            vampire_path,
            "--input_syntax", "smtlib2",
            "--mode", "casc",
            "--cores", str(cores),
            "--forced_options", "uwa=off",
            "-t", str(timeout),
            f.name,
        ]  # fmt: skip
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 30)
    m = re.search(r"SZS status (\w+)", res.stdout)
    used = set(re.findall(r"file\('unknown','a\d+_(\w*)'\)", res.stdout))
    return (m.group(1) if m else "Error"), sorted(used), res.stdout + res.stderr


def recheck(core: list[smt.BoolRef], timeout: int) -> str:
    """Ask z3 whether the core is unsat, with witnesses for function sorts."""
    sorts = set().union(*(sorts_of(t) for t in core)) if core else set()
    s = smt.Solver()
    s.set("timeout", timeout * 1000)
    s.add(core + witnesses(sorts))
    return str(s.check())


# Leaves that come from kernel rules or premise-free z3 proofs. They cannot be
# the source of a contradiction, so they are not used as SInE seeds.
KERNEL_RULES = {
    "prove", "herbrand", "forall_elim", "unfold_defns", "obtain",
    "exists_intro", "ext", "subst", "definition",
}  # fmt: skip


def kind(pf: kd.Proof) -> str:
    if pf.admit:
        return "admit"
    r = pf.reason
    head = r if isinstance(r, str) else (r[0] if r else "")
    return head if isinstance(head, str) else type(head).__name__


def groups(db: dict[str, kd.Proof]) -> dict[str, tuple[dict, list[str]]]:
    """Per module: its lemmas and the leaves they rest on, by name, and the
    axioms, admits, and schema instances not already seeded by an earlier module."""
    names = {id(pf): name for name, pf in db.items()}
    by_module = defaultdict(list)
    for name, pf in db.items():
        by_module[name.rsplit(".", 1)[0]].append(pf)
    out, seeded = {}, set()
    for module, pfs in sorted(by_module.items()):
        facts = {names[id(p)]: p.thm for p in pfs}
        seeds = []
        for p in leaves(pfs):
            name = names.get(id(p), f"leaf_{p.thm.get_id()}")
            facts.setdefault(name, p.thm)
            if kind(p) not in KERNEL_RULES and id(p) not in seeded:
                seeded.add(id(p))
                seeds.append(name)
        out[module] = (facts, seeds)
    return out


def check(
    facts: dict[str, smt.BoolRef],
    timeout: int,
    cores: int,
    seeds: frozenset[str] = frozenset(),
    attempts: int = 1,
) -> dict:
    """Export `facts`, run Vampire up to `attempts` times with different random
    seeds, and recheck an unsat core with z3. Vampire's success on a problem
    varies a lot with the seed, so several short runs beat one long one."""
    start = time.perf_counter()
    text, dropped = export(facts, seeds)
    status, used = run(text, timeout, cores, attempts)
    core = [t for n, t in facts.items() if label(n) in used]
    z3 = recheck(core, timeout) if status == "Unsatisfiable" else ""
    elapsed = time.perf_counter() - start
    return dict(
        status=status, core=core, used=used, dropped=dropped, z3=z3, time=elapsed
    )


def run(text: str, timeout: int, cores: int, attempts: int) -> tuple[str, list[str]]:
    for _ in range(attempts):
        status, used, _ = vampire(text, timeout, cores)
        if status != "Timeout":
            break
    return status, used


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--timeout", type=int, default=5, help="seconds per Vampire run")
    ap.add_argument("--attempts", type=int, default=3, help="Vampire runs per problem")
    ap.add_argument("--cores", type=int, default=4, help="Vampire cores per run")
    ap.add_argument("--jobs", type=int, default=1, help="Vampire runs in parallel")
    ap.add_argument("--module", action="append", help="only these modules")
    args = ap.parse_args(argv)

    start = time.perf_counter()
    db = load(PACKAGES)
    todo = groups(db)
    if args.module:
        todo = {m: g for m, g in todo.items() if m in args.module}
    # One problem per module, and one per axiom seeding SInE
    problems = []
    for module, (facts, seeds) in todo.items():
        try:
            e = Export(facts)
        except smt.Z3Exception as err:  # reported as an Error below
            e = None
            print(f"Export of `{module}` failed: {err}\n")
        for seed in [None] + seeds:
            text = e.text(frozenset([seed] if seed else [])) if e else "export failed"
            problems.append((module, seed, facts, text, e.dropped if e else []))
    n_seeds = sum(len(s) for _, s in todo.values())
    print("## Consistency check\n")
    print(
        f"{len(db)} lemmas in {len(todo)} modules, {n_seeds} seeds; "
        f"{len(problems)} problems exported in {time.perf_counter() - start:.1f}s.\n"
    )

    def worker(problem):
        module, seed, _, text, _ = problem
        if text.startswith("export failed"):
            return "Error", []
        status, used = run(text, args.timeout, args.cores, args.attempts)
        print(f"{status}: {module} {seed or ''}", file=sys.stderr, flush=True)
        return status, used

    with ThreadPoolExecutor(args.jobs) as pool:  # Vampire runs as a subprocess
        results = list(pool.map(worker, problems))

    tally = Counter(status for status, _ in results)
    print("Vampire: " + ", ".join(f"{n} {s}" for s, n in tally.most_common()) + "\n")
    errors = [(p[0], p[1]) for p, (s, _) in zip(problems, results) if s == "Error"]
    if errors:
        print(
            "Export or parse errors: "
            + ", ".join(f"`{m}` ({s})" for m, s in errors)
            + "\n"
        )
    bad = 0
    for (module, seed, facts, _, dropped), (status, used) in zip(problems, results):
        if status != "Unsatisfiable":
            continue
        bad += 1
        core = [t for n, t in facts.items() if label(n) in used]
        print(
            f"### Contradiction in `{module}`"
            + (f" seeded by `{seed}`" if seed else "")
        )
        print(f"\nz3 recheck of the core: {recheck(core, 30)}\n")
        print("\n".join(f"- `{name}`" for name in used) + "\n")
    print(f"Total {time.perf_counter() - start:.1f}s.")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
