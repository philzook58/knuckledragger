"""Export Knuckledragger proofs as independently checkable Lean source.

Generation does not run Lean. Review the statement and check the source before
trusting it. See README.md for challenge/solution comparison and limitations.
"""

import json
from pathlib import Path
import re
from textwrap import indent
from typing import Literal, Mapping

import z3 as z

from kdrag import kernel, smt
from ._printer import Printer, apply

Proofs = Mapping[str, kernel.Proof]
Mode = Literal["auto", "direct", "steps"]

_HERB = """private theorem kdHerb {α : Type} [Nonempty α] {P : α → Prop}
    (h : P (Classical.epsilon fun x => ¬ P x)) : ∀ x, P x :=
  fun x => Classical.byContradiction fun hn =>
    Classical.epsilon_spec (show ∃ x, ¬ P x from ⟨x, hn⟩) h

"""

_RULES = {
    "prove",
    "trans",
    "modus",
    "compose",
    "andI",
    "instan",
    "forall_elim",
    "exists_intro",
    "obtain",
    "herbrand",
    "skolemize",
    "rename",
    "trigger",
    "unfold_defns",
    "subst",
    "cong_binder",
    "ext",
    "weaken",
}


def _dependencies(items):
    for item in items:
        if isinstance(item, kernel.Proof):
            yield item
        elif isinstance(item, kernel.Unfolding):
            yield item.ax
        elif isinstance(item, (list, tuple)):
            yield from _dependencies(item)


def _steps(root, refs):
    """Postorder by object identity. The same formula can have different proofs."""
    seen, active = set(), set()

    def visit(p):
        key = id(p)
        if key in seen:
            return
        if key in active:
            raise ValueError("Cyclic proof graph")
        if p.admit or p.fvs:
            raise ValueError(f"Admitted or open proof: {p.thm}")
        if key in refs:
            return
        active.add(key)
        if p.reason == "definition":
            rule = "definition"
        elif (
            isinstance(p.reason, list)
            and p.reason
            and isinstance(p.reason[0], str)
            and p.reason[0] in _RULES
        ):
            rule = p.reason[0]
            for dep in _dependencies(p.reason[1:]):
                yield from visit(dep)
        else:
            raise ValueError(f"Unlisted axiom or unsupported proof rule: {p.thm}")
        active.remove(key)
        seen.add(key)
        yield p, rule

    yield from visit(root)


def _witnesses(pr, steps):
    for p, rule in steps:
        if rule not in ("obtain", "herbrand", "skolemize"):
            continue
        if rule == "skolemize":
            _, ds, source = p.reason
            q = source.thm.body()
        else:
            ds = [c.decl() for c in p.reason[1]]
            q = p.thm.arg(1 if rule == "herbrand" else 0)
        if len(ds) != q.num_vars():
            raise ValueError("Wrong number of witnesses")
        for i, d in enumerate(ds):
            if d in pr.names or d in kernel.defns:
                raise ValueError(f"Witness escapes into the statement: {d.name()}")
            if d in pr.choices:
                old, group, j = pr.choices[d]
                if (
                    i != j
                    or not old.eq(q)
                    or not all(a.eq(b) for a, b in zip(group, ds, strict=True))
                ):
                    raise ValueError(f"Conflicting witness: {d.name()}")
            pr.choices[d] = q, ds, i


def _tactic(pr, p, rule, refs):
    args = p.reason[1:]

    def ref(proof):
        return refs[id(proof)]

    if rule in ("definition", "unfold_defns"):
        return "intros; rfl"
    if rule == "modus":
        ab, a = args
        op = ".mp" if z.is_eq(ab.thm) else ""
        return f"exact {ref(ab)}{op} {ref(a)}"
    if rule == "trans":
        op = "Iff" if z.is_bool(p.thm.arg(0)) else "Eq"
        return f"exact {op}.trans {ref(args[0])} {ref(args[1])}"
    if rule == "compose":
        return f"exact fun h => {ref(args[1])} ({ref(args[0])} h)"
    if rule in ("rename", "trigger", "weaken"):
        return f"exact {ref(args[0])}"
    if rule in ("instan", "forall_elim", "exists_intro"):
        ts = [pr.expr(t) for t in args[-1]]
        if rule == "instan":
            return "exact " + apply(ref(args[0]), ts)
        if rule == "forall_elim":
            return "exact fun h => " + apply("h", ts)
        return "exact fun h => ⟨" + ", ".join([*ts, "h"]) + "⟩"
    if rule == "herbrand":
        return "intro h; " + "apply kdHerb; " * len(args[0]) + "exact h"
    if rule in ("obtain", "skolemize"):
        term = "h"
        if rule == "skolemize":
            term = apply(ref(args[1]), [f"a{i}" for i in range(p.thm.num_vars())])
        for _ in args[0]:
            term = f"(Classical.epsilon_spec {term})"
        names = (
            "h"
            if rule == "obtain"
            else " ".join(f"a{i}" for i in range(p.thm.num_vars()))
        )
        return f"exact fun {names} => {term}"
    if (
        rule == "prove"
        and z.is_quantifier(p.thm)
        and z.is_quantifier(p.thm.body())
        and p.thm.body().is_exists()
    ):
        return "first | grind | simp"
    return "grind"


def _theorem(name, root, assumptions, mode):
    pr = Printer()
    refs = {id(p): "h_" + key for key, p in assumptions.items()}
    steps = list(_steps(root, refs))
    # Freeze the public signature BEFORE seeing any proof-only declarations.
    hyps = [pr.expr(p.thm) for p in assumptions.values()]
    goal = pr.expr(root.thm)
    params = "".join(f"\n    {param}" for param in pr.params)
    lets = "".join(f"    let {k} : {v}\n" for k, v in pr.lets.items())
    statement = f"theorem «{name}»{params} :\n{lets}    " + " →\n    ".join(
        [*hyps, goal]
    )
    intros = [*pr.lets, *("h_" + k for k in assumptions)]
    intro = "intro " + " ".join(intros) + "\n" if intros else ""
    pr.local = True
    pr.lets.clear()
    _witnesses(pr, steps)
    if mode == "direct" or not steps:
        return statement, intro + "grind", pr.real

    lines = []
    for i, (p, rule) in enumerate(steps):
        expr = pr.expr(p.thm)
        tactic = _tactic(pr, p, rule, refs)
        refs[id(p)] = f"step{i}"
        if p is root:
            lines.append(tactic)
        else:
            lines.append(f"have step{i} : {expr} := by {tactic}")
    local = [f"let {k} : {v}" for k, v in pr.lets.items()]
    proof = "\n".join([*local, *lines])
    if mode == "auto" and (len(lines) > 1 or local):
        proof = "first\n| grind\n| " + indent(proof, "  ").lstrip()
    return statement, intro + proof, pr.real


def _render(theorems, assumptions, mode):
    if smt.solver != smt.Z3SOLVER:
        raise NotImplementedError("Lean certificates require the Z3 AST backend")
    if mode not in ("direct", "steps", "auto") or not theorems:
        raise ValueError("Expected nonempty theorems and auto, direct or steps mode")
    for name, p in [*theorems.items(), *assumptions.items()]:
        if not re.fullmatch("[A-Za-z][A-Za-z0-9_']*", name) or name == "kdHerb":
            raise ValueError(f"Invalid certificate name: {name!r}")
        if not isinstance(p, kernel.Proof) or p.admit or p.fvs:
            raise ValueError(f"Expected a closed, non-admitted proof for {name}")
    entries = [_theorem(n, p, assumptions, mode) for n, p in theorems.items()]
    real = any(r for _, _, r in entries)
    header = "import Mathlib.Basic.Real.Basic\n\n" if real else ""
    header += "open Classical\nset_option autoImplicit false\nset_option linter.unusedVariables false\n\n"
    header += "namespace KDrag\n\n"
    helper = _HERB if any("apply kdHerb" in body for _, body, _ in entries) else ""
    challenge = header + "\n\n".join(s + " := by sorry" for s, _, _ in entries) + "\n"
    solution = (
        header
        + helper
        + "\n\n".join(s + " := by\n" + indent(body, "  ") for s, body, _ in entries)
        + "\n"
    )
    return challenge + "\nend KDrag\n", solution + "\nend KDrag\n", real


def lean(
    theorems: Proofs, *, assumptions: Proofs | None = None, mode: Mode = "auto"
) -> str:
    """Return Lean source. 'direct' tries grind alone, 'steps' replays the DAG,
    and 'auto' tries grind first with the DAG as fallback. All are unchecked.
    """
    return _render(theorems, assumptions or {}, mode)[1]


def project(
    directory: str | Path,
    theorems: Proofs,
    *,
    assumptions: Proofs | None = None,
    mode: Mode = "auto",
) -> Path:
    """Write a fresh Lake project. Freeze Challenge.lean before repairing Solution.lean."""
    challenge, solution, real = _render(theorems, assumptions or {}, mode)
    return _write_project(
        directory, ["KDrag." + n for n in theorems], challenge, solution, real
    )


def _write_project(directory, names, challenge, solution, real=False):
    dest = Path(directory)
    dest.mkdir(parents=True, exist_ok=False)
    lake = """name = "certificate"
defaultTargets = ["Solution"]

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
"""
    if real:
        lake += '\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.35.0"\n'
    config = dict(
        challenge_module="Challenge",
        solution_module="Solution",
        theorem_names=names,
        permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
    )
    for file, text in {
        "lean-toolchain": "leanprover/lean4:v4.35.0\n",
        "lakefile.toml": lake,
        "Challenge.lean": challenge,
        "Solution.lean": solution,
        "comparator.json": json.dumps(config, indent=2) + "\n",
    }.items():
        (dest / file).write_text(text, encoding="utf-8")
    return dest
