"""Print kdrag's theorem statements in Lean, and check them against the proofs in `lean/`.

    python tools/lean_statements.py

`lean/README.md` says how the pieces fit. Nothing here is part of the package.
"""

import importlib
import re
import subprocess
import sys
from pathlib import Path

import z3

import kdrag as kd
import kdrag.smt as smt

MODULES = ["kdrag.int"]
LEAN = Path(__file__).parent.parent / "lean"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

# Lean symbol, precedence, precedence of the left and right argument
INFIX = {
    z3.Z3_OP_IMPLIES: ("→", 25, 26, 25),
    z3.Z3_OP_OR: ("∨", 30, 31, 30),
    z3.Z3_OP_AND: ("∧", 35, 36, 35),
    z3.Z3_OP_EQ: ("=", 50, 51, 51),
    z3.Z3_OP_DISTINCT: ("≠", 50, 51, 51),
    z3.Z3_OP_LE: ("≤", 50, 51, 51),
    z3.Z3_OP_LT: ("<", 50, 51, 51),
    z3.Z3_OP_GE: ("≥", 50, 51, 51),
    z3.Z3_OP_GT: (">", 50, 51, 51),
    z3.Z3_OP_ADD: ("+", 65, 65, 66),
    z3.Z3_OP_SUB: ("-", 65, 65, 66),
    z3.Z3_OP_MUL: ("*", 70, 70, 71),
    z3.Z3_OP_IDIV: ("/", 70, 70, 71),
    z3.Z3_OP_MOD: ("%", 70, 70, 71),
}
RIGHT = (z3.Z3_OP_AND, z3.Z3_OP_OR)
LEFT = (z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_MUL)
KEYWORDS = set("at by def do else end from fun have if in let match open show then where with".split())  # fmt: skip


def ident(name: str) -> str:
    """A Lean identifier. Dots are namespaces."""
    parts = name.split(".")
    return ".".join(
        p if re.fullmatch(r"[A-Za-z_]\w*", p, re.ASCII) and p not in KEYWORDS else f"«{p}»"
        for p in parts
    )  # fmt: skip


def is_bool(t: smt.ExprRef) -> bool:
    """Unlike `smt.is_bool`, this is false for a lambda."""
    return t.sort() == smt.BoolSort()


def binary(t: smt.ExprRef) -> smt.ExprRef:
    """`t` with one variable per binder and two arguments per operator, as Lean has it."""
    if isinstance(t, smt.QuantifierRef):
        vs = [smt.FreshConst(t.var_sort(i)) for i in range(t.num_vars())]
        body = binary(smt.substitute_body(t, *vs))
        bind = z3.ForAll if t.is_forall() else z3.Exists if t.is_exists() else z3.Lambda
        for v in reversed(vs):
            body = bind([v], body)
        return body
    if smt.is_int_value(t):
        return t if t.as_long() >= 0 else -smt.IntVal(-t.as_long())
    args, f = [binary(a) for a in t.children()], t.decl()
    while len(args) > 2 and f.kind() in RIGHT:
        args[-2:] = [z3.And(args[-2:]) if smt.is_and(t) else z3.Or(args[-2:])]
    while len(args) > 2 and f.kind() in LEFT:
        args[:2] = [f(*args[:2])]
    return f(*args) if args else t


class Statements:
    """The text of `lean/Statements.lean`, and what each statement in it should mean."""

    def __init__(self, given: set[str] = set()):
        self.given = given  # symbols that lean/Model.lean defines
        self.symbols: dict[str, smt.FuncDeclRef] = {}  # by Lean name
        self.sorts: dict[str, smt.SortRef] = {}
        self.meanings: dict[str, smt.ExprRef] = {}
        self.text: list[str] = []

    def sort(self, s: smt.SortRef) -> str:
        if s == smt.IntSort():
            return "Int"
        if s == smt.BoolSort():
            return "Bool"
        if isinstance(s, smt.ArraySortRef) and len(smt.domains(s)) == 1:
            domain = self.sort(s.domain())
            return (
                f"{f'({domain})' if '→' in domain else domain} → {self.sort(s.range())}"
            )
        if isinstance(s, smt.DatatypeSortRef) and s.num_constructors() == 1:
            return self.structure(s)
        raise NotImplementedError(f"sort {s}")

    def structure(self, s: smt.DatatypeSortRef) -> str:
        name = ident(s.name())
        if name in self.sorts:
            if self.sorts[name] != s:
                raise ValueError(f"Two sorts are called {name}")
            return name
        make = s.constructor(0)
        fields = [s.accessor(0, i) for i in range(make.arity())]
        lines = [f"  {ident(f.name())} : {self.sort(f.range())}" for f in fields]
        self.sorts[name] = s
        self.text.append("\n".join([f"structure {name} where", *lines]))
        self.symbols[f"{name}.mk"] = make
        xs = [smt.Const(f"x{i}", f.range()) for i, f in enumerate(fields)]
        for f, x in zip(fields, xs):
            self.symbols[f"{name}.{ident(f.name())}"] = f
            law = smt.ForAll(xs, f(make(*xs)) == x)
            self.equation(f"{name}.{ident(f.name())}", law)
        return name

    def symbol(self, f: smt.FuncDeclRef) -> str:
        """The Lean name of a function, after printing its definition."""
        if f.kind() == z3.Z3_OP_DT_CONSTRUCTOR:
            return self.structure(f.range()) + ".mk"
        if f.kind() == z3.Z3_OP_DT_ACCESSOR:
            return f"{self.structure(f.domain(0))}.{ident(f.name())}"
        if not smt.is_uninterp(f):
            raise NotImplementedError(f"operator {f.name()}")
        name = ident(f.name())
        if name in self.symbols:
            if self.symbols[name] != f:
                raise ValueError(f"Two functions are called {name}")
            return name
        defn = kd.definitions.code_definition(f)
        if defn is None:
            if name not in self.given:
                raise NotImplementedError(
                    f"{name} has no definition, nor one in lean/Model.lean"
                )
            self.symbols[name] = f
            return name
        self.symbols[name] = f  # it may be recursive
        try:
            env = self.fresh([str(a).split("!")[0] for a in defn.args], [])
            params = "".join(
                f" ({x} : {self.sort(a.sort())})" for x, a in zip(env, defn.args)
            )
            law = defn.ax.thm
            body = law.body() if isinstance(law, smt.QuantifierRef) else law
            text = f"def {name}{params} : {self.sort(f.range())} :=\n  {self.term(body.arg(1), env)}"
        except NotImplementedError:
            del self.symbols[name]
            raise
        if any(
            smt.is_app(s) and s.decl() == f
            for s in kd.utils.subterms(defn.body, into_binder=True)
        ):
            # Lean finds structural recursion alone. For Int, it is enough that the argument goes down.
            if kd.kernel._is_tail_recursive(f, defn.body):
                text += "\npartial_fixpoint"
            elif defn.args[0].sort() == smt.IntSort():
                text += f"\ntermination_by {env[0]}.toNat"
        self.text.append(text)
        self.equation(name, law)
        return name

    def equation(self, name: str, law: smt.ExprRef):
        """What kdrag takes as the definition of `name`, proved in Lean."""
        self.meanings[f"kdrag.{name}.defn"] = law
        env, prefix = [], ""
        if isinstance(law, smt.QuantifierRef):
            prefix, env = self.binder(law, [])
            law = law.body()
        # Two Booleans are equal here. In a statement they would be equivalent.
        sides = f"{self.term(law.arg(0), env, 51)} = {self.term(law.arg(1), env, 51)}"
        self.text.append(
            f"theorem {name}.defn : {prefix}{sides} := by\n  intros; first | rfl | rw [{name}]"
        )

    def fresh(self, names: list[str], env: list[str]) -> list[str]:
        """Names for new variables, unlike those in scope."""
        out: list[str] = []
        for name in names:
            base = re.sub(r"\W", "_", name.split("!")[0], flags=re.ASCII) or "x"
            new, n = ident(base), 1
            while new in env or new in out or new in self.symbols:
                new, n = f"{base}{n}", n + 1
            out.append(new)
        return env + out

    def binder(self, q: smt.QuantifierRef, env: list[str]) -> tuple[str, list[str]]:
        scope = self.fresh([q.var_name(i) for i in range(q.num_vars())], env)
        groups: list[tuple[str, list[str]]] = []
        for i, x in enumerate(scope[len(env) :]):
            sort = self.sort(q.var_sort(i))
            if groups and groups[-1][0] == sort:
                groups[-1][1].append(x)
            else:
                groups.append((sort, [x]))
        binders = " ".join(f"({' '.join(xs)} : {sort})" for sort, xs in groups)
        if q.is_lambda():
            return f"fun {binders} => ", scope
        return f"{'∀' if q.is_forall() else '∃'} {binders}, ", scope

    def term(self, t: smt.ExprRef, env: list[str], outer: int = 0) -> str:
        """A term as data. Bool is Lean's `Bool`."""
        if is_bool(t) and not smt.is_var(t):
            if smt.is_true(t) or smt.is_false(t):
                return str(t).lower()
            if not (
                smt.is_app(t)
                and (smt.is_uninterp(t) or smt.is_select(t) or smt.is_accessor(t))
            ):
                return paren(f"decide {self.prop(t, env, 1024)}", 1023, outer)
        return self.show(t, env, outer, self.term)

    def prop(self, t: smt.ExprRef, env: list[str], outer: int = 0) -> str:
        """A Boolean term as a proposition. Lean reads `b : Bool` as `b = true` here."""
        if smt.is_true(t) or smt.is_false(t):
            return str(t)
        return self.show(t, env, outer, self.prop)

    def show(self, t: smt.ExprRef, env: list[str], outer: int, same) -> str:
        """`same` prints the branches of a conditional: they are what `t` is."""
        if smt.is_var(t):
            return env[-1 - smt.get_var_index(t)]
        if isinstance(t, smt.QuantifierRef):
            head, scope = self.binder(t, env)
            body = (self.term if t.is_lambda() else self.prop)(t.body(), scope)
            return paren(head + body, 0, outer)
        if smt.is_int_value(t):
            return str(t) if t.as_long() >= 0 else paren(str(t), 75, outer)
        kind, args = t.decl().kind(), t.children()
        if smt.is_if(t):
            c, a, b = self.prop(args[0], env), same(args[1], env), same(args[2], env)
            return paren(f"if {c} then {a} else {b}", 0, outer)
        if smt.is_not(t):
            return paren(f"¬{self.prop(args[0], env, 1024)}", 1024, outer)
        if kind == z3.Z3_OP_UMINUS:
            return paren(f"-{self.term(args[0], env, 75)}", 75, outer)
        if kind in INFIX:
            return self.infix(t, kind, args, env, outer)
        if smt.is_select(t) and len(args) == 2:
            parts = [self.term(a, env, 1024) for a in args]
        elif smt.is_accessor(t):
            field = self.symbol(t.decl()).rsplit(".", 1)[1]
            return f"{self.term(args[0], env, 1024)}.{field}"
        else:
            parts = [self.symbol(t.decl()), *(self.term(a, env, 1024) for a in args)]
        return paren(" ".join(parts), 1023, outer) if len(parts) > 1 else parts[0]

    def infix(self, t: smt.ExprRef, kind: int, args, env: list[str], outer: int) -> str:
        symbol, level, left, right = INFIX[kind]
        go = self.prop if is_bool(args[0]) and kind != z3.Z3_OP_DISTINCT else self.term
        if kind == z3.Z3_OP_EQ and is_bool(args[0]):
            symbol, level, left, right = "↔", 20, 21, 21
        if kind in (z3.Z3_OP_IDIV, z3.Z3_OP_MOD):
            if not (smt.is_int_value(args[1]) and args[1].as_long() != 0):
                raise NotImplementedError("division by a term that may be 0")
        if len(args) < 2 or (len(args) > 2 and kind not in LEFT + RIGHT):
            raise NotImplementedError(f"{t.decl().name()} with {len(args)} arguments")
        if (
            outer == 0
            and isinstance(args[-1], smt.QuantifierRef)
            and kind == z3.Z3_OP_IMPLIES
        ):
            right = 0  # `p → ∀ x, q` needs no parentheses if nothing follows
        middle = max(left, right)
        levels = [left] + [middle] * (len(args) - 2) + [right]
        parts = [go(a, env, p) for a, p in zip(args, levels)]
        if (
            level == 50
            and args[0].sort() == smt.IntSort()
            and not re.search(r"[^\W\d]", "".join(parts))
        ):
            parts[0] = (
                f"({parts[0]} : Int)"  # Lean would take two literals for natural numbers
            )
        return paren(f" {symbol} ".join(parts), level, outer)

    def statement(self, name: str, thm: smt.BoolRef, doc: str = ""):
        prop = self.prop(thm, [])
        if len(prop) > 90:
            prop = prop.replace(", ", ",\n    ", 1)
        self.text.append(
            f"{doc}def {name.removeprefix('kdrag.')}.Statement : Prop :=\n  {prop}"
        )
        self.meanings[f"{name}.Statement"] = thm

    def source(self) -> str:
        return (
            "import Model\n\n/-! Printed by tools/lean_statements.py. Do not edit. -/\n\n"
            "open Classical\nset_option linter.unusedVariables false\n"
            "noncomputable section\nnamespace kdrag\n\n"
            + "\n\n".join(self.text) + "\n\nend kdrag\n"
        )  # fmt: skip

    def understood(self, name: str, back: str) -> bool:
        """Did Lean read what we meant? `back` is SMT-LIB printed by `lean/Check.lean`."""
        decls = {
            f"kdrag.{n}".replace("«", "").replace("»", ""): f
            for n, f in self.symbols.items()
        }
        sorts = {f"kdrag.{n}": s for n, s in self.sorts.items()}
        try:
            (read,) = z3.parse_smt2_string(f"(assert {back})", sorts=sorts, decls=decls)
        except (z3.Z3Exception, ValueError):
            return False
        return kd.utils.alpha_eq(binary(self.meanings[name]), read)


def paren(text: str, level: int, outer: int) -> str:
    return f"({text})" if level < outer else text


def theorems() -> dict[str, kd.Proof]:
    """The theorems that `MODULES` name. One that a later module imports is not repeated."""
    found = {}
    for module in MODULES:
        for name, pf in vars(importlib.import_module(module)).items():
            if isinstance(pf, kd.Proof) and not any(
                pf is old for old in found.values()
            ):
                found[f"{module}.{name}"] = pf
    return found


def main() -> int:
    model = (LEAN / "Model.lean").read_text()
    out = Statements(set(re.findall(r"\bdef (\S+)", model)))
    axioms, skipped = set(), {}
    for name, pf in theorems().items():
        if pf.reason[:1] == ["axiom"] or pf.admit:
            axioms.add(name)
        try:
            doc = "/-- kdrag assumes this. -/\n" if name in axioms else ""
            out.statement(name, pf.thm, doc)
        except NotImplementedError as e:
            skipped[name] = str(e)
    (LEAN / "Statements.lean").write_text(out.source())
    return report(out, axioms, skipped)


def report(out: Statements, axioms: set[str], skipped: dict[str, str]) -> int:
    for command in (["lake", "build", "-q"], ["lake", "env", "lean", "Check.lean"]):
        done = subprocess.run(command, cwd=LEAN, capture_output=True, text=True)
        if done.returncode:
            print(done.stdout + done.stderr)
            return 1
    lines = [line.split(" ", 2) for line in done.stdout.splitlines()]
    read = {name: text for kind, name, text in lines if kind == "READ"}
    used = {name: set(text.split()) for kind, name, text in lines if kind == "PROVED"}
    problems = [f"{name}: {text}" for kind, name, text in lines if kind == "ERROR"]
    for name in out.meanings:
        if name not in read:
            problems.append(f"{name}: Lean did not print it back")
        elif not out.understood(name, read[name]):
            problems.append(
                f"{name}: Lean read something else\n"
                f"    kdrag: {out.meanings[name].sexpr()}\n    Lean:  {read[name]}"
            )
    for name, axioms_used in used.items():
        if extra := axioms_used - ALLOWED:
            problems.append(f"{name}: uses {', '.join(sorted(extra))}")
    used = {name for name, axioms_used in used.items() if axioms_used <= ALLOWED}
    names = [
        n.removesuffix(".Statement") for n in out.meanings if n.endswith(".Statement")
    ]
    print(f"{sum(n in used for n in names)} of {len(names)} statements proved in Lean")
    for name in names:
        if name not in used:
            print(f"  open: {name}{' (kdrag assumes it)' if name in axioms else ''}")
    for name, why in skipped.items():
        print(f"  not printed: {name}: {why}")
    for problem in problems:
        print(f"error: {problem}")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
