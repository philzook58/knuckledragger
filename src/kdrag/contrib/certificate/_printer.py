"""Fully parenthesized variant of feat/lean-prop-export's proposition printer.

Keep declaration identity and de Bruijn indices until the last moment. Never
splice an SMT spelling into Lean code, even inside a quoted identifier.
"""

import re

import z3 as z

from kdrag import kernel, smt

_INFIX = {
    z.Z3_OP_IMPLIES: "→",
    z.Z3_OP_OR: "∨",
    z.Z3_OP_AND: "∧",
    z.Z3_OP_EQ: "=",
    z.Z3_OP_LT: "<",
    z.Z3_OP_LE: "≤",
    z.Z3_OP_GT: ">",
    z.Z3_OP_GE: "≥",
    z.Z3_OP_ADD: "+",
    z.Z3_OP_SUB: "-",
    z.Z3_OP_MUL: "*",
}


_DIVISION = {
    z.Z3_OP_DIV: ("/", "realDivZero", "ℝ"),
    z.Z3_OP_IDIV: ("/", "intDivZero", "Int"),
    z.Z3_OP_MOD: ("%", "intModZero", "Int"),
}


class Printer:
    def __init__(self, *, definitions=True):
        self.definitions = definitions
        self.params = []
        self.arguments = []  # declarations in explicit parameter order
        self.lets = {}
        self.names = {}
        self.active = set()
        self.real = False
        self.local = False
        self.choices = {}
        self.fallbacks = set()

    def name(self, decl):
        # A sort, a function and a binder can all have the same spelling.
        if decl not in self.names:
            stem = re.sub("[^A-Za-z0-9_]", "_", str(decl.name()))
            if isinstance(decl, z.FuncDeclRef) and decl in kernel.choice_defns:
                stem = "choice"
            self.names[decl] = f"k{len(self.names)}" + (
                f"_{stem}" if self.definitions else ""
            )
        return self.names[decl]

    def sort(self, s):
        if s.kind() == z.Z3_BOOL_SORT:
            return "Prop"
        if s.kind() == z.Z3_INT_SORT:
            return "Int"
        if s.kind() == z.Z3_REAL_SORT:
            self.real = True
            return "ℝ"
        if s.kind() == z.Z3_UNINTERPRETED_SORT:
            if s not in self.names:
                name = self.name(s)
                if self.local:
                    self.lets[name] = "Type := Unit"
                else:
                    self.arguments.append(s)
                    self.params.append(f"({name} : Type) [Nonempty {name}]")
            return self.name(s)
        if isinstance(s, z.DatatypeSortRef) and s.num_constructors() == 1:
            ctor = s.constructor(0)
            if ctor.arity() >= 2:
                fields = [self.sort(ctor.domain(i)) for i in range(ctor.arity())]
                return "(" + " × ".join(fields) + ")"
        if isinstance(s, z.ArraySortRef):
            parts = [*smt.domains(s), s.range()]
            return "(" + " → ".join(map(self.sort, parts)) + ")"
        raise NotImplementedError(f"Unsupported Lean sort: {s}")

    def decl(self, d):
        if d in self.active:
            raise ValueError(f"Recursive definition: {d.name()}")
        if d in self.names:
            return self.name(d)
        self.active.add(d)
        name = self.name(d)
        args = [self.sort(d.domain(i)) for i in range(d.arity())]
        typ = " → ".join([*args, self.sort(d.range())])
        vs = tuple(f"v{i}" for i in range(d.arity()))
        if d in self.choices:
            value = self.choice(*self.choices[d], vs)
        elif self.definitions and d in kernel.choice_defns:
            c = kernel.choice_defns[d]
            # Use the bound form so the outer parameters are de Bruijn indices.
            guard = c.spec.thm.body() if c.args else c.spec.thm
            value = self.choice(guard.arg(0), c.decls, c.decls.index(d), vs)
        elif self.definitions and d in kernel.defns:
            ax = kernel.defns[d].ax
            if ax.admit or ax.reason != "definition":
                raise ValueError(f"Unverified definition: {name}")
            eq = ax.thm.body() if vs else ax.thm
            lhs, rhs = eq.children()
            if not (
                z.is_eq(eq)
                and lhs.decl().eq(d)
                and all(
                    z.is_var(a) and z.get_var_index(a) == len(vs) - 1 - i
                    for i, a in enumerate(lhs.children())
                )
            ):
                raise ValueError(f"Malformed definition: {name}")
            value = self.expr(rhs, vs)
        elif self.local:
            # An arbitrary symbol needed only in a proof cannot strengthen
            # the statement or contribute a new hypothesis.
            value = "Classical.ofNonempty"
        else:
            self.arguments.append(d)
            self.params.append(f"({name} : {typ})")
            self.active.remove(d)
            return name
        if vs:
            value = f"fun {' '.join(vs)} => {value}"
        self.lets[name] = f"{typ} := {value}"
        self.active.remove(d)
        return name

    def argument(self, d):
        if isinstance(d, tuple):
            return self.fallback(*d)
        return self.sort(d) if isinstance(d, z.SortRef) else self.decl(d)

    def fallback(self, name, domain, result):
        # Keep each underspecified operation functional across occurrences.
        if name not in self.fallbacks:
            self.fallbacks.add(name)
            if self.local:
                self.lets[name] = f"{domain} → {result} := fun _ => 0"
            else:
                self.params.append(f"({name} : {domain} → {result})")
                self.arguments.append((name, domain, result))
        return name

    def root_or_floor(self, x, *, floor):
        # Abstract ordered fields need not have floors or square roots.
        if floor:
            typ, name = "Int", "noFloor"
            condition = "(r : ℝ) ≤ t ∧ t < (r : ℝ) + 1"
        else:
            typ, name = "ℝ", "noSqrt"
            condition = "0 ≤ r ∧ r * r = t"
        self.fallback(name, "ℝ", typ)
        return (
            f"((fun t : ℝ => if (∃ r : {typ}, {condition}) then "
            f"Classical.epsilon (fun r : {typ} => {condition}) else ({name} t)) {x})"
        )

    def array(self, e, args):
        kind = e.decl().kind()
        s = e.arg(0).sort() if kind == z.Z3_OP_SET_SUBSET else e.sort()
        domains = list(smt.domains(s))
        xs = [f"i{i}" for i in range(len(domains))]
        binders = " ".join(
            f"({x} : {self.sort(t)})" for x, t in zip(xs, domains, strict=True)
        )
        if kind == z.Z3_OP_CONST_ARRAY:
            body = args[0]
        elif kind == z.Z3_OP_STORE:
            test = " ∧ ".join(
                f"({x} = {a})" for x, a in zip(xs, args[1:-1], strict=True)
            )
            body = f"(if {test} then {args[-1]} else {apply(args[0], xs)})"
        else:
            values = [apply(a, xs) for a in args]
            if kind == z.Z3_OP_SET_SUBSET:
                return f"(∀ {binders}, ({values[0]} → {values[1]}))"
            if kind == z.Z3_OP_ARRAY_MAP:
                (fn,) = e.decl().params()
                if fn.kind() != z.Z3_OP_UNINTERPRETED:
                    raise NotImplementedError("Unsupported builtin array map")
                body = apply(self.decl(fn), values)
            elif kind == z.Z3_OP_SET_COMPLEMENT:
                body = f"(¬ {values[0]})"
            elif kind == z.Z3_OP_SET_DIFFERENCE:
                body = f"({values[0]} ∧ ¬ {values[1]})"
            else:
                op = " ∨ " if kind == z.Z3_OP_SET_UNION else " ∧ "
                body = "(" + op.join(values) + ")"
        return f"(fun {binders} => {body})"

    def record(self, e, args):
        d = e.decl()
        if d.kind() == z.Z3_OP_DT_CONSTRUCTOR:
            self.sort(e.sort())
            return "(" + ", ".join(args) + ")"
        s = d.domain(0)
        self.sort(s)
        if d.kind() in (z.Z3_OP_DT_IS, z.Z3_OP_DT_RECOGNISER):
            return "True"
        n = s.constructor(0).arity()
        for i in range(n):
            if d.eq(s.accessor(0, i)):
                return f"({args[0]})" + ".2" * i + (".1" if i < n - 1 else "")
        raise NotImplementedError("Unknown record projection")

    def choice(self, q, ds, i, vs):
        # Choose one binder at a time, substituting earlier choices and
        # quantifying the remaining binders. For ∀, choose a counterexample.
        prev = tuple(apply(self.decl(d), vs) for d in ds[:i])
        rest = self.binder(q, (*vs, *prev, f"v{len(vs) + i}"), i + 1)
        if q.is_forall():
            rest = f"(¬ {rest})"
        return f"Classical.epsilon (fun v{len(vs) + i} => {rest})"

    def binder(self, q, vs, start=0):
        names = tuple(f"v{len(vs) + j}" for j in range(q.num_vars() - start))
        body = self.expr(q.body(), vs + names)
        if not names:
            return body
        args = " ".join(
            f"({v} : {self.sort(q.var_sort(i))})" for i, v in enumerate(names, start)
        )
        if q.is_lambda():
            return f"(fun {args} => {body})"
        return f"({'∀' if q.is_forall() else '∃'} {args}, {body})"

    def expr(self, e, vs=()):
        if z.is_var(e):
            i = z.get_var_index(e)
            if i >= len(vs):
                raise ValueError(f"Unbound variable: {e}")
            return vs[-1 - i]
        if z.is_quantifier(e):
            self.sort(e.sort())
            return self.binder(e, vs)
        if z.is_true(e):
            return "True"
        if z.is_false(e):
            return "False"
        if z.is_int_value(e):
            return f"({e.as_long()} : Int)"
        if z.is_rational_value(e):
            self.real = True
            n, d = e.numerator_as_long(), e.denominator_as_long()
            return f"({n} : ℝ)" if d == 1 else f"(({n} : ℝ) / {d})"
        d = e.decl()
        args = [self.expr(a, vs) for a in e.children()]
        if d.kind() == z.Z3_OP_UNINTERPRETED:
            return apply(self.decl(d), args)
        if z.is_select(e):
            return apply(args[0], args[1:])
        if z.is_not(e):
            return f"(¬ {args[0]})"
        if z.is_app_of(e, z.Z3_OP_UMINUS):
            return f"(-{args[0]})"
        if z.is_app_of(e, z.Z3_OP_TO_REAL):
            self.real = True
            return f"(({args[0]} : Int) : ℝ)"
        if z.is_app_of(e, z.Z3_OP_ITE):
            return f"(if {args[0]} then {args[1]} else {args[2]})"
        kind = d.kind()
        if kind in _DIVISION and len(args) == 2:
            op, name, typ = _DIVISION[kind]
            x, y = args
            value = f"({x} {op} {y})"
            b = e.arg(1)
            if z.is_int_value(b) or z.is_rational_value(b):
                if (
                    b.numerator_as_long() if z.is_rational_value(b) else b.as_long()
                ) != 0:
                    return value
                return apply(self.fallback(name, typ, typ), [x])
            return f"(if {y} = (0 : {typ}) then ({self.fallback(name, typ, typ)} {x}) else {value})"
        if kind == z.Z3_OP_TO_INT:
            return self.root_or_floor(args[0], floor=True)
        if kind == z.Z3_OP_POWER and z.is_real(e.arg(0)):
            b = e.arg(1)
            if z.is_rational_value(b):
                if b.is_int_value() and b.as_long() > 0:
                    return f"({args[0]} ^ ({b.as_long()} : Nat))"
                if b.numerator_as_long() == 1 and b.denominator_as_long() == 2:
                    return self.root_or_floor(args[0], floor=False)
        if kind in (
            z.Z3_OP_DT_CONSTRUCTOR,
            z.Z3_OP_DT_ACCESSOR,
            z.Z3_OP_DT_IS,
            z.Z3_OP_DT_RECOGNISER,
        ):
            return self.record(e, args)
        if kind in (
            z.Z3_OP_STORE,
            z.Z3_OP_CONST_ARRAY,
            z.Z3_OP_ARRAY_MAP,
            z.Z3_OP_SET_SUBSET,
            z.Z3_OP_SET_COMPLEMENT,
            z.Z3_OP_SET_UNION,
            z.Z3_OP_SET_INTERSECT,
            z.Z3_OP_SET_DIFFERENCE,
        ):
            return self.array(e, args)
        if z.is_distinct(e) and len(args) == 2:
            return f"({args[0]} ≠ {args[1]})"
        if op := _INFIX.get(d.kind()):
            if not args:
                return "True" if z.is_and(e) else "False"
            if z.is_eq(e) and e.arg(0).sort().kind() == z.Z3_BOOL_SORT:
                op = "↔"
            return "(" + f" {op} ".join(args) + ")"
        raise NotImplementedError(f"Unsupported Lean operator: {d.name()}")


def apply(fn, args):
    return f"({fn} {' '.join(args)})" if args else fn
