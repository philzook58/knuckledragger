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

    def name(self, decl):
        # A sort, a function and a binder can all have the same spelling.
        if decl not in self.names:
            stem = re.sub("[^A-Za-z0-9_]", "_", str(decl.name()))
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
        # SMT division by zero is underspecified. Only translate real
        # division when the denominator itself certifies nonzeroness.
        if d.kind() == z.Z3_OP_DIV and len(args) == 2:
            divisor = e.arg(1)
            if z.is_rational_value(divisor) and divisor.numerator_as_long() != 0:
                return f"({args[0]} / {args[1]})"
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
