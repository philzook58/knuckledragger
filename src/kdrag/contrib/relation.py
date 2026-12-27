"""
Inductive relations, written as Python functions that check evidence.

The first parameter is the evidence, and the function starts with a `match` on it. Each case is a rule. The
patterns name the evidence of its premises and the values it needs, and the other parameters can be matched
along with it. A guard can hold what else the conclusion says, so that the premises are what is returned.

>>> @relation
... def le(d, m: int, n: int) -> bool:
...     match d:
...         case d.Refl() if m == n:
...             return True
...         case d.Step(k, d1) if n == k + 1:
...             return le(d1, m, k)
...         case _:
...             return False

`relation` makes a dataclass for each rule and `reflect`s the function as it is written. The function still
runs. Evidence is a Python value, which it checks.

>>> le(le.Step(3, le.Refl()), 3, 4), le(le.Refl(), 3, 4)
(True, False)

The type of a field is that of the parameter it is passed to. If it is not passed to one, say it at the start
of the case, like `k: int`.

Without the evidence, `le(m, n)` says that there is some. `intro` has the rules as theorems about that. The
variables are in the order of the conclusion.

>>> le.holds.defn
|= ForAll([m, n], le.holds(m, n) == (Exists(d, le(d, m, n))))
>>> le.intro.Step
|= ForAll([m, k], Implies(le.holds(m, k), le.holds(m, 1 + k)))

`prove` turns evidence into a proof. It applies the theorem of each rule.

>>> le.prove(le.Step(3, le.Refl()), 3, 4)
|= le.holds(3, 4)

To use that `le(m, n)` holds, give z3 the definitions. It looks at which rule the evidence can be from.

>>> m, n = smt.Ints("m n")
>>> kd.prove(smt.ForAll([n], le(0, n), smt.Or(n == 0, le(0, n - 1))), by=[le.holds.defn, le.defn])
|= ForAll(n, Implies(le.holds(0, n), Or(n == 0, le.holds(0, n - 1))))

For induction, state what is to be proved about the evidence, and use `l.induct`.

>>> d = smt.Const("d", le.evidence)
>>> l = kd.Lemma(smt.ForAll([d], smt.ForAll([m, n], le(d, m, n), m <= n)))
>>> _ = l.induct(l.fix())
>>> _ = l.auto(by=[le.defn])  # Refl
>>> _ = l.auto(by=[le.defn])  # Step
>>> le_int = l.qed()
>>> kd.prove(smt.ForAll([m, n], le(m, n), m <= n), by=[le.holds.defn, le_int])
|= ForAll([m, n], Implies(le.holds(m, n), m <= n))

A premise is about the relation and not about one piece of evidence. So the evidence `d1` can only be used in
a premise of its own. `not le(d1, m, k)` would hold for any `d1` that is wrong.

>>> @relation
... def odd(d, n: int) -> bool:
...     match d:
...         case d.Next(k, d1) if n == k + 1:
...             return not odd(d1, k)
...         case d.One() if n == 1:
...             return True
...         case _:
...             return False
Traceback (most recent call last):
    ...
TypeError: `Next` must use `d1` in one premise, like `odd(d1, ...)`, and not inside of `not` or `or`...
"""

import ast
import dataclasses
import functools
import inspect
import operator
import textwrap
import types
import typing
from collections.abc import Sequence

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import Reflected, _lower, _Reflector


class _Rules(_Reflector):
    """Reflect a relation, where `d.Rule` is the dataclass of that rule."""

    def __init__(self, f: types.FunctionType, rules: dict[str, type]):
        super().__init__(f)
        self.rules = rules

    def value(self, e, env):
        match e:
            case ast.Attribute(ast.Name(d), rule) if d == self.fun.args.args[0].arg:
                return self.rules[rule]
        return super().value(e, env)

    def step(self, stmt, env):
        match stmt:
            case ast.AnnAssign(ast.Name(), _, None):  # the type of a field
                return env
        return super().step(stmt, env)


def _hints(f, scope: dict[str, object]) -> list[object]:
    """The types of the arguments of a dataclass or annotated function."""
    f = getattr(f, "__wrapped__", f)
    if not (dataclasses.is_dataclass(f) or inspect.isfunction(f)):
        return []
    hints = typing.get_type_hints(f, localns=scope, include_extras=True)
    return [t for x, t in hints.items() if x != "return"]


class _Case(typing.NamedTuple):
    """The case of the `match` for a rule."""

    fields: list[tuple[str, object]]
    """With their types. The type of the evidence itself is a string."""
    patterns: list[ast.pattern]
    """What the parameters are matched with, for the names of the variables."""


def _cases(f: types.FunctionType) -> dict[str, _Case]:
    fun = ast.parse(textwrap.dedent(inspect.getsource(f))).body[0]
    assert isinstance(fun, ast.FunctionDef)
    d, *_ = names = [arg.arg for arg in fun.args.args]
    docstring = ast.get_docstring(fun) is not None
    match fun.body[docstring:]:
        case [ast.Match(ast.Name(x), cases)] if x == d:
            matched = []
        case [ast.Match(ast.Tuple([ast.Name(x), *matched]), cases)] if x == d:
            pass
        case _:
            raise SyntaxError(f"`{f.__name__}` must be one `match` on `{d}`")
    # The function's own cell is still empty
    cells = zip(f.__code__.co_freevars, f.__closure__ or ())
    scope = f.__globals__ | {
        x: cell.cell_contents for x, cell in cells if x != f.__name__
    }
    hints = typing.get_type_hints(f, localns=scope, include_extras=True)
    own = [f"{f.__name__}_ev", *[hints.get(x) for x in names[1:]]]
    rules = {}
    for case in cases:
        match case.pattern:
            case ast.MatchAs(None, None):
                continue
            case ast.MatchClass(ast.Attribute(_, rule), ps):
                rest = []
            case ast.MatchSequence([ast.MatchClass(ast.Attribute(_, rule), ps), *rest]):
                pass
            case p:
                raise SyntaxError(f"`{ast.unparse(p)}` must start with `{d}.Rule(...)`")
        if rule in rules:
            raise SyntaxError(f"`{rule}` has two cases. Give them different names")
        types = {}
        for stmt in case.body:
            match stmt:
                case ast.AnnAssign(ast.Name(x), t, None):
                    types[x] = eval(ast.unparse(t), scope)
        for call in ast.walk(case):
            match call:
                case ast.Call(ast.Name(g), args):
                    params = own if g == f.__name__ else _hints(scope.get(g), scope)
                    for arg, t in zip(args, params):
                        if isinstance(arg, ast.Name):
                            types.setdefault(arg.id, t)
        fields = []
        for p in ps:
            if not isinstance(p, ast.MatchAs) or p.pattern or p.name not in types:
                raise SyntaxError(
                    f"cannot tell the type of `{ast.unparse(p)}` in `{rule}`;"
                    " start the case with its type, like `m: int`"
                )
            fields.append((p.name, types[p.name]))
        pattern = {ast.unparse(x): p for x, p in zip(matched, rest)}
        any_ = ast.MatchAs()
        rules[rule] = _Case(fields, [pattern.get(x, any_) for x in names[1:]])
    return rules


def relation(f: types.FunctionType) -> "Relation":
    """Define the relation whose evidence `f` checks."""
    cases = _cases(f)
    name = f"{f.__name__}_ev"
    if all(any(t == name for _, t in c.fields) for c in cases.values()):
        raise TypeError(f"`{f.__name__}` never holds: each rule has it as a premise")
    classes = {
        rule: dataclasses.make_dataclass(
            rule, c.fields, frozen=True, module=f.__module__
        )
        for rule, c in cases.items()
    }
    for c in classes.values():  # Python looks up `d.Rule` in the class of `d`
        for rule, c1 in classes.items():
            setattr(c, rule, c1)
    union = functools.reduce(operator.or_, classes.values())
    evidence = typing.TypeAliasType(name, union)  # type: ignore[ty:invalid-type-form, ty:mismatched-type-alias-name]
    d = {inspect.getfullargspec(f).args[0]: evidence}
    f.__annotations__ = d | f.__annotations__ | d  # first, whatever it was
    return Relation(_Rules(f, classes).define(), evidence, classes, cases)


class _Rule(typing.NamedTuple):
    """A rule about the relation, and how it comes from a case of the function."""

    label: type
    eq: kd.Proof
    """What the function checks, for all `fields` of the evidence and arguments `xs`."""
    fields: list[smt.ExprRef]
    xs: list[smt.ExprRef]
    children: list[tuple["Relation", smt.ExprRef, list[smt.ExprRef]]]
    """The premises with evidence: the field for it and the other arguments."""
    vars: list[smt.ExprRef]
    values: list[smt.ExprRef]
    """The variables in terms of `fields` and `xs`."""
    subst: list[tuple[smt.ExprRef, smt.ExprRef]]
    """`fields` and `xs` in terms of the variables, except for the evidence."""
    premises: list[smt.BoolRef]
    head: smt.BoolRef


class Relation(Reflected):
    """The function that checks evidence, together with what is proved about its rules."""

    def __init__(self, check: Reflected, evidence, classes: dict[str, type], cases):
        super().__init__(check.__wrapped__, check.decl, check.loops, check.loop_params)  # type: ignore[ty:missing-attribute]
        self.evidence = evidence
        """The type of the evidence, a union of a dataclass for each rule."""
        for rule, c in classes.items():
            setattr(self, rule, c)
        old, app = kd.utils.open_binder_unhygienic(check.defn.thm)
        d, *xs = old
        checks = app.arg(0)
        self.holds = kd.define(f"{check.name()}.holds", xs, smt.Exists([d], checks))
        """There is evidence."""
        self.holds_intro = kd.prove(
            smt.ForAll(old, checks, self.holds(*xs)), by=[self.holds.defn]
        )
        _relations[check.decl] = _relations[self.holds] = self
        self._rules = [
            self._rule(i, c, cases[c.__name__]) for i, c in enumerate(classes.values())
        ]
        self.intro = types.SimpleNamespace(
            **{r.label.__name__: self._prove_intro(r) for r in self._rules}
        )
        """The theorem for each rule."""

    def __call__(self, *args):
        if len(args) == self.arity() - 1:
            args = [_lower(x, self.domain(i + 1)) for i, x in enumerate(args)]
            return self.holds(*args)
        return super().__call__(*args)

    def prove(self, d, *args) -> kd.Proof:
        """The proof of `self(*args)` that the evidence `d` describes, by the theorem of each rule."""
        d, *args = self.term(d, *args).children()
        rule = next(
            (r for r in self._rules if r.label.__name__ == d.decl().name()), None
        )
        if rule is None:
            raise TypeError(f"{d} is not evidence from a rule of `{self}`")
        goal = self.holds(*args)
        inst = [*zip(rule.fields, d.children()), *zip(rule.xs, args)]
        pf = getattr(self.intro, d.decl().name())
        if rule.vars:
            pf = pf(*[smt.simplify(smt.substitute(t, *inst)) for t in rule.values])
        *premises, head = _steps(pf.thm)
        eqs = [smt.Eq(x, y) for x, y in zip(args, head.children()) if not x.eq(y)]
        same = [_evaluate(eq, d, goal) for eq in eqs]
        children = iter(rule.children)
        for p in premises:
            if (R := _relation(p)) is not None:
                _, d1, _ = next(children)
                pf = pf(R.prove(smt.substitute(d1, *inst), *p.children()))
            else:
                pf = pf(_evaluate(p, d, goal))
        return kd.prove(goal, by=[pf, *same]) if same else pf

    def _rule(self, i: int, label: type, case: _Case) -> _Rule:
        T = self.domain(0)
        assert isinstance(T, smt.DatatypeSortRef)
        c = T.constructor(i)
        fields = [
            smt.FreshConst(c.domain(j), x) for j, (x, _) in enumerate(case.fields)
        ]
        _, *xs = kd.kernel.fresh_const(self.decl.defn.thm)
        lhs, rhs = self.decl.defn(c(*fields), *xs).thm.children()
        body = smt.simplify(rhs)
        eq = kd.prove(
            smt.RawForAll([*fields, *xs], smt.Eq(lhs, body)), by=[self.decl.defn]
        )
        # `R(d1, ...)` becomes the premise `R(...)`. The rule is only about the relation if nothing
        # else is said about `d1`
        premises, children, said = [], [], []
        for p in _conjuncts(body):
            R = _relation(p)
            if R is not None and any(p.arg(0).eq(v) for v in fields):
                d1, *args = p.children()
                children.append((R, d1, args))
                said += args
                p = R.holds(*args)
            else:
                said.append(p)
            premises.append(p)
        for v, (x, _) in zip(fields, case.fields):
            R = next((R for R in _relations.values() if R.domain(0) == v.sort()), None)
            uses = [d1.eq(v) for _, d1, _ in children].count(True)
            if R is not None and (uses != 1 or any(_occurs(v, e) for e in said)):
                raise TypeError(
                    f"`{label.__name__}` must use `{x}` in one premise, like `{R}({x}, ...)`, and not"
                    " inside of `not` or `or`. Instead of an `or`, write two rules"
                )
        if any(self.decl in _decls(e) for e in said):
            raise TypeError(
                f"`{label.__name__}` uses `{self}` with evidence that is not a field"
            )
        # What the case says about its variables goes into the conclusion
        names = [n for x, p in zip(xs, case.patterns) for n in _names(p, x)]
        free = [v for v in fields if not any(v.eq(d1) for _, d1, _ in children)]
        solved, subst, premises = _solve([*xs, *free], premises, names)
        head = self.holds(*[smt.simplify(smt.substitute(x, *subst)) for x in xs])
        order = _consts(head)
        place = {t.get_id(): j for j, t in reversed(list(enumerate(order)))}
        solved.sort(key=lambda s: place.get(s[0].get_id(), len(order)))
        vs, values = [v for v, _ in solved], [t for _, t in solved]
        return _Rule(label, eq, fields, xs, children, vs, values, subst, premises, head)

    def _prove_intro(self, r: _Rule) -> kd.Proof:
        l = kd.Lemma(_forall(r.vars, [*r.premises, r.head]))
        new = list(l.fixes()) if r.vars else []
        l.intros()
        inst = [(v, smt.substitute(t, *zip(r.vars, new))) for v, t in r.subst]
        by = []
        for R, d1, args in r.children:  # the evidence that there is for this premise
            args = [smt.substitute(e, *inst) for e in args]
            d = smt.Const("d", R.domain(0))
            ex = smt.Exists([d], smt.Implies(R.holds(*args), R.decl(d, *args)))
            (d,), pf = kd.kernel.obtain(ex)
            inst.append((d1, d))
            by.append(kd.kernel.modus(pf, kd.prove(ex, by=[R.holds.defn(*args)])))
        eq = r.eq(*[smt.substitute(v, *inst) for v in [*r.fields, *r.xs]])
        l.auto(by=[eq, self.holds_intro(*eq.thm.arg(0).children()), *by])
        return l.qed()


_relations: dict[smt.FuncDeclRef, Relation] = {}
"""The relation of each function that checks evidence, and of each `holds`."""


def _relation(p: smt.ExprRef) -> Relation | None:
    return _relations.get(p.decl()) if smt.is_app(p) else None


def _conjuncts(e) -> list[smt.BoolRef]:
    if smt.is_and(e):
        return [x for c in e.children() for x in _conjuncts(c)]
    return [e if isinstance(e, smt.ExprRef) else smt.BoolVal(e)]


def _steps(p: smt.BoolRef) -> list[smt.BoolRef]:
    """The premises and the conclusion"""
    steps = []
    while smt.is_implies(p):
        q, p = p.children()
        steps.append(q)
    return [*steps, p]


def _evaluate(p: smt.BoolRef, d: smt.ExprRef, goal: smt.BoolRef) -> kd.Proof:
    """Prove what the rule of `d` needs for `goal`, from the definitions of the functions in it."""
    defns, todo = {}, [p]
    while todo:
        for f in kd.utils.defined_decls(todo.pop()):
            if f not in defns:
                defns[f] = kd.definitions.defns[f]
                todo.append(defns[f].body)
    try:
        return kd.kernel.prove(p, by=[defn.ax for defn in defns.values()])
    except kd.kernel.LemmaError as e:
        raise kd.kernel.LemmaError(
            f"`{d.decl()}` does not prove {goal}, since it needs {p}"
        ) from e


def _consts(e: smt.ExprRef) -> list[smt.ExprRef]:
    """From left to right."""
    if smt.is_const(e):
        return [e]
    return [x for c in e.children() for x in _consts(c)]


def _decls(e: smt.ExprRef) -> set[smt.FuncDeclRef]:
    return {t.decl() for t in kd.utils.subterms(e, into_binder=True) if smt.is_app(t)}


def _occurs(v: smt.ExprRef, e: smt.ExprRef) -> bool:
    return v.decl() in _decls(e)


def _forall(vs: Sequence[smt.ExprRef], steps: Sequence) -> smt.BoolRef:
    """`ForAll(vs, *steps)`"""
    return _quantify(
        smt.RawForAll, vs, functools.reduce(lambda q, p: smt.Implies(p, q), steps[::-1])
    )


def _quantify(quantifier, vs: Sequence[smt.ExprRef], body) -> smt.BoolRef:
    """Bind fresh constants, by names without their numbers."""
    if not vs:
        return body
    named: list[smt.ExprRef] = []
    for v in vs:
        x = smt.Const(str(v).split("!")[0], v.sort())
        clash = _occurs(x, body) or any(x.eq(y) for y in named)
        named.append(v if clash else x)
    return quantifier(named, smt.substitute(body, *zip(vs, named)))


def _names(p: ast.pattern, t: smt.ExprRef) -> list[tuple[smt.ExprRef, str]]:
    """The names in a pattern for `t`, each with the part of `t` that it is."""
    match p:
        case ast.MatchAs(None, str(x)):
            return [(t, x)]
        case ast.MatchClass(c, ps) if isinstance(D := t.sort(), smt.DatatypeSortRef):
            rule = ast.unparse(c).split(".")[-1]
            for i in range(D.num_constructors()):
                if D.constructor(i).name() == rule:
                    parts = [D.accessor(i, j)(t) for j in range(len(ps))]
                    return [n for q, u in zip(ps, parts) for n in _names(q, u)]
    return []


def _solve(vs: Sequence[smt.ExprRef], prems: Sequence[smt.ExprRef], names=()):
    """
    Solve what `prems` say about the variables `vs`: equations, and which constructor one is.

    Gives the variables that are left or new, with their values in terms of `vs`, then `vs` in terms of
    them, and the premises that are left. A new variable is named after its value in `names`.
    """
    solved = [(v, v) for v in vs]
    subst = [(v, v) for v in vs]
    prems = [q for p in prems for q in _conjuncts(smt.simplify(p))]

    def step():
        for p in prems:
            sides = [p.children(), p.children()[::-1]] if smt.is_eq(p) else []
            for v, value in reversed(solved):  # of two equal ones, keep the first
                if smt.is_recognizer(p) and p.arg(0).eq(v):  # v is C(x, ...)
                    D = v.sort()
                    i = [D.recognizer(i) for i in range(D.num_constructors())]
                    i = i.index(p.decl())
                    c, new = D.constructor(i), []
                    for j in range(c.arity()):
                        u = D.accessor(i, j)(value)
                        field = D.accessor(i, j).name().removeprefix(f"{c.name()}_")
                        x = next((x for w, x in names if w.eq(u)), field)
                        new.append((smt.FreshConst(u.sort(), x), u))
                    return p, v, c(*[x for x, _ in new]), new
                for x, t in sides:
                    if x.eq(v) and not _occurs(v, t):
                        return p, v, t, []

    while found := step():
        used, v, t, new = found
        prems = [smt.substitute(p, (v, t)) for p in prems if not p.eq(used)]
        prems = [q for p in prems for q in _conjuncts(smt.simplify(p))]
        subst = [(x, smt.substitute(u, (v, t))) for x, u in subst]
        solved = [(x, u) for x, u in solved if not x.eq(v)] + new
    return solved, subst, prems
