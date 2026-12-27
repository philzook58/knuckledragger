"""
Inductive relations, written as Python functions on evidence.

The first parameter is the evidence, and the function starts with a `match` on it. Each case is a rule. The
patterns name the evidence of its premises and the values it needs, and the other parameters can be matched
along with it.

>>> @relation
... def le(d, m: int, n: int) -> bool:
...     match d:
...         case d.Refl():
...             return m == n
...         case d.Step(k, d1):
...             return n == k + 1 and le(d1, m, k)
...         case _:
...             return False

`relation` makes a dataclass for each rule and `reflect`s the function as it is written. The type of a field is
that of the parameter it is passed to. Evidence is a Python value, which the function checks.

>>> le(le.Step(3, le.Refl()), 3, 4), le(le.Refl(), 3, 4)
(True, False)

Without the evidence, `le(m, n)` says that there is some. The rules are proved about that.

>>> le.holds.defn
|= ForAll([m, n], le.holds(m, n) == (Exists(d, le(d, m, n))))
>>> le.intro.Step
|= ForAll([k, m], Implies(le.holds(m, k), le.holds(m, 1 + k)))

To prove something about all `m` and `n` with `le(m, n)`, do induction on the evidence. There is a goal for
each rule, with its premises instead of `le(Step(k, d1), m, n)`, and `1 + k` instead of `n`.

>>> d, (m, n) = smt.Const("d", le.evidence), smt.Ints("m n")
>>> l = kd.Lemma(smt.ForAll([d], smt.ForAll([m, n], smt.Implies(le(d, m, n), m <= n))))
>>> _ = l.induct(l.fix())
>>> with l.case(le.Step):
...     print(l.top_goal().goal)
...     _ = l.auto()
ForAll([k, d1],
       Implies(ForAll([m, n], Implies(le(d1, m, n), m <= n)),
               ForAll(m, Implies(le(d1, m, k), m <= 1 + k))))

`auto` proves the other cases, each with the theorem for its rule.

>>> le.auto(l)
>>> l.qed()
|= ForAll(d, ForAll([m, n], Implies(le(d, m, n), m <= n)))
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


def _hints(f, scope: dict[str, object]) -> list[object]:
    """The types of the arguments of a dataclass or annotated function."""
    f = getattr(f, "__wrapped__", f)
    if not (dataclasses.is_dataclass(f) or inspect.isfunction(f)):
        return []
    hints = typing.get_type_hints(f, localns=scope, include_extras=True)
    return [t for x, t in hints.items() if x != "return"]


def _rules(f: types.FunctionType) -> dict[str, list[tuple[str, object]]]:
    """The fields of the evidence for each rule. The type of the evidence itself is a string."""
    fun = ast.parse(textwrap.dedent(inspect.getsource(f))).body[0]
    assert isinstance(fun, ast.FunctionDef)
    d, *_ = names = [arg.arg for arg in fun.args.args]
    docstring = ast.get_docstring(fun) is not None
    match fun.body[docstring:]:
        case [ast.Match(ast.Name(x) | ast.Tuple([ast.Name(x), *_]), cases)] if x == d:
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
            case ast.MatchSequence(
                [ast.MatchClass(ast.Attribute(_, rule), ps), *_]
            ) | ast.MatchClass(ast.Attribute(_, rule), ps):
                pass
            case p:
                raise SyntaxError(f"`{ast.unparse(p)}` must start with `{d}.Rule(...)`")
        types = {}
        for call in (e for stmt in case.body for e in ast.walk(stmt)):
            match call:
                case ast.Call(ast.Name(g), args):
                    params = own if g == f.__name__ else _hints(scope.get(g), scope)
                    for arg, t in zip(args, params):
                        if isinstance(arg, ast.Name):
                            types.setdefault(arg.id, t)
        rules[rule] = fields = []
        for p in ps:
            if not isinstance(p, ast.MatchAs) or p.pattern or p.name not in types:
                raise SyntaxError(
                    f"cannot tell the type of `{ast.unparse(p)}` in `{rule}`;"
                    " it must be a variable that is an argument in a premise"
                )
            fields.append((p.name, types[p.name]))
    return rules


def relation(f: types.FunctionType) -> "Relation":
    """Define the relation whose evidence `f` checks."""
    rules = _rules(f)
    name = f"{f.__name__}_ev"
    if all(any(t == name for _, t in fields) for fields in rules.values()):
        raise TypeError(f"`{f.__name__}` never holds: each rule has it as a premise")
    classes = {
        rule: dataclasses.make_dataclass(rule, fields, frozen=True, module=f.__module__)
        for rule, fields in rules.items()
    }
    for c in classes.values():  # Python looks up `d.Rule` in the class of `d`
        for rule, c1 in classes.items():
            setattr(c, rule, c1)
    union = functools.reduce(operator.or_, classes.values())
    evidence = typing.TypeAliasType(name, union)  # type: ignore[ty:invalid-type-form, ty:mismatched-type-alias-name]
    d = {inspect.getfullargspec(f).args[0]: evidence}
    f.__annotations__ = d | f.__annotations__ | d  # first, whatever it was
    return Relation(_Rules(f, classes).define(), evidence, classes)


def equations(f: smt.FuncDeclRef) -> dict[str, kd.Proof]:
    """
    `f` of each constructor of its first argument. Unlike `f.defn`, these do not unfold it on a variable.

    >>> from kdrag.contrib.reflect2 import reflect
    >>> @reflect
    ... def size(xs: tuple[int, int]) -> int:
    ...     a, b = xs
    ...     return a + b
    >>> list(equations(size).values())
    [|= ForAll([...], size(...) == ... + ...)]
    """
    D, out = f.domain(0), {}
    assert isinstance(D, smt.DatatypeSortRef)
    _, *rest = kd.kernel.fresh_const(f.defn.thm)
    for i in range(D.num_constructors()):
        c = D.constructor(i)
        vs = [smt.FreshConst(c.domain(j), _field(D, i, j)) for j in range(c.arity())]
        lhs, rhs = f.defn(c(*vs), *rest).thm.children()
        thm = _close([*vs, *rest], smt.Eq(lhs, smt.simplify(rhs)))
        out[c.name()] = kd.prove(thm, by=[f.defn])
    return out


def _field(D: smt.DatatypeSortRef, i: int, j: int) -> str:
    """The name of a field, without that of its constructor."""
    return D.accessor(i, j).name().removeprefix(f"{D.constructor(i).name()}_")


# Goals about constructors


def _occurs(x: smt.ExprRef, t: smt.ExprRef) -> bool:
    return not smt.substitute(t, (x, smt.FreshConst(x.sort()))).eq(t)


def _conjuncts(e: smt.ExprRef) -> list[smt.ExprRef]:
    if smt.is_and(e):
        return [x for c in e.children() for x in _conjuncts(c)]
    return [] if smt.is_true(e) else [e]


def _open(t: smt.ExprRef) -> tuple[list[smt.ExprRef], smt.ExprRef]:
    if not (isinstance(t, smt.QuantifierRef) and t.is_forall()):
        return [], t
    vs = kd.kernel.fresh_const(t)
    return vs, smt.substitute_body(t, *vs)


def _close(vs: Sequence[smt.ExprRef], body: smt.ExprRef) -> smt.BoolRef:
    """`ForAll(vs, body)`, with names that do not have the numbers of fresh constants."""
    if not vs:
        return body  # type: ignore[ty:invalid-explicit-return]
    named = []
    for v in vs:
        x = smt.Const(str(v).split("!")[0], v.sort())
        clash = _occurs(x, body) or any(x.eq(y) for y in named)
        named.append(v if clash else x)
    return smt.ForAll(named, smt.substitute(body, *zip(vs, named)))


class _Solved(typing.NamedTuple):
    """`vs`, `prems` and `concl` after substituting what `prems` says about some of the variables."""

    vs: list[smt.ExprRef]
    prems: list[smt.ExprRef]
    concl: smt.ExprRef
    old: list[smt.ExprRef]
    """The old variables in terms of the new ones."""
    new: list[smt.ExprRef]
    """The new variables in terms of the old ones."""

    def thm(self) -> smt.BoolRef:
        body = (
            smt.Implies(smt.And(self.prems), self.concl) if self.prems else self.concl
        )
        return _close(self.vs, body)


def _solve(vs: Sequence[smt.ExprRef], prem: smt.ExprRef, concl: smt.ExprRef) -> _Solved:
    prems, old = _conjuncts(prem), list(vs)
    new = [(v, v) for v in vs]  # the variables, and each in terms of `vs`

    def step() -> tuple[smt.ExprRef, smt.ExprRef, smt.ExprRef, list] | None:
        for p in prems:
            is_test = smt.is_recognizer(p)
            sides = [p.children(), p.children()[::-1]] if smt.is_eq(p) else []
            for v, was in reversed(new):  # of two equal ones, keep the first
                if is_test and p.arg(0).eq(v):  # v is C(x, ...)
                    D = v.sort()
                    i = next(
                        i
                        for i in range(D.num_constructors())
                        if D.recognizer(i).eq(p.decl())
                    )
                    c, more = D.constructor(i), []
                    for j in range(c.arity()):
                        x = f"{str(v).split('!')[0]}_{_field(D, i, j)}"
                        x = smt.FreshConst(c.domain(j), x)
                        more.append((x, D.accessor(i, j)(was)))
                    return p, v, c(*[x for x, _ in more]), more
                for x, t in sides:
                    if x.eq(v) and not _occurs(v, t):
                        return p, v, t, []
        return None

    while found := step():
        used, v, t, more = found
        put = lambda e: smt.substitute(e, (v, t))  # noqa: E731
        prems = [
            q for p in prems if not p.eq(used) for q in _conjuncts(smt.simplify(put(p)))
        ]
        concl, old = put(concl), [put(e) for e in old]
        new = [(x, e) for x, e in new if not x.eq(v)] + more
    return _Solved([x for x, _ in new], prems, concl, old, [e for _, e in new])


class Relation(Reflected):
    """The function that checks evidence, together with what is proved about its rules."""

    def __init__(self, check: Reflected, evidence, classes: dict[str, type]):
        super().__init__(check.__wrapped__, check.decl, check.loops, check.loop_params)  # type: ignore[ty:missing-attribute]
        self.evidence = evidence
        """The type of the evidence, a union of a dataclass for each rule."""
        for rule, c in classes.items():
            setattr(self, rule, c)
        old, app = kd.utils.open_binder_unhygienic(check.defn.thm)
        d, *xs = old
        holds = app.arg(0)
        self.holds = kd.define(f"{check.name()}.holds", xs, smt.Exists([d], holds))
        """There is evidence."""
        self.holds_intro = kd.prove(
            smt.ForAll(old, smt.Implies(holds, self.holds(*xs))), by=[self.holds.defn]
        )
        self.eqs = equations(check)
        """What each rule checks."""
        _relations[check.decl] = self
        self.intro = types.SimpleNamespace(**{r: self._intro(r) for r in classes})
        """Each rule, about `holds`."""
        kd.notation.induct.register(self.domain(0), self._induct)

    def __call__(self, *args):
        if len(args) == self.arity() - 1:
            return self.holds(
                *[_lower(x, self.domain(i + 1)) for i, x in enumerate(args)]
            )
        return super().__call__(*args)

    def auto(self, l: kd.tactics.ProofState, by: Sequence[kd.Proof] = (), **kwargs):
        """`l.auto` on the goal of each rule that is still open, with the theorem for that rule."""
        while not l.is_done() and (c := l.top_goal().constructor) is not None:
            if c.range() != self.domain(0):
                break
            l.auto(by=[getattr(self.intro, c.name()), *by], **kwargs)

    def _witness(self, *args) -> tuple[smt.ExprRef, kd.Proof]:
        """Evidence that checks for `args`, if there is any."""
        d = smt.FreshConst(self.domain(0), "d")
        thm = smt.Exists([d], smt.Implies(self.holds(*args), self.decl(d, *args)))
        ex = kd.prove(thm, by=[self.holds.defn(*args)])
        assert isinstance(ex.thm, smt.QuantifierRef)
        (w,), pf = kd.kernel.obtain(ex.thm)
        return w, kd.kernel.modus(pf, ex)

    def _intro(self, rule: str) -> kd.Proof:
        """The rule about `holds`, with what it says about the arguments substituted."""
        eq = self.eqs[rule]
        vs, body = _open(eq.thm)
        (con, *xs), checks = body.arg(0).children(), body.arg(1)
        prems, evidence = [], []
        for p in _conjuncts(checks):
            R = _relations.get(p.decl()) if smt.is_app(p) else None
            if R is not None and any(p.arg(0).eq(v) for v in vs):
                evidence.append((R, *p.children()))
                p = R.holds(*p.children()[1:])
            prems.append(p)
        free = [v for v in vs if not any(v.eq(d1) for _, d1, *_ in evidence)]
        solved = _solve(free, smt.And(prems), self.holds(*xs))
        l = kd.Lemma(solved.thm())
        new = l.fixes() if solved.vs else []
        at = [smt.substitute(e, *zip(solved.vs, new)) for e in solved.old]
        inst = list(zip(free, at))
        facts = []
        for R, d1, *args in evidence:
            w, pf = R._witness(*[smt.substitute(e, *inst) for e in args])
            inst.append((d1, w))
            facts.append(pf)
        vs = [smt.substitute(v, *inst) for v in vs]
        args = [smt.substitute(e, *inst) for e in (con, *xs)]
        l.auto(by=[eq(*vs), self.holds_intro(*args), *facts])
        return l.qed()

    def _induct(self, d: smt.DatatypeRef, P) -> kd.Proof:
        """Induction, where the goal for each rule has its premises instead of `R(Rule(...), ...)`."""
        pf = kd.kernel.induct_inductive(d, P)
        cases = pf.thm.arg(0)
        cases = cases.children() if self.domain(0).num_constructors() > 1 else [cases]
        steps = [self._case(i, goal) for i, goal in enumerate(cases)]
        new = smt.And([step.thm.arg(0) for step in steps])
        return kd.prove(smt.Implies(new, pf.thm.arg(1)), by=[pf, *steps])

    def _case(self, i: int, goal) -> kd.Proof:
        """`new -> goal`, where `goal` is the case of the induction for constructor `i`."""
        D = self.domain(0)
        c = D.constructor(i)
        vs = [smt.FreshConst(c.domain(j), _field(D, i, j)) for j in range(c.arity())]
        body = smt.substitute_body(goal, *vs) if vs else goal
        hyps = []
        for _ in range([c.domain(j) for j in range(c.arity())].count(D)):
            hyps.append(body.arg(0))
            body = body.arg(1)
        xs, stmt = _open(body)
        prems, eqs = [], []
        while smt.is_implies(stmt):
            for p in _conjuncts(stmt.arg(0)):
                if smt.is_app(p) and p.decl() == self.decl and p.arg(0).eq(c(*vs)):
                    eqs.append([*vs, *p.children()[1:]])
                    p = self.eqs[c.name()](*eqs[-1]).thm.arg(1)
                prems.append(p)
            stmt = stmt.arg(1)
        if not eqs:
            return kd.prove(smt.Implies(goal, goal))
        solved = _solve(xs, smt.And(prems), stmt)
        case = solved.thm()
        new = _close(
            vs, functools.reduce(lambda q, h: smt.Implies(h, q), hyps[::-1], case)
        )
        l = kd.Lemma(smt.Implies(new, goal))
        l.intro()
        ws = l.fixes() if vs else []
        for _ in hyps:
            l.intro()
        ys = l.fixes() if xs else []
        l.intros()
        put = lambda e: smt.substitute(e, *zip([*vs, *xs], [*ws, *ys]))  # noqa: E731
        by = [self.eqs[c.name()](*map(put, args)) for args in eqs]
        if vs:
            by.append(kd.kernel.specialize(ws, new))
        if solved.vs:
            by.append(kd.kernel.specialize([put(e) for e in solved.new], put(case)))
        l.auto(by=by)
        return l.qed()


_relations: dict[smt.FuncDeclRef, Relation] = {}
