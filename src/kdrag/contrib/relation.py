"""
Inductive relations, written as Python functions that check evidence.

The function is a `match` on the evidence, its first parameter. Each case is a rule. The patterns name the
evidence of its premises and the values it needs, and the other parameters can be matched along with it.

>>> @relation
... def le(d, m: int, n: int) -> bool:
...     match d:
...         case le.Refl() if m == n:
...             return True
...         case le.Step(k, d1) if n == k + 1:
...             return le(d1, m, k)
...         case _:
...             return False

`relation` makes the dataclass `le.Refl` and so on for the rules and `reflect`s the function as it is written.
The function still runs. Evidence is a Python value, which it checks.

>>> le(le.Step(3, le.Refl()), 3, 4), le(le.Refl(), 3, 4)
(True, False)

The type of a field is that of the parameter it is passed to. If it is not passed to one, say it at the start
of the case, like `k: int`.

Without the evidence, `le(m, n)` says that there is some. `intro` has a theorem for each rule: the case as it
is written, but about that.

>>> le.holds.defn
|= ForAll([m, n], le.holds(m, n) == (Exists(d, le(d, m, n))))
>>> le.intro.Step
|= ForAll([k, m, n],
       Implies(And(n == 1 + k, le.holds(m, k)),
               le.holds(m, n)))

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
"""

import ast
import dataclasses
import functools
import inspect
import operator
import textwrap
import types
import typing

import kdrag as kd
from kdrag import smt
from kdrag.contrib.reflect2 import Reflected, _lower, _Reflector


class _Rules(_Reflector):
    """Reflect the relation `R`, where `R.Rule` is the dataclass of that rule."""

    def __init__(self, f: types.FunctionType, rules: dict[str, type]):
        super().__init__(f)
        self.rules = rules

    def value(self, e, env):
        match e:
            case ast.Attribute(ast.Name(R), rule) if R == self.fun.name:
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


def _rules(f: types.FunctionType) -> dict[str, list[tuple[str, object]]]:
    """The fields of each rule, with their types. The type of the evidence itself is a string."""
    # The function's own cell is still empty
    cells = zip(f.__code__.co_freevars, f.__closure__ or ())
    scope = f.__globals__ | {
        x: cell.cell_contents for x, cell in cells if x != f.__name__
    }
    own = [f"{f.__name__}_ev", *_hints(f, scope)]
    rules = {}
    for case in ast.walk(ast.parse(textwrap.dedent(inspect.getsource(f)))):
        match case:
            case ast.match_case(ast.MatchClass(ast.Attribute(ast.Name(R), rule), ps)):
                pass
            case ast.match_case(
                ast.MatchSequence(
                    [ast.MatchClass(ast.Attribute(ast.Name(R), rule), ps), *_]
                )
            ):
                pass
            case _:
                continue
        if R != f.__name__ or rule in rules:
            raise SyntaxError(f"`{R}.{rule}` must be a new rule of `{f.__name__}`")
        types = {}
        for node in ast.walk(case):
            match node:
                case ast.AnnAssign(ast.Name(x), t, None):
                    types[x] = eval(ast.unparse(t), scope)
                case ast.Call(ast.Name(g), args):
                    params = own if g == f.__name__ else _hints(scope.get(g), scope)
                    for arg, t in zip(args, params):
                        if isinstance(arg, ast.Name):
                            types.setdefault(arg.id, t)
        names = [ast.unparse(p) for p in ps]
        for x in names:
            if x not in types:
                raise SyntaxError(
                    f"cannot tell the type of `{x}` in `{rule}`;"
                    " start the case with its type, like `m: int`"
                )
        rules[rule] = [(x, types[x]) for x in names]
    return rules


def relation(f: types.FunctionType) -> "Relation":
    """Define the relation whose evidence `f` checks."""
    name = f"{f.__name__}_ev"
    rules = _rules(f)
    if all(any(t == name for _, t in fields) for fields in rules.values()):
        raise TypeError(f"`{f.__name__}` never holds: each rule has it as a premise")
    classes = {
        rule: dataclasses.make_dataclass(rule, fields, frozen=True, module=f.__module__)
        for rule, fields in rules.items()
    }
    union = functools.reduce(operator.or_, classes.values())
    evidence = typing.TypeAliasType(name, union)  # type: ignore[ty:invalid-type-form, ty:mismatched-type-alias-name]
    d = {inspect.getfullargspec(f).args[0]: evidence}
    f.__annotations__ = d | f.__annotations__ | d  # first, whatever it was
    return Relation(_Rules(f, classes).define(), evidence, classes)


class Relation(Reflected):
    """The function that checks evidence, and that there is some."""

    if typing.TYPE_CHECKING:  # `R.Rule` is the dataclass of a rule

        def __getattr__(self, rule: str) -> typing.Any: ...

    def __init__(self, check: Reflected, evidence, classes: dict[str, type]):
        super().__init__(check.__wrapped__, check.decl, check.loops, check.loop_params)  # type: ignore[ty:missing-attribute]
        self.evidence = evidence
        """The type of the evidence, a union of a dataclass for each rule."""
        for rule, c in classes.items():
            setattr(self, rule, c)
        (d, *xs), app = kd.utils.open_binder_unhygienic(check.defn.thm)
        checks = app.arg(0)
        self.holds = kd.define(f"{check.name()}.holds", xs, smt.Exists([d], checks))
        """There is evidence."""
        self.holds_intro = kd.prove(
            smt.ForAll([d, *xs], checks, self.holds(*xs)), by=[self.holds.defn]
        )
        _relations[check.decl] = self
        T = self.domain(0)
        assert isinstance(T, smt.DatatypeSortRef)
        self.intro = types.SimpleNamespace(
            **{
                rule: self._intro(T.constructor(i), xs)
                for i, rule in enumerate(classes)
            }
        )
        """For each rule, that the relation holds if the case for it does."""

    def __call__(self, *args):
        if len(args) == self.arity() - 1:
            args = [_lower(x, self.domain(i + 1)) for i, x in enumerate(args)]
            return self.holds(*args)
        return super().__call__(*args)

    def prove(self, d, *args) -> kd.Proof:
        """The proof of `self(*args)` that the evidence `d` describes, by the theorem of each rule."""
        d, *args = self.term(d, *args).children()
        rule = getattr(self.intro, d.decl().name(), None)
        if rule is None:
            raise TypeError(f"{d} is not evidence from a rule of `{self}`")
        # The case, with variables: the evidence can be large, and the case can be false
        inst = [(smt.FreshConst(x.sort()), x) for x in [*d.children(), *args]]
        vs, n = [v for v, _ in inst], d.num_args()
        case = smt.simplify(self.defn(d.decl()(*vs[:n]), *vs[n:]).thm.arg(1))
        calls = [
            p
            for p in kd.utils.subterms(case)
            if smt.is_app(p) and p.decl() in _relations
        ]
        # First what it says without the premises about relations, from the definitions
        needs = smt.substitute(case, *[(p, smt.BoolVal(True)) for p in calls], *inst)
        defns, todo = {}, [needs]
        while todo:
            for f in kd.utils.defined_decls(todo.pop()):
                if f not in defns:
                    defns[f] = kd.definitions.defns[f]
                    todo.append(defns[f].body)
        goal = self.holds(*args)
        try:
            by = [kd.kernel.prove(needs, by=[defn.ax for defn in defns.values()])]
        except kd.kernel.LemmaError as e:
            raise kd.kernel.LemmaError(
                f"`{d.decl()}` does not prove {goal}, since it needs {needs}"
            ) from e
        for p in calls:
            d1, *xs = [smt.substitute(x, *inst) for x in p.children()]
            by.append(_relations[p.decl()].prove(d1, *map(smt.simplify, xs)))
        rest = [x for v, x in inst if not any(p.arg(0).eq(v) for p in calls)]
        return kd.prove(goal, by=[rule(*rest), *by])

    def _intro(self, c: smt.FuncDeclRef, xs) -> kd.Proof:
        names = [x.name for x in dataclasses.fields(getattr(self, c.name()))]
        fields = [smt.Const(x, c.domain(i)) for i, x in enumerate(names)]
        case = smt.simplify(self.defn(c(*fields), *xs).thm.arg(1))
        l = kd.Lemma(smt.ForAll([*fields, *xs], case, self.holds(*xs)))
        vs = l.fixes()
        # z3 would not find the evidence
        args = c(*vs[: len(fields)]), *vs[len(fields) :]
        l.auto(by=[self.defn(*args), self.holds_intro(*args)])
        checked = l.qed()
        # The premise `R(d1, ...)` becomes `R(...)`
        premises, defns = [], []
        for p in kd.utils.subterms(case):
            if smt.is_app(p) and p.decl() in _relations:
                R = _relations[p.decl()]
                premises.append((p, R.holds(*p.children()[1:])))
                defns.append(R.holds.defn)
        rest = [v for v in fields if not any(p.arg(0).eq(v) for p, _ in premises)]
        rule = smt.substitute(case, *premises)
        try:
            # Not so for `not R(d1, ...)`, which any wrong `d1` is evidence for
            kd.prove(smt.ForAll([*fields, *xs], case, rule), by=defns)
            thm = smt.ForAll([*rest, *xs], rule, self.holds(*xs))
            return kd.prove(thm, by=[checked, *defns])
        except (kd.kernel.LemmaError, TimeoutError) as e:
            raise TypeError(
                f"`{c}` must use each piece of evidence in one premise, like `R(d1, ...)`,"
                " and not inside of `not`"
            ) from e


_relations: dict[smt.FuncDeclRef, Relation] = {}
