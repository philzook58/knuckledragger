"""
Inductive relations from named inference rules.

The parameters of a rule are its variables, with their types. It returns the conclusion and the premises.

>>> le = InductiveRelation("le", int, int)
>>> @le.rule
... def Refl(n: int):
...     return Rule(le(n, n))
>>> @le.rule
... def Step(m: int, n: int):
...     return Rule(le(m, n + 1), premises=[le(m, n)])

`intro` has the rules as theorems.

>>> le.intro.Step
|= ForAll([m, n], Implies(le(m, n), le(m, n + 1)))

`induct` does induction on a hypothesis, and `cases` only asks which rule was the last. Both leave a goal
for each rule that can have that conclusion, and `case` goes to one of them by its name.

>>> m, n = smt.Ints("m n")
>>> l = kd.Lemma(smt.ForAll([m, n], le(m, n), m <= n))
>>> _ = l.fixes()
>>> h = l.intro()
>>> le.induct(l, on=h)
[Refl, Step]
>>> with l.case(le.rules.Step):
...     print(l.top_goal().goal)
...     _ = l.auto()
ForAll([m, n],
       Implies(le(m, n), Implies(m <= n, m <= n + 1)))
>>> _ = l.auto()
>>> l.qed()
|= ForAll([m, n], Implies(le(m, n), m <= n))

A premise can be any formula, but the relation itself can only be a premise of its own, not a part of one.

>>> odd = InductiveRelation("odd", int)
>>> @odd.rule
... def Next(n: int):
...     return Rule(odd(n + 1), premises=[smt.Not(odd(n))])
Traceback (most recent call last):
    ...
TypeError: `odd` is inside of the premise Not(odd(n)) of `Next`. ...

A relation is complete when it is first used outside of its rules. It is defined by derivation trees. The
constructor for a rule has the variables and a tree for each premise that is an inductive relation. That is
a certificate, which `check` checks.

>>> le.defn
|= ForAll([x0, x1], le(x0, x1) == (Exists(tree, le.check(tree, x0, x1))))
>>> refl, step = le.tree.Refl, le.tree.Step
>>> kd.prove(le.check(step(3, 3, refl(3)), 3, 4), by=[le.check.defn])
|= le.check(Step(3, 3, Refl(3)), 3, 4)
"""

import dataclasses
import types
import typing
from typing import Any
from collections.abc import Sequence

import kdrag as kd
from kdrag import smt


@dataclasses.dataclass(eq=False)
class Rule:
    """An inference rule. `InductiveRelation.rule` adds the name and the variables."""

    head: smt.BoolRef
    premises: Sequence[smt.BoolRef] = ()
    name: str = ""
    vars: Sequence[smt.ExprRef] = ()

    def __repr__(self):
        return self.name or f"Rule({self.head}, {self.premises})"


class InductiveRelation(smt.FuncDeclRef):
    """The least relation that is closed under its rules."""

    def __init__(self, name: str, *domain):
        decl = smt.Function(name, *domain, smt.BoolSort())
        super().__init__(decl.ast, decl.ctx)
        self._rules: list[Rule] = []
        self._in_rule = self._complete = False

    def __call__(self, *args):
        if not self._in_rule:
            self._define()
        return super().__call__(*args)

    def rule(self, f: types.FunctionType) -> Rule:
        """Add the rule that `f` returns, with the name and the parameters of `f`."""
        name = f.__name__
        if self._complete:
            raise TypeError(f"`{name}` comes after `{self}` was already used")
        hints = typing.get_type_hints(f, include_extras=True)
        args = f.__code__.co_varnames[: f.__code__.co_argcount]
        if missing := [x for x in args if x not in hints]:
            raise TypeError(f"annotate {missing} of `{name}` with their types")
        vs = [smt.Const(x, hints[x]) for x in args]
        self._in_rule = True
        try:
            r = f(*vs)
        finally:
            self._in_rule = False
        prems = [r.premises] if isinstance(r.premises, smt.ExprRef) else r.premises
        prems = [q for p in prems for q in _conjuncts(p)]
        if r.head.decl() != self:
            raise TypeError(f"the conclusion of `{name}` is not `{self}(...)`")
        for p in prems:
            inside = p.children() if smt.is_app(p) and p.decl() == self else [p]
            if any(self in _decls(e) for e in inside):
                raise TypeError(
                    f"`{self}` is inside of the premise {p} of `{name}`. It can only be a premise"
                    " of its own. Split an `Or` into two rules, and make the variable of an"
                    " `Exists` a parameter of the rule"
                )
        self._rules.append(Rule(r.head, prems, name, vs))
        return self._rules[-1]

    # What is proved about the rules. Using any of it completes the relation

    @property
    def rules(self) -> types.SimpleNamespace:
        """The rules by name, as labels for `l.case`."""
        self._define()
        return types.SimpleNamespace(**{r.name: r for r in self._rules})

    @property
    def intro(self) -> types.SimpleNamespace:
        """The theorem for each rule, by name."""
        self._define()
        return self._intro

    @property
    def induction(self) -> kd.Proof:
        """What holds for the conclusion of each rule, if it holds for the premises, holds for all."""
        self._define()
        return self._induction

    @property
    def tree(self) -> smt.DatatypeSortRef:
        """The sort of derivation trees."""
        self._define()
        return self._tree

    @property
    def check(self) -> smt.FuncDeclRef:
        """Is this a derivation of `self(*xs)`?"""
        self._define()
        return self._check

    @property
    def of_check(self) -> kd.Proof:
        """What has a derivation holds."""
        self._define()
        return self._of_check

    def _define(self) -> None:
        if self._complete:
            return
        if all(any(p.decl() == self for p in _apps(r)) for r in self._rules):
            raise TypeError(f"`{self}` needs a rule that does not have it as a premise")
        self._complete = True
        _relations[self] = self
        Tree = kd.Inductive(f"{self}.tree")
        for r in self._rules:
            children = [
                _relations[p.decl()] for p in _apps(r) if p.decl() in _relations
            ]
            Tree.declare(
                r.name,
                *[(f"{r.name}_{v}", v.sort()) for v in r.vars],
                *[
                    (f"{r.name}_premise{i}", Tree if R is self else R.tree)
                    for i, R in enumerate(children)
                ],
            )
        self._tree = T = Tree.create()
        tree = smt.Const("tree", T)
        xs = [smt.Const(f"x{i}", self.domain(i)) for i in range(self.arity())]
        self._check = smt.Function(f"{self}.check", T, *[x.sort() for x in xs], bool)
        body = smt.BoolVal(False)
        for i, r in reversed(list(enumerate(self._rules))):
            fields = [T.accessor(i, j)(tree) for j in range(T.constructor(i).arity())]
            body = smt.If(T.recognizer(i)(tree), self._checks(r, fields, xs), body)
        self._check = kd.define(f"{self}.check", [tree, *xs], body)
        holds = smt.Exists([tree], self._check(tree, *xs))
        kd.define(self.name(), xs, holds)
        self._of_check = kd.prove(
            smt.ForAll([tree, *xs], self._check(tree, *xs), self(*xs)), by=[self.defn]
        )
        self._intro = types.SimpleNamespace(
            **{r.name: self._prove_intro(i) for i, r in enumerate(self._rules)}
        )
        self._induction = self._prove_induction()

    def _checks(self, r: Rule, fields, xs) -> smt.BoolRef:
        """What `check` says about the tree for `r` with these fields."""
        inst = list(zip(r.vars, fields))
        trees = iter(fields[len(inst) :])
        eqs = [smt.Eq(x, a) for x, a in zip(xs, r.head.children())]
        prems = []
        for p in r.premises:
            R = _relation(p)
            prems.append(R._check(next(trees), *p.children()) if R is not None else p)
        return smt.substitute(smt.And(*eqs, *prems), *inst)

    def _check_eq(self, i: int, fields, xs) -> kd.Proof:
        """`check` of the constructor for a rule."""
        t = self._tree.constructor(i)(*fields)
        thm = smt.Eq(self._check(t, *xs), self._checks(self._rules[i], fields, xs))
        return kd.prove(thm, by=[self._check.defn(t, *xs)])

    def _prove_intro(self, i: int) -> kd.Proof:
        r = self._rules[i]
        l = kd.Lemma(_forall(r.vars, [*r.premises, r.head]))
        vs = list(l.fixes()) if r.vars else []
        l.intros()
        trees, facts = [], []
        for p in r.premises:
            if (R := _relation(p)) is not None:
                args = [smt.substitute(a, *zip(r.vars, vs)) for a in p.children()]
                t = smt.Const("tree", R._tree)
                ex = smt.Exists([t], smt.Implies(R(*args), R._check(t, *args)))
                (t,), pf = kd.kernel.obtain(ex)
                trees.append(t)
                facts.append(kd.kernel.modus(pf, kd.prove(ex, by=[R.defn(*args)])))
        xs = [smt.substitute(a, *zip(r.vars, vs)) for a in r.head.children()]
        eq = self._check_eq(i, [*vs, *trees], xs)
        l.auto(by=[eq, self._of_check(eq.thm.arg(0).arg(0), *xs), *facts])
        return l.qed()

    def _prove_induction(self) -> kd.Proof:
        T = self._tree
        xs = [smt.Const(f"x{i}", self.domain(i)) for i in range(self.arity())]
        P: Any = smt.Const("P", smt.ArraySort(*[x.sort() for x in xs], smt.BoolSort()))

        def case(r: Rule) -> smt.BoolRef:
            steps = []
            for p in r.premises:
                steps += [p, P[*p.children()]] if _relation(p) is self else [p]
            return _forall(r.vars, [*steps, P[*r.head.children()]])

        cases = [case(r) for r in self._rules]
        l = kd.Lemma(smt.ForAll([P], smt.And(cases), smt.ForAll(xs, self(*xs), P[*xs])))
        P1: Any = l.fix()
        cases = [smt.substitute(c, (P, P1)) for c in cases]
        l.intro()
        tree = smt.Const("tree", T)
        l.have(smt.ForAll([tree], smt.ForAll(xs, self._check(tree, *xs), P1[*xs])))
        with l:
            l.induct(l.fix())
            for i, r in enumerate(self._rules):
                fields = list(l.fixes()) if T.constructor(i).arity() else []
                ihs = l.intros()
                ys = l.fixes()
                l.intro()
                inst = list(zip(r.vars, fields))
                trees, ihs = iter(fields[len(inst) :]), iter(ihs)
                by = [self._check_eq(i, fields, ys)]
                if r.vars:
                    by.append(kd.kernel.specialize(fields[: len(inst)], cases[i]))
                for p in r.premises:
                    if (R := _relation(p)) is not None:
                        args = [smt.substitute(a, *inst) for a in p.children()]
                        by.append(R._of_check(next(trees), *args))
                        if R is self:
                            by.append(kd.kernel.specialize(args, next(ihs)))
                l.auto(by=by)
        ys = l.fixes()
        l.intro()
        l.auto(by=[self.defn(*ys)])
        return l.qed()

    # Tactics

    def induct(
        self,
        l: kd.tactics.ProofState,
        on: smt.BoolRef | int,
        generalizing: Sequence[smt.ExprRef] = (),
    ) -> list[Rule]:
        """
        Induction on the derivation of the hypothesis `on`, like `induction h generalizing x` in Lean.

        The variables among the arguments of `on` are different in the induction hypotheses, and so are
        those in `generalizing`. The hypotheses about any of them become part of the goal. Every other
        argument stays what it is. Returns the rules that have a goal.
        """
        return self._split(l, on, generalizing, True)

    def cases(self, l: kd.tactics.ProofState, on: smt.BoolRef | int) -> list[Rule]:
        """
        A goal for each rule that `on` can be the conclusion of, like `inversion` in Rocq.

        Returns those rules. If there are none, the goal is proved.
        """
        return self._split(l, on, (), False)

    def auto(self, l: kd.tactics.ProofState, by: Sequence[kd.Proof] = (), **kwargs):
        """`l.auto` for each rule that still has a goal, with the theorem for that rule and `by`."""
        while not l.is_done() and (r := l.top_goal().label) in self._rules:
            l.auto(by=[getattr(self.intro, r.name), *by], **kwargs)

    def _split(self, l, on, generalizing, ih: bool) -> list[Rule]:
        goalctx = l.top_goal()
        _, h = goalctx.ctx_find(on)
        if _relation(h) is not self:
            raise ValueError(f"{h} is not `{self}(...)`")
        args = h.children()
        # The arguments that are variables can change. The others give equations
        change: dict[int, smt.ExprRef] = {}
        for j, a in enumerate(args):
            is_var = any(a.eq(v) for v in goalctx.sig)
            if is_var and not any(a.eq(b) for b in change.values()):
                change[j] = a
        generalizing = [
            v for v in generalizing if not any(v.eq(a) for a in change.values())
        ]
        moving = [*change.values(), *generalizing]
        deps = [
            k for k in goalctx.ctx if not k.eq(h) and any(_occurs(v, k) for v in moving)
        ]
        concl = goalctx.goal
        for k in [*reversed(deps), h]:
            l.revert(l.top_goal().ctx_find(k)[0])
        target = l.top_goal().goal

        def motive(xs, gens) -> tuple[list, list]:
            """Equations for `self(*xs)`, and the hypotheses with the conclusion after them."""
            inst = [(a, xs[j]) for j, a in change.items()] + [*zip(generalizing, gens)]

            def put(e):
                return smt.substitute(e, *inst)

            eqs = [
                (x, put(a)) for j, (x, a) in enumerate(zip(xs, args)) if j not in change
            ]
            return eqs, [*map(put, deps), put(concl)]

        gens = [smt.FreshConst(v.sort(), _stem(v)) for v in generalizing]
        xs = [smt.FreshConst(a.sort(), "x") for a in args]
        eqs, chain = motive(xs, gens)
        # The induction principle at this motive, with one premise in `olds` for each rule
        P = smt.Lambda(xs, _forall(gens, [*[x == a for x, a in eqs], *chain], raw=True))
        inst = kd.kernel.instan([P], self._induction)
        reduced: Any = kd.rewrite.beta(inst.thm)
        thm = kd.prove(reduced, by=[inst])

        new, facts, rules = [], [], []
        olds = thm.thm.arg(0)
        olds = olds.children() if len(self._rules) > 1 else [olds]
        for r, old in zip(self._rules, olds):
            case, pf = self._case(r, old, motive, generalizing, ih)
            facts.append(pf)
            if case is not None:
                new.append(case)
                rules.append(r)
        # `thm` at the arguments that `on` had
        whole = thm.thm.arg(1)
        at = [kd.kernel.specialize(args, whole)]
        if gens:
            at.append(kd.kernel.specialize(generalizing, at[0].thm.arg(1).arg(1)))
        l.apply(kd.prove(smt.Implies(smt.And(new), target), by=[thm, *facts, *at]))
        goalctx = l.pop_goal()
        l.push_goals(
            *[goalctx._replace(goal=g, label=r) for g, r in zip(new[::-1], rules[::-1])]
        )
        if not new:
            l.add_lemma(kd.prove(smt.BoolVal(True)))
        return rules

    def _case(self, r: Rule, old, motive, generalizing, ih: bool):
        """The goal for `r`, without the equations that can be solved, and a proof that it gives `old`."""
        vs = [smt.FreshConst(v.sort(), str(v)) for v in r.vars]
        gens = [smt.FreshConst(v.sort(), _stem(v)) for v in generalizing]
        head, *prems = [
            smt.substitute(e, *zip(r.vars, vs)) for e in (r.head, *r.premises)
        ]
        eqs, chain = motive(head.children(), gens)
        solved = _unify(eqs, [*vs, *gens])
        if solved is None:
            return None, kd.prove(old)
        subst, eqs = solved

        def put(e):
            return smt.substitute(e, *subst)

        steps = [smt.Eq(a, b) for a, b in eqs]
        hyps = []  # the induction hypotheses, and where they are in `old`
        n = 0
        for p in prems:
            steps.append(put(p))
            n += 1
            if _relation(p) is self:
                n += 1
                if not ih:
                    continue
                gens1 = [smt.FreshConst(v.sort(), _stem(v)) for v in generalizing]
                eqs1, chain1 = motive(p.children(), gens1)
                solved = _unify([(put(a), put(b)) for a, b in eqs1], [])
                if solved is not None:  # else it is about no derivation here
                    eqs1 = [smt.Eq(a, b) for a, b in solved[1]]
                    steps.append(_forall(gens1, [*eqs1, *map(put, chain1)]))
                    hyps.append((n - 1, steps[-1]))
        gone = [v for v, _ in subst]
        free = [v for v in [*vs, *gens] if not any(v.eq(x) for x in gone)]
        case = _forall(free, [*steps, *map(put, chain)])

        # `case` gives `old`: first each new induction hypothesis from the old one, then `case` at them
        l = kd.Lemma(smt.Implies(case, old))
        l.intro()
        new = list(l.fixes()) if vs else []
        old_steps = l.intros()
        if gens:
            new += l.fixes()
            l.intros()

        def at(e):
            return smt.substitute(e, *zip([*vs, *gens], new))

        for j, hyp in hyps:
            l.have(at(hyp))
            with l:
                if generalizing:
                    ts = l.fixes()
                    l.intros()
                    l.auto(by=[kd.kernel.specialize(ts, old_steps[j])])
                else:
                    l.auto()
        l.auto(by=[kd.kernel.specialize([at(v) for v in free], case)] if free else [])
        return case, l.qed()


_relations: dict[smt.FuncDeclRef, InductiveRelation] = {}
"""The complete relations."""


def _apps(r: Rule) -> list[smt.BoolRef]:
    return [p for p in r.premises if smt.is_app(p)]


def _conjuncts(e) -> list[smt.BoolRef]:
    if smt.is_and(e):
        return [x for c in e.children() for x in _conjuncts(c)]
    return [e if isinstance(e, smt.ExprRef) else smt.BoolVal(e)]


def _decls(e: smt.ExprRef) -> set[smt.FuncDeclRef]:
    return {t.decl() for t in kd.utils.subterms(e, into_binder=True) if smt.is_app(t)}


def _occurs(v: smt.ExprRef, e: smt.ExprRef) -> bool:
    return v.decl() in _decls(e)


def _stem(v: smt.ExprRef) -> str:
    return str(v).split("!")[0]


def _forall(vs: Sequence[smt.ExprRef], steps: Sequence, raw=False) -> smt.BoolRef:
    """`ForAll(vs, *steps)`, without the numbers of fresh constants in the names unless `raw`."""
    body = steps[-1]
    for step in reversed(steps[:-1]):
        body = smt.Implies(step, body)
    if not vs:
        return body
    named: list[smt.ExprRef] = []
    for v in vs:
        x = smt.Const(_stem(v), v.sort())
        clash = _occurs(x, body) or any(x.eq(y) for y in named)
        named.append(v if raw or clash else x)
    return smt.RawForAll(named, smt.substitute(body, *zip(vs, named)))


def _unify(eqs: list, free: list[smt.ExprRef]):
    """
    Solve equations for the variables `free`, with constructors taken apart.

    Gives the substitution and the equations that are left, or None if an equation is false.
    """
    subst: list[tuple[smt.ExprRef, smt.ExprRef]] = []
    todo, left = list(eqs), []
    while todo:
        a, b = todo.pop(0)
        for v, t in [(a, b), (b, a)]:
            if any(v.eq(x) for x in free) and not _occurs(v, t):
                at = (v, t)
                subst = [(x, smt.substitute(e, at)) for x, e in subst] + [at]
                todo = [
                    (smt.substitute(x, at), smt.substitute(y, at))
                    for x, y in [*left, *todo]
                ]
                left = []
                free = [x for x in free if not x.eq(v)]
                break
        else:
            if smt.is_constructor(a) and smt.is_constructor(b) and a.decl() == b.decl():
                todo = [*zip(a.children(), b.children()), *todo]
                continue
            eq = smt.simplify(smt.Eq(a, b))
            if smt.is_false(eq):
                return None
            if not smt.is_true(eq):
                left.append((a, b))
    return subst, left


def _relation(p: smt.ExprRef) -> InductiveRelation | None:
    return _relations.get(p.decl()) if smt.is_app(p) else None
