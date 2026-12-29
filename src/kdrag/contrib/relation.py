"""
Inductive relations, from a function that checks evidence.

The evidence is a datatype with a constructor for each rule. Its fields are the evidence of the premises, and
values that the conclusion does not determine. The function says what each rule needs.

>>> from dataclasses import dataclass
>>> from kdrag.contrib.reflect2 import reflect
>>> @dataclass(frozen=True)
... class Refl:
...     pass
>>> @dataclass(frozen=True)
... class Step:
...     k: int
...     d1: "LeEv"
>>> type LeEv = Refl | Step
>>> @reflect
... def check_le(d: LeEv, m: int, n: int) -> bool:
...     match d:
...         case Refl():
...             return m == n
...         case Step(k, d1):
...             return n == k + 1 and check_le(d1, m, k)
>>> check_le(Step(3, Refl()), 3, 4), check_le(Refl(), 3, 4)
(True, False)

The relation says that there is evidence. `intro` has a theorem for each rule, and `of_check` is for evidence
that is at hand.

>>> le = Relation("le", check_le)
>>> le.defn
|= ForAll([m, n], le(m, n) == (Exists(d, check_le(d, m, n))))
>>> le.of_check
|= ForAll([d, m, n], Implies(check_le(d, m, n), le(m, n)))
>>> le.intro.Refl
|= ForAll([m, n], Implies(m == n, le(m, n)))
>>> le.intro.Step
|= ForAll([k, m, n], Implies(And(n == 1 + k, le(m, k)), le(m, n)))

To use that `le(m, n)` holds, give z3 the definitions. It looks at which rule the evidence can be from.

>>> m, n = smt.Ints("m n")
>>> kd.prove(smt.ForAll([n], le(0, n), smt.Or(n == 0, le(0, n - 1))), by=[le.defn, check_le.defn])
|= ForAll(n, Implies(le(0, n), Or(n == 0, le(0, n - 1))))

For induction, state what is to be proved about the evidence, and use `l.induct`.

>>> d = smt.Const("d", LeEv)
>>> l = kd.Lemma(smt.ForAll([d], smt.ForAll([m, n], check_le(d, m, n), m <= n)))
>>> _ = l.induct(l.fix())
>>> _ = l.auto(by=[check_le.defn])  # Refl
>>> _ = l.auto(by=[check_le.defn])  # Step
>>> kd.prove(smt.ForAll([m, n], le(m, n), m <= n), by=[le.defn, l.qed()])
|= ForAll([m, n], Implies(le(m, n), m <= n))

`check` can also be made with `kd.define` and `kd.cond`, and the evidence with `kd.Inductive`.
"""

import types

import kdrag as kd
from kdrag import smt


class Relation(smt.FuncDeclRef):
    """`R(*xs)` says that there is evidence `d` with `check(d, *xs)`."""

    def __init__(self, name: str, check: smt.FuncDeclRef):
        T = check.domain(0)
        if not isinstance(T, smt.DatatypeSortRef):
            raise TypeError(f"the evidence must be a datatype, not {T}")
        (d, *xs), _ = kd.utils.open_binder_unhygienic(check.defn.thm)
        decl = kd.define(name, xs, smt.Exists([d], check(d, *xs)))
        super().__init__(decl.ast, decl.ctx)  # type: ignore[ty:missing-attribute]
        self.check = check
        self.of_check = kd.prove(
            smt.ForAll([d, *xs], check(d, *xs), self(*xs)), by=[self.defn]
        )
        """Evidence that passes the check proves the relation."""
        _relations[check] = self
        self.intro = types.SimpleNamespace()
        """For each rule, that the relation holds if `check` says so for evidence of its premises."""
        for i in range(T.num_constructors()):
            setattr(self.intro, T.constructor(i).name(), self._intro(T, i, xs))

    def _intro(self, T: smt.DatatypeSortRef, i: int, xs) -> kd.Proof:
        c = T.constructor(i)
        names = [T.accessor(i, j).name() for j in range(c.arity())]
        fields = [
            smt.Const(x.removeprefix(f"{c.name()}_"), c.domain(j))
            for j, x in enumerate(names)
        ]
        case = smt.simplify(self.check.defn(c(*fields), *xs).thm.arg(1))
        l = kd.Lemma(smt.ForAll([*fields, *xs], case, self(*xs)))
        vs = l.fixes()
        # z3 would not find the evidence
        d, ys = c(*vs[: len(fields)]), vs[len(fields) :]
        l.auto(by=[self.check.defn(d, *ys), self.of_check(d, *ys)])
        checked = l.qed()
        # The premise `check(d1, ...)` becomes `R(...)`
        premises, defns = [], []
        for p in kd.utils.subterms(case):
            if smt.is_app(p) and p.decl() in _relations:
                R = _relations[p.decl()]
                premises.append((p, R(*p.children()[1:])))
                defns.append(R.defn)
        rest = [v for v in fields if not any(p.arg(0).eq(v) for p, _ in premises)]
        rule = smt.substitute(case, *premises)
        try:
            # Not so for `not check(d1, ...)`, which holds for any `d1` that is wrong
            kd.prove(smt.ForAll([*fields, *xs], case, rule), by=defns)
            thm = smt.ForAll([*rest, *xs], rule, self(*xs))
            return kd.prove(thm, by=[checked, *defns])
        except (kd.kernel.LemmaError, TimeoutError) as e:
            raise TypeError(
                f"`{c}` must use each piece of evidence in one premise, like `check(d1, ...)`,"
                " and not inside of `not`"
            ) from e


_relations: dict[smt.FuncDeclRef, Relation] = {}
"""By their `check`."""
