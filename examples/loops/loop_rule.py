"""
Prove things about the loops of a `reflect`ed function, with the annotations outside of the code.

>>> from kdrag.contrib.reflect2 import reflect
>>> @reflect
... def double(n: int) -> int:
...     acc = 0
...     while n > 0:
...         acc, n = acc + 2, n - 1
...     return acc
>>> loop_rule(
...     double,
...     inv=lambda n: n >= 0,
...     post=lambda n, acc, result: result.acc == acc + 2 * n,
...     decreases=lambda n: n,
... )
|= ForAll([n, acc],
       Implies(n >= 0,
               _1(double_loop0(n, acc)) == acc + 2*n))

Each annotation is a function that takes the loop variables it needs, by name. `post` is about the rest of
the loop from any state, not about what was done so far, so there is often little left for `inv` to say.
This is the rule of Tuerk, Local Reasoning about While-Loops, VSTTE 2010.

A loop is a tail-recursive function, so the proofs are by induction on how many steps are left. The induction
hypothesis has the loop itself as its pattern: unfolding the loop once puts the calls for the rest of it in
front of z3, which then uses the hypothesis at each of them and splits on the `if`s by itself.
"""

import inspect
import itertools
import re
from types import SimpleNamespace

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt

_count = itertools.count()


def loop_rule(f, *, post, decreases, inv=lambda: smt.BoolVal(True), by=[], loop=0):
    """
    `|= forall xs. inv(xs) => post(xs, result)` for the loop `f.loops[loop]`, in the order of the
    source, outer before inner. z3 has to show, for one step:
    - inv holds again, and `decreases` was nonnegative and gets smaller
    - if post holds for the rest of the loop, it holds here

    `by` are lemmas for both, a list or a function of the loop variables. `result` has the variables that the
    loop changes. The `i!stop` of `for i in range(...)` is `i_stop`, and the `x!rest` of `for x in xs` is `x_rest`.
    """
    L = _Loop(f, loop, inv, post, by)
    size = L.named(decreases)

    def rank(*xs):  # nonnegative, even if `decreases` is not where the loop ends
        return smt.If(size(*xs) >= 0, size(*xs) + 1, 0)

    main = L.induct(lambda n, *xs: rank(*xs) < n)

    @kd.Theorem(smt.ForAll(L.xs, L.inv(*L.xs), L.post(*L.xs)))
    def rule(l):
        vs = l.fixes()
        l.auto(by=[main(rank(*vs) + 1)])

    return rule


def partial_rule(f, *, post, inv=lambda: smt.BoolVal(True), by=[], loop=0):
    """
    `loop_rule` without `decreases`: `|= forall fuel xs. halts(fuel, xs) => inv(xs) => post(xs, result)`,
    where `halts(fuel, xs)` says that the loop ends in fewer than `fuel` steps.
    """
    L = _Loop(f, loop, inv, post, by)
    n = smt.Int("fuel_")
    name = f"{L.f.name()}_halts{next(_count)}"
    halts = smt.Function(name, n.sort(), *[x.sort() for x in L.xs], smt.BoolSort())

    def ends(t):
        """The body of the loop, with `halts` for the rest of the loop and True where it ends"""
        if smt.is_if(t):
            return smt.If(t.arg(0), ends(t.arg(1)), ends(t.arg(2)))
        return halts(n - 1, *t.children()) if t.decl().eq(L.f) else smt.BoolVal(True)

    halts = kd.define(name, [n, *L.xs], smt.And(n > 0, ends(L.body)))
    return L.induct(halts, lambda n, *xs: [halts.defn(n, *xs)])


def by_name(f, names, fun):
    """`fun`, which takes some of the `names`, as a function of all of them"""
    wants = list(inspect.signature(fun).parameters)
    if unknown := set(wants) - set(names):
        raise TypeError(
            f"{f} has no variable {', '.join(unknown)}, only {', '.join(names)}"
        )

    def positional(*xs):
        given = dict(zip(names, xs))
        return fun(**{x: given[x] for x in wants})

    return positional


class _Loop:
    """A loop with its annotations as functions of all its variables, in order"""

    def __init__(self, f, k, inv, post, by):
        self.f = f.loops[k]
        self.names = [re.sub(r"\W+", "_", str(p)).strip("_") for p in f.loop_params[k]]
        self.xs = [smt.Const(x, p.sort()) for x, p in zip(self.names, f.loop_params[k])]
        self.body = smt.substitute_body(self.f.defn.thm, *self.xs).arg(1)
        self.inv = self.named(inv)
        self.post = lambda *xs: self.named(post, result=self.result(xs))(*xs)
        self.by = self.named(by) if callable(by) else lambda *xs: by

    def named(self, fun, **more):
        """`fun`, which takes some of the loop variables by name, as a function of all of them"""
        fun = by_name(self.f, [*self.names, *more], fun)
        return lambda *xs: fun(*xs, *more.values())

    def result(self, xs):
        """What the loop returns, by name. Where it ends, it returns some of its variables as they are."""
        out = self.f(*xs)
        end = self.body.arg(2)
        if any(end.eq(x) for x in self.xs):
            return SimpleNamespace(**{str(end): out})
        return SimpleNamespace(**{str(x): out[i] for i, x in enumerate(end.children())})

    def induct(self, within, by=lambda n, *xs: []):
        """
        `|= forall n >= 0. forall xs. within(n, xs) => inv(xs) => post(xs, result)`, by induction on n.
        `within(n, xs)` bounds the steps that are left, and `by` are lemmas about it.
        """
        n = smt.Int("n_")  # not the name of a loop variable

        def upto(n):
            hyps = within(n, *self.xs), self.inv(*self.xs)
            # The pattern is what makes z3 use the hypothesis at the calls in the unfolded loop
            loop = self.f(*self.xs)
            return smt.ForAll(self.xs, *hyps, self.post(*self.xs), patterns=[loop])

        @kd.Theorem(smt.ForAll([n], n >= 0, upto(n)))
        def main(l):
            n = l.fix()
            l.intro()
            l.induct(n, using=int_.induct_nat)
            vs = l.fixes()
            l.auto(by=by(smt.IntVal(0), *vs))
            n = l.fix()
            l.intros()
            vs = l.fixes()
            l.intros()
            l.auto(by=[self.f.defn(*vs), *self.by(*vs), *by(n + 1, *vs)])
            l.auto()

        return main
