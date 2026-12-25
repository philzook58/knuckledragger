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

A loop is a tail-recursive function, so the proofs are by induction along its calls, like Isabelle's `f.induct`.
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
    `|= forall xs. inv(xs) => post(xs, result)` for the loop `f.loops[loop]`. z3 has to show, for one step:
    - inv holds again, and `decreases` was nonnegative and gets smaller
    - if post holds for the rest of the loop, it holds here

    `by` are lemmas for both, a list or a function of the loop variables. `result` has the variables that the
    loop changes. The `i!stop` of `for i in range(...)` is `i_stop`, and the `x!rest` of `for x in xs` is `x_rest`.
    """
    L = _Loop(f, loop, inv, post, by)
    size = L.named(decreases)

    def smaller(xs):
        return lambda *ys: smt.And(L.Inv(*ys), 0 <= size(*xs), size(*ys) < size(*xs))

    @kd.Theorem(
        smt.ForAll(L.xs, L.Inv(*L.xs), smt.And(*L.at_calls(L.xs, smaller(L.xs))))
    )
    def dec(l):
        vs = l.fixes()
        l.intros()
        for path, ys in L.calls(vs):  # one at a time is easier for z3
            l.have(
                smt.Implies(path, smaller(vs)(*ys)),
                by=[L.Inv.defn(*vs), L.Inv.defn(*ys), *L.by(*vs)],
            )
        l.auto()

    def rank(*xs):  # nonnegative, even if `decreases` is not where the loop ends
        return smt.If(size(*xs) >= 0, size(*xs) + 1, 0)

    step = L.step()
    n = smt.Int("rank_")  # not the name of a loop variable

    @kd.Theorem(
        smt.ForAll(
            [n], n >= 0, smt.ForAll(L.xs, rank(*L.xs) == n, L.Inv(*L.xs), L.Post(*L.xs))
        )
    )
    def main(l):
        n = l.fix()
        l.intro()
        l.induct(n, using=int_.induct_nat_strong)
        l.fix()
        ih = l.intros()[-1]
        vs = l.fixes()
        l.intros()
        for path, ys in L.calls(vs):
            l.have(
                smt.Implies(path, L.good(*ys)),
                by=[dec(*vs), *_use_ih(ih, rank(*ys), ys)],
            )
        l.auto(by=[step(*vs)])
        l.auto()

    @kd.Theorem(smt.ForAll(L.xs, L.inv(*L.xs), L.post(*L.xs)))
    def rule(l):
        vs = l.fixes()
        l.auto(by=[main(rank(*vs)), L.Inv.defn(*vs), L.Post.defn(*vs)])

    return rule


def partial_rule(f, *, post, inv=lambda: smt.BoolVal(True), by=[], loop=0):
    """
    `loop_rule` without `decreases`: `|= forall fuel xs. halts(fuel, xs) => inv(xs) => post(xs, result)`,
    where `halts(fuel, xs)` says that the loop ends in fewer than `fuel` steps.
    """
    L = _Loop(f, loop, inv, post, by)
    xs, n = L.xs, smt.Int("fuel_")
    name = f"{L.f.name()}_halts{next(_count)}"
    halts = smt.Function(name, n.sort(), *[x.sort() for x in xs], smt.BoolSort())
    halts = kd.define(
        name, [n, *xs], smt.And(n > 0, *L.at_calls(xs, lambda *ys: halts(n - 1, *ys)))
    )
    keep = kd.prove(
        smt.ForAll(xs, L.Inv(*xs), smt.And(*L.at_calls(xs, L.Inv))),
        by=[L.Inv.defn, *L.by(*xs)],
    )
    step = L.step()

    @kd.Theorem(
        smt.ForAll([n], n >= 0, smt.ForAll(xs, halts(n, *xs), L.Inv(*xs), L.Post(*xs)))
    )
    def main(l):
        n = l.fix()
        l.intro()
        l.induct(n, using=int_.induct_nat)
        vs = l.fixes()
        l.auto(by=[halts.defn(smt.IntVal(0), *vs)])
        n = l.fix()
        l.intros()
        vs = l.fixes()
        l.intros()
        l.have(
            smt.And(*L.at_calls(vs, lambda *ys: halts(n, *ys))),
            by=[halts.defn(n + 1, *vs)],
        )
        for here in L.at_calls(vs, L.good):
            l.have(here, by=[keep(*vs)])
        l.auto(by=[step(*vs)])
        l.auto()

    @kd.Theorem(
        smt.ForAll([n], n >= 0, smt.ForAll(xs, halts(n, *xs), L.inv(*xs), L.post(*xs)))
    )
    def rule(l):
        n = l.fix()
        l.intro()
        vs = l.fixes()
        l.auto(by=[main(n), L.Inv.defn(*vs), L.Post.defn(*vs)])

    return rule


class _Loop:
    """A loop with its annotations as functions of all its variables, in order"""

    def __init__(self, f, k, inv, post, by):
        self.f = f.loops[k]
        self.names = [re.sub(r"\W+", "_", str(p)).strip("_") for p in f.loop_params[k]]
        self.xs = [smt.Const(x, p.sort()) for x, p in zip(self.names, f.loop_params[k])]
        self.inv = self.named(inv)
        self.post = lambda *xs: self.named(post, result=self.result(xs))(*xs)
        self.by = self.named(by) if callable(by) else lambda *xs: by
        # Defined predicates, so that z3 looks inside only when it is told to
        i = next(_count)
        self.Inv = kd.define(f"{self.f.name()}_inv{i}", self.xs, self.inv(*self.xs))
        self.Post = kd.define(f"{self.f.name()}_post{i}", self.xs, self.post(*self.xs))
        self.good = lambda *ys: smt.And(self.Inv(*ys), self.Post(*ys))

    def named(self, fun, **more):
        """`fun`, which takes some of the loop variables by name, as a function of all of them"""
        wants = list(inspect.signature(fun).parameters)
        if unknown := set(wants) - set(self.names) - set(more):
            raise TypeError(
                f"{self.f} has no variable {', '.join(unknown)}, only {', '.join(self.names)}"
            )

        def positional(*xs):
            given = dict(zip(self.names, xs)) | more
            return fun(**{x: given[x] for x in wants})

        return positional

    def result(self, xs):
        """What the loop returns, by name. Where it ends, it returns some of its variables as they are."""
        out = self.f(*xs)
        end = self.body(self.xs).arg(2)
        if any(end.eq(x) for x in self.xs):
            return SimpleNamespace(**{str(end): out})
        return SimpleNamespace(**{str(x): out[i] for i, x in enumerate(end.children())})

    def body(self, xs):
        return smt.substitute_body(self.f.defn.thm, *xs).arg(1)

    def calls(self, xs):
        """The condition and the arguments of each call for the rest of the loop"""
        return [(smt.And(*path), ys) for path, ys in _calls(self.f, self.body(xs))]

    def at_calls(self, xs, P):
        return [smt.Implies(path, P(*ys)) for path, ys in self.calls(xs)]

    def step(self):
        """If inv and post hold at each call, then post holds here"""

        @kd.Theorem(
            smt.ForAll(
                self.xs,
                self.Inv(*self.xs),
                smt.And(*self.at_calls(self.xs, self.good)),
                self.Post(*self.xs),
            )
        )
        def step(l):
            vs = l.fixes()
            l.intros()
            lemmas = [
                self.f.defn(*vs),
                self.Inv.defn(*vs),
                self.Post.defn(*vs),
                *self.by(*vs),
            ]
            paths = self.calls(vs)
            for path, ys in paths:  # one at a time is easier for z3
                l.have(
                    smt.Implies(path, self.Post(*vs)),
                    by=[self.Inv.defn(*ys), self.Post.defn(*ys), *lemmas],
                )
            ends = smt.Not(smt.Or(*[path for path, _ in paths]))
            l.have(smt.Implies(ends, self.Post(*vs)), by=lemmas)
            l.auto()

        return step


def _calls(f, t, path=()):
    if smt.is_if(t):
        c, yes, no = t.children()
        yield from _calls(f, c, path)
        yield from _calls(f, yes, (*path, c))
        yield from _calls(f, no, (*path, smt.Not(c)))
    elif smt.is_app(t):
        for x in t.children():
            yield from _calls(f, x, path)
        if t.decl().eq(f):
            yield from _paths(path, t.children())


def _paths(path, ys):
    """One case for each way through the `If`s in the arguments, like the two halves of a binary search"""
    ites = [t for y in ys for t in kd.utils.subterms(y) if smt.is_if(t)]
    if not ites:
        yield path, ys
        return
    # An innermost one, so that its condition has no `If`
    conds = [t.arg(0) for t in ites]
    cond = next(c for c in conds if not any(smt.is_if(t) for t in kd.utils.subterms(c)))
    same = {t.get_id() for t in ites if t.arg(0).eq(cond)}
    for lit, k in ((cond, 1), (smt.Not(cond), 2)):
        yield from _paths((*path, lit), [_choose(y, same, k) for y in ys])


def _choose(t, ites, k):
    """`t` with branch `k` of each of the `ites`"""
    if t.get_id() in ites:
        return _choose(t.arg(k), ites, k)
    if not smt.is_app(t) or t.num_args() == 0:
        return t
    return t.decl()(*[_choose(x, ites, k) for x in t.children()])


def _use_ih(ih, n, xs):
    """The strong induction hypothesis at rank `n` and state `xs`. Left alone, z3 rarely finds `n`."""
    at_n = kd.kernel.specialize([n], ih)
    t = at_n.thm.arg(1)
    while smt.is_implies(t):
        t = t.arg(1)
    return [at_n, kd.kernel.specialize(xs, t)]
