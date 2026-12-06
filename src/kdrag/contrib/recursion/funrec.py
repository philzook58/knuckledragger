"""
Recursive functions through approximations.

By induction on `n`, some `F` satisfies the equation wherever the measure is below `n`.
`kernel.choose` picks such an `Fs(n)` for every `n`, which is the only trusted step.
By induction again, the approximations agree, and `f(xs) := Fs(measure(xs) + 1)(xs)`
satisfies the equation everywhere. With `axiom=True` the equation is asserted instead.
"""

from typing import Any, Callable, Sequence

import kdrag as kd
import kdrag.smt as smt


def define_rec(
    name: str,
    xs: list[smt.ExprRef],
    retsort: smt.SortRef,
    body: Callable[[Any], smt.ExprRef],
    measure: smt.ArithRef,
    by: Sequence[kd.kernel.Proof] = (),
    axiom: bool = False,
) -> smt.FuncDeclRef:
    """
    Define `name(xs)` as the function `f` with `f(xs) == body(f)`, without new axioms.
    `body` takes the function and may only call it. Recursive calls must decrease `measure`,
    an integer term in `xs`, and keep it nonnegative: z3 proves that `body(g)` only reads `g`
    at arguments `ys` with `0 <= measure(ys) < measure(xs)` (`by` gives hints).
    The equation is registered as `f.defn`. `axiom=True` asserts it after that check,
    which is about ten times faster. The proof shows that such an `f` exists.

    >>> n = smt.Int("n")
    >>> fact = define_rec("rec_fact", [n], smt.IntSort(), lambda fact: smt.If(n <= 0, 1, n * fact(n - 1)), n)
    >>> fact.defn
    |= ForAll(n, rec_fact(n) == If(n <= 0, 1, n*rec_fact(n - 1)))
    >>> kd.prove(fact(3) == 6, by=[fact.defn(i) for i in range(4)])
    |= rec_fact(3) == 6
    """
    if not all(smt.is_const(x) for x in xs) or len(set(xs)) != len(xs) or not xs:
        raise ValueError("Arguments must be distinct constants", xs)
    if measure.sort() != smt.IntSort():
        raise ValueError("The measure must be an integer", measure)
    rel = smt.ArraySort(*[x.sort() for x in xs], retsort)
    g, h, F = [smt.FreshConst(rel, prefix=p) for p in "ghF"]
    n, a = smt.FreshConst(smt.IntSort(), prefix="n"), smt.FreshConst(smt.IntSort())
    ys = [smt.FreshConst(x.sort(), prefix=x.decl().name()) for x in xs]

    def at(e, zs):
        return smt.substitute(e, *zip(xs, zs))

    def below(zs):  # a call at zs is allowed from xs
        return smt.And(at(measure, zs) >= 0, at(measure, zs) < measure)

    try:
        respects = kd.prove(
            smt.RawForAll(
                [*xs, g, h],
                smt.Implies(
                    smt.RawForAll(ys, smt.Implies(below(ys), g(*ys) == h(*ys))),
                    smt.Eq(body(g), body(h)),
                ),
            ),
            by=by,
        )
    except (kd.kernel.LemmaError, TimeoutError) as e:
        raise ValueError(
            f"Could not prove that the recursive calls of {name} decrease {measure}"
        ) from e
    if axiom:
        f = smt.Function(name, *[x.sort() for x in xs], retsort)
        if f in kd.kernel.defns:  # a second equation for f could be unsound
            raise ValueError("Redefining function", f)
        # body of an array, as in the check
        return kd.define(name, xs, kd.rewrite.beta(body(smt.Lambda(xs, f(*xs)))))

    def solves(F, n):  # F satisfies the equation where the measure is below n
        return smt.RawForAll(xs, smt.Implies(measure < n, smt.Eq(F(*xs), body(F))))

    # Approximations exist, by induction on n
    l = kd.Lemma(smt.RawForAll([n], smt.Exists([F], solves(F, n))))
    l.induct(l.fix())
    # n ≤ 0 going down, and 0: nothing is below, so body(h) for any h will do
    for case in ["down", "0"]:
        if case == "down":
            l.fix()
            l.intro()
            l.intro()
        W = smt.Lambda(xs, body(h))
        l.exists(W)
        zs = l.fixes()
        l.intro()
        l.auto(by=[respects(*zs, W, h)])
    # n ≥ 0 going up: extend F by one level of the equation
    n0 = l.fix()
    l.intro()
    F0, solves_F0 = l.obtain(l.intro())
    assert isinstance(F0, smt.ExprRef)
    W = smt.Lambda(xs, smt.If(measure < n0, F0(*xs), body(F0)))
    l.exists(W)
    zs = l.fixes()
    l.intro()
    l.specialize(solves_F0, *zs)
    l.auto(by=[respects(*zs, W, F0)])
    [Fs], spec = kd.kernel.choose(l.qed())

    # The approximations agree with Fs(measure + 1), by induction on n
    def canon(*zs):
        return Fs(at(measure, zs) + 1)(*zs)

    l = kd.Lemma(
        smt.RawForAll(
            [n],
            smt.RawForAll(
                xs,
                smt.Implies(
                    measure < n,
                    smt.RawForAll(
                        [a], smt.Implies(measure < a, Fs(a)(*xs) == canon(*xs))
                    ),
                ),
            ),
        )
    )
    l.induct(l.fix())
    for case in ["down", "0", "up"]:
        if case != "0":  # open n, its bound and the induction hypothesis
            l.fix()
            l.intro()
            ih = l.intro()
        zs = l.fixes()
        l.intro()
        a0 = l.fix()
        l.intro()
        m = at(measure, zs)
        if case == "up":  # below zs, both agree with canon by the hypothesis
            l.have(
                at(
                    smt.RawForAll(
                        ys, smt.Implies(below(ys), Fs(a0)(*ys) == Fs(m + 1)(*ys))
                    ),
                    zs,
                )
            )
            ws = l.fixes()
            l.intro()
            l.specialize(ih, *ws)
            l.auto()
        # both are body of an approximation, which agree below zs
        l.auto(by=[spec(a0)(*zs), spec(m + 1)(*zs), respects(*zs, Fs(a0), Fs(m + 1))])
    agree = l.qed()
    # Name the canonical approximation, and register the equation as its definition
    f = kd.define(name, xs, canon(*xs))
    l = kd.Lemma(smt.RawForAll(xs, smt.Eq(f(*xs), body(f))))
    zs = l.fixes()
    m = at(measure, zs)
    fa = smt.Lambda(xs, f(*xs))
    l.auto(by=[f.defn, spec(m + 1)(*zs), agree(m), respects(*zs, Fs(m + 1), fa)])
    kd.kernel.register_definition(kd.kernel.make_unfolding(l.qed()))
    return f
