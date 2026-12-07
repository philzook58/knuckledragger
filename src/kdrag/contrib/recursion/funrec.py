"""
Recursive functions, without new axioms beyond `kernel.choose`.

The recursion theorem is proved once per signature, about an opaque rule operator
`Rf(g, xs)` that only reads `g` where an integer measure `M` is lower and nonnegative.
By induction on `n`, some approximation satisfies the equation wherever `M < n`;
`kernel.choose` picks one for every `n`, and by induction again they agree. So
`fix(Rf, M)(xs) := Fs(M(xs) + 1)(xs)` is a fixed point. `define_rec` instantiates this
at the equation, so the only proof about the equation itself is that its calls decrease.
"""

from typing import Any, Callable, Sequence

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.recursion import _beta, _exact, _modus

_cache: dict[tuple[str, ...], tuple] = {}


def recursion(sorts: Sequence[smt.SortRef], retsort: smt.SortRef):
    """
    `fix` for functions from `sorts` to `retsort`, with its fixed point theorem about any
    function `F` that is pointwise `fix(Rf, M)`.
    """
    key = tuple(s.sexpr() for s in [*sorts, retsort])
    if key in _cache:
        return _cache[key]
    fun = smt.ArraySort(*sorts, retsort)
    xs = [smt.FreshConst(s, prefix="x") for s in sorts]
    ys = [smt.FreshConst(s, prefix="y") for s in sorts]
    Rf = smt.FreshConst(smt.ArraySort(fun, *sorts, retsort), prefix="R")
    M = smt.FreshConst(smt.ArraySort(*sorts, smt.IntSort()), prefix="M")
    F, g, h = [smt.FreshConst(fun, prefix=p) for p in "Fgh"]
    n, a = smt.FreshConst(smt.IntSort(), prefix="n"), smt.FreshConst(smt.IntSort())

    def respects(Rf, M):  # Rf(g, xs) only reads g below xs
        below = smt.And(M(*ys) >= 0, M(*ys) < M(*xs))
        return smt.RawForAll(
            [*xs, g, h],
            smt.Implies(
                smt.RawForAll(ys, smt.Implies(below, g(*ys) == h(*ys))),
                Rf(g, *xs) == Rf(h, *xs),
            ),
        )

    def solves(Rf, M, F, n):  # F satisfies the equation where M is below n
        return smt.RawForAll(xs, smt.Implies(M(*xs) < n, F(*xs) == Rf(F, *xs)))

    # Approximations exist, by induction on n
    l = kd.Lemma(
        smt.RawForAll(
            [Rf, M, n],
            smt.Exists([F], smt.Implies(respects(Rf, M), solves(Rf, M, F, n))),
        )
    )
    R0, M0, n0 = l.fixes()
    l.induct(n0)
    # n ≤ 0 going down, and 0: nothing is below, so Rf(h) for any h will do
    for case in ["down", "0"]:
        if case == "down":
            l.fix()
            l.intro()
            l.intro()
        W = smt.Lambda(xs, R0(h, *xs))
        l.exists(W)
        resp = l.intro()
        zs = l.fixes()
        l.intro()
        l.specialize(resp, *zs, W, h)
        l.auto()
    # n ≥ 0 going up: extend F by one level of the equation
    n1 = l.fix()
    l.intro()
    F0, solves_F0 = l.obtain(l.intro())
    assert isinstance(F0, smt.ExprRef)
    W = smt.Lambda(xs, smt.If(M0(*xs) < n1, F0(*xs), R0(F0, *xs)))
    l.exists(W)
    resp = l.intro()
    _modus(l, solves_F0)
    zs = l.fixes()
    l.intro()
    l.specialize(resp, *zs, W, F0)
    l.auto()
    [Fs], spec = kd.kernel.choose(l.qed())

    def canon(Rf, M, zs):
        return Fs(Rf, M, M(*zs) + 1)(*zs)

    # The approximations agree with Fs(M + 1), by induction on n
    l = kd.Lemma(
        smt.RawForAll(
            [Rf, M],
            smt.Implies(
                respects(Rf, M),
                smt.RawForAll(
                    [n],
                    smt.RawForAll(
                        xs,
                        smt.Implies(
                            M(*xs) < n,
                            smt.RawForAll(
                                [a],
                                smt.Implies(
                                    M(*xs) < a, Fs(Rf, M, a)(*xs) == canon(Rf, M, xs)
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    )
    R0, M0 = l.fixes()
    resp = l.intro()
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
        m = M0(*zs)
        Fa, Fm = Fs(R0, M0, a0), Fs(R0, M0, m + 1)
        if case == "up":  # below zs, both agree with canon by the hypothesis
            l.have(
                smt.RawForAll(
                    ys,
                    smt.Implies(smt.And(M0(*ys) >= 0, M0(*ys) < m), Fa(*ys) == Fm(*ys)),
                )
            )
            ws = l.fixes()
            l.intro()
            l.specialize(ih, *ws)
            l.auto()
        # both are Rf of an approximation, which agree below zs
        _modus(l, spec(R0, M0, a0))
        _modus(l, spec(R0, M0, m + 1))
        l.specialize(resp, *zs, Fa, Fm)
        l.auto()
    agree = l.qed()
    fix = kd.define(f"fix[{', '.join(key)}]", [Rf, M], smt.Lambda(xs, canon(Rf, M, xs)))
    # The fixed point, for F pointwise fix(Rf, M)
    l = kd.Lemma(
        smt.RawForAll(
            [Rf, M, F],
            smt.Implies(
                respects(Rf, M),
                smt.Implies(
                    smt.RawForAll(xs, F(*xs) == fix(Rf, M)(*xs)),
                    smt.RawForAll(xs, F(*xs) == Rf(F, *xs)),
                ),
            ),
        )
    )
    R0, M0, F0 = l.fixes()
    resp = l.intro()
    l.intro()
    l.have(smt.Eq(F0, fix(R0, M0)), by=[fix.defn])
    zs = l.fixes()
    m = M0(*zs)
    Fm = Fs(R0, M0, m + 1)
    # F(zs) is Fm(zs) == Rf(Fm, zs), and below zs Fm agrees with canon, which is F
    _modus(l, spec(R0, M0, m + 1))
    ag = _modus(l, agree(R0, M0))
    l.have(
        smt.RawForAll(
            ys,
            smt.Implies(smt.And(M0(*ys) >= 0, M0(*ys) < m), Fm(*ys) == F0(*ys)),
        )
    )
    ws = l.fixes()
    l.intro()
    l.specialize(l.specialize(ag, m), *ws)
    l.auto(by=[fix.defn])
    l.specialize(resp, *zs, Fm, F0)
    l.auto(by=[fix.defn])
    fixpoint = l.qed()
    _cache[key] = (fix, fixpoint)
    return _cache[key]


def define_rec(
    name: str,
    xs: list[smt.ExprRef],
    retsort: smt.SortRef,
    body: Callable[[Any], smt.ExprRef],
    measure: smt.ArithRef,
    by: Sequence[kd.kernel.Proof] = (),
) -> smt.FuncDeclRef:
    """
    Define `name(xs)` as the function `f` with `f(xs) == body(f)`, without new axioms.
    `body` takes the function and may only call it. Recursive calls must decrease `measure`,
    an integer term in `xs`, and keep it nonnegative: z3 proves that `body(g)` only reads `g`
    at arguments `ys` with `0 <= measure(ys) < measure(xs)` (`by` gives hints). The rest
    instantiates `recursion`. The equation is registered as `f.defn`.

    >>> n = smt.Int("n")
    >>> fact = define_rec("rec_fact", [n], smt.IntSort(), lambda fact: smt.If(n <= 0, 1, n * fact(n - 1)), n)
    >>> fact.defn
    |= ForAll(n, rec_fact(n) == If(n <= 0, 1, n*rec_fact(n - 1)))
    """
    if not all(smt.is_const(x) for x in xs) or len(set(xs)) != len(xs) or not xs:
        raise ValueError("Arguments must be distinct constants", xs)
    if measure.sort() != smt.IntSort():
        raise ValueError("The measure must be an integer", measure)
    fix, fixpoint = recursion([x.sort() for x in xs], retsort)
    g = smt.FreshConst(smt.ArraySort(*[x.sort() for x in xs], retsort), prefix="g")
    Rf, M = smt.Lambda([g, *xs], body(g)), smt.Lambda(xs, measure)
    # The one proof about body: its calls decrease the measure. z3 does the beta reduction.
    try:
        respects = kd.prove(fixpoint(Rf, M, g).thm.arg(0), by=by)
    except (kd.kernel.LemmaError, TimeoutError) as e:
        raise ValueError(
            f"Could not prove that the recursive calls of {name} decrease {measure}"
        ) from e
    f = kd.define(name, xs, fix(Rf, M)(*xs))
    fa = smt.Lambda(xs, f(*xs))
    fixpoint = fixpoint(Rf, M, fa)
    is_fix = kd.prove(fixpoint.thm.arg(1).arg(0), by=[f.defn])
    fixpoint = _beta(kd.kernel.modus(kd.kernel.modus(fixpoint, respects), is_fix))
    # Restate with the binder names xs
    eq = kd.rewrite.beta(smt.RawForAll(xs, smt.Eq(f(*xs), body(f))))
    assert isinstance(eq, smt.BoolRef)
    defn = _exact(eq, fixpoint)
    kd.kernel.register_definition(kd.kernel.make_unfolding(defn))
    return f
