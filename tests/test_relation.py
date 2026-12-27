import itertools
from dataclasses import dataclass
from typing import Any

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.relation import relation
from kdrag.smt import Exists, ForAll, Not

import examples.soft_found.plf.sub as stlc

m, n, k = smt.Ints("m n k")


@relation
def ev(d, n: int) -> bool:
    match d:
        case d.Zero():
            return n == 0
        case d.SS(m, d1):
            return n == m + 2 and ev(d1, m)
        case _:
            return False


@relation
def leq(d, m: int, n: int) -> bool:
    match d:
        case d.Refl():
            return m == n
        case d.Step(k, d1):
            return n == k + 1 and leq(d1, m, k)
        case _:
            return False


# The function


def test_the_python_and_the_definition_agree():
    ds = [ev.Zero()]
    for _ in range(3):
        ds.append(ev.SS(2 * len(ds) - 2, ds[-1]))
    ds.append(ev.SS(1, ev.Zero()))
    for d, n in itertools.product(ds, range(8)):
        assert ev(d, n) == (d in ds[:4] and n == 2 * ds.index(d))
        assert ev.agrees(d, n)


def test_agree_on_typing():
    bool_, top = stlc.TBool(), stlc.Top()
    has, sub, x = stlc.has, stlc.sub, stlc.Var("x")
    var, lam = has.T_Var(), has.T_Abs(has.T_Var())
    up = has.T_Sub(bool_, var, sub.S_Top())
    app = has.T_App(bool_, lam, has.T_Tru())
    ident = stlc.Abs("x", bool_, x)
    terms = [x, ident, stlc.App(ident, stlc.Tru()), stlc.Tru()]
    types = [bool_, top, stlc.Arrow(bool_, bool_)]
    held = 0
    for d, e, t in itertools.product([var, lam, up, app, has.T_Tru()], terms, types):
        for g in ({}, {"x": bool_}):
            held += has(d, g, e, t)
            assert has.agrees(d, g, e, t)
    assert held == 8


def test_evidence_proves_the_relation():
    d = ev.SS(2, ev.SS(0, ev.Zero()))
    checked = kd.prove(ev.term(d, 4), by=[ev.defn])
    kd.prove(ev(4), by=[checked, ev.holds_intro])


# The rules


def test_rules_are_named_like_the_patterns():
    has, step, T, E = stlc.has, stlc.step, stlc.T, stlc.E
    g, t, s = stlc.g, stlc.t, stlc.s
    f, a, f1 = smt.Consts("f a f1", stlc.Tm)
    assert has.intro.T_App.thm.eq(
        ForAll(
            [g, f, a, t, s],
            has(g, f, T.Arrow(s, t)),
            has(g, a, s),
            has(g, E.App(f, a), t),
        )
    )
    assert step.intro.ST_App1.thm.eq(
        ForAll([f, a, f1], step(f, f1), step(E.App(f, a), E.App(f1, a)))
    )


def test_variable_that_is_in_no_premise():
    @relation
    def square(d, n: int) -> bool:
        match d:
            case d.Sq(m):
                m: int
                return n == m * m
            case _:
                return False

    assert square(square.Sq(3), 9) and not square(square.Sq(3), 8)
    kd.prove(square(9), by=[square.intro.Sq(3)])

    @kd.Theorem(ForAll([n], square(n), Exists([m], n == m * m)))
    def root(l):
        l.fix()
        square.cases(l, on=l.intro())
        l.auto()


def test_evidence_only_in_its_own_premise():
    """`not R(d1, 0)` holds for a `d1` that is wrong, even if `R(0)` is true"""
    with pytest.raises(TypeError, match="`Neg` must use `d1` in one premise"):

        @relation
        def negated(d, n: int) -> bool:
            match d:
                case d.Base():
                    return n == 0
                case d.Neg(d1):
                    return n == 1 and not negated(d1, 0)
                case _:
                    return False

    with pytest.raises(TypeError, match="`Either` must use `d1` in one premise"):

        @relation
        def either(d, n: int) -> bool:
            match d:
                case d.Base():
                    return n == 0
                case d.Either(d1):
                    return either(d1, n - 1) or either(d1, n - 2)
                case _:
                    return False

    with pytest.raises(TypeError, match="`Not` must use `d1` in one premise"):

        @relation  # the evidence of another relation
        def not_ev(d, n: int) -> bool:
            match d:
                case d.Not(d1):
                    return not ev(d1, n)
                case _:
                    return False

    with pytest.raises(TypeError, match="`Twice` must use `d1` in one premise"):

        @relation
        def twice(d, n: int) -> bool:
            match d:
                case d.Base():
                    return n == 0
                case d.Twice(d1):
                    return twice(d1, n - 1) and twice(d1, n - 2)
                case _:
                    return False


# The tactics


def test_goals_have_their_rule():
    l = kd.Lemma(ForAll([m, n], leq(m, n), m <= n))
    l.fixes()
    leq.induct(l, on=l.intro())
    with l.case(leq.Step):
        assert l.top_goal().goal.eq(ForAll([m, k], leq(m, k), m <= k, m <= 1 + k))
        l.auto()
    with pytest.raises(ValueError, match="No open goal"):
        l.case(leq.Step)
    with pytest.raises(ValueError, match="No open goal"):
        l.case(ev.Zero)
    with pytest.raises(AttributeError):
        leq.Stepp
    with l.case(leq.Refl):
        l.auto()
    l.qed()


def test_induction_on_a_later_hypothesis():
    @kd.Theorem(ForAll([k, m, n], leq(k, m), leq(m, n), leq(k, n)))
    def trans(l):
        l.fixes()
        _, h = l.intros()
        leq.induct(l, on=h)
        leq.auto(l)

    # A hypothesis about a variable that changes goes along, one about another stays
    l = kd.Lemma(ForAll([k, m, n], k > 0, n < k, leq(m, n), m < k))
    k1, _, _ = l.fixes()
    *_, h = l.intros()
    leq.induct(l, on=h)
    assert len(l.top_goal().ctx) == 1 and l.top_goal().ctx[0].eq(k1 > 0)
    leq.auto(l)
    l.qed()


def test_false_claims_fail():
    has, sub, step = stlc.has, stlc.sub, stlc.step
    s, t, e, e1, g = stlc.s, stlc.t, stlc.e, stlc.e1, stlc.g
    can_step = Exists([e1], step(e, e1))
    for R, claim in [
        (ev, ForAll([n], ev(n), n % 4 == 0)),
        (sub, ForAll([s, t], sub(s, t), s == t)),
        (step, ForAll([e, e1], step(e, e1), e == e1)),
        # x is not a value
        (has, ForAll([g, e, t], has(g, e, t), smt.Or(stlc.value(e), can_step))),
    ]:
        l = kd.Lemma(claim)
        l.fixes() if claim.num_vars() > 1 else l.fix()
        R.induct(l, on=l.intro())
        with pytest.raises(Exception, match="auto failed"):
            R.auto(l, by=[stlc.value.defn])


def test_cases_drops_impossible_rules():
    @dataclass(frozen=True)
    class Z: ...

    @dataclass(frozen=True)
    class S:
        pred: "RelNat"

    type RelNat = Z | S
    N = smt.sort_of(RelNat)

    @relation
    def even(d: Any, n: RelNat) -> bool:
        match d, n:
            case d.EvZ(), Z():
                return True
            case d.EvSS(d1), S(S(p)):
                return even(d1, p)
            case _:
                return False

    assert even(even.EvSS(even.EvZ()), S(S(Z())))
    x = smt.Const("x", N)

    @kd.Theorem(Not(even(N.S(N.Z))))
    def one(l):
        even.cases(l, on=l.intro())  # no rule is left

    @kd.Theorem(ForAll([x], even(N.S(N.S(x))), even(x)))
    def down(l):
        l.fix()
        even.cases(l, on=l.intro())
        with l.case(even.EvSS):
            l.auto()


def test_same_variable_twice():
    @relation
    def lt(d, m: int, n: int) -> bool:
        match d:
            case d.Next():
                return n == m + 1
            case d.Up(k, d1):
                return n == k + 1 and lt(d1, m, k)
            case _:
                return False

    @kd.Theorem(ForAll([m, n], lt(m, n), m < n))
    def less(l):
        l.fixes()
        lt.induct(l, on=l.intro())
        lt.auto(l)

    @kd.Theorem(ForAll([n], Not(lt(n, n))))
    def irrefl(l):
        l.fix()
        lt.cases(l, on=l.intro())
        lt.auto(l, by=[less])


def test_errors():
    with pytest.raises(SyntaxError, match="must be one `match` on `d`"):

        @relation
        def no_match(d, n: int) -> bool:
            return n == 0

    with pytest.raises(SyntaxError, match="cannot tell the type of `m` in `R1`"):

        @relation
        def untyped(d, n: int) -> bool:
            match d:
                case d.R1(m):
                    return n == m + m
                case _:
                    return False

    with pytest.raises(SyntaxError, match="`R1` has two cases"):

        @relation
        def two(d, n: int) -> bool:
            match d, n:
                case d.R1(), 0:
                    return True
                case d.R1(), 1:
                    return True
                case _:
                    return False

    with pytest.raises(TypeError, match="`empty` never holds"):

        @relation
        def empty(d, n: int) -> bool:
            match d:
                case d.R1(d1):
                    return empty(d1, n)
                case _:
                    return False

    l = kd.Lemma(ForAll([n], ev(n), n >= 0))
    l.fix()
    with pytest.raises(ValueError, match="is not `leq.holds"):
        leq.cases(l, on=l.intro())
