import itertools
from dataclasses import dataclass
from typing import Any

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.relation import relation
from kdrag.smt import ForAll, Implies

import examples.soft_found.plf.sub as stlc


@relation
def ev(d, n: int) -> bool:
    match d:
        case d.Zero():
            return n == 0
        case d.SS(m, d1):
            return n == m + 2 and ev(d1, m)
        case _:
            return False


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


def test_rules():
    m = smt.Int("m")
    assert ev.intro.Zero.thm.eq(ev(0))
    kd.prove(Implies(ev(m), ev(m + 2)), by=[ev.intro.SS(m)])


def induct(R, stmt, by=()):
    d = smt.Const("d", R.evidence)
    l = kd.Lemma(ForAll([d], stmt(d)))
    l.induct(l.fix())
    R.auto(l, by=by)
    return l.qed()


def test_false_claims_fail():
    n = smt.Int("n")
    induct(ev, lambda d: ForAll([n], Implies(ev(d, n), n % 2 == 0)))
    with pytest.raises(Exception, match="auto failed"):
        induct(ev, lambda d: ForAll([n], Implies(ev(d, n), n % 4 == 0)))
    has, sub, step = stlc.has, stlc.sub, stlc.step
    s, t, e, e1, g = stlc.s, stlc.t, stlc.e, stlc.e1, stlc.g
    with pytest.raises(Exception, match="auto failed"):  # x is not a value
        induct(
            has,
            lambda d: ForAll(
                [g, e, t],
                Implies(has(d, g, e, t), smt.Or(stlc.value(e), stlc.can_step(e))),
            ),
            by=stlc.values,
        )
    with pytest.raises(Exception, match="auto failed"):
        induct(sub, lambda d: ForAll([s, t], Implies(sub(d, s, t), s == t)))
    with pytest.raises(Exception, match="auto failed"):
        induct(step, lambda d: ForAll([e, e1], Implies(step(d, e, e1), e == e1)))


def test_statements_without_the_relation():
    """Some goals have no `R(d, ...)` as a hypothesis."""
    n = smt.Int("n")
    d = smt.Const("d", ev.evidence)
    l = kd.Lemma(ForAll([d, n], smt.Or(smt.Not(ev(d, n)), n >= 0)))
    d1, n1 = l.fixes()
    l.generalize(n1)
    l.induct(d1)
    l.repeat(lambda: l.auto(by=[ev.defn]))
    l.qed()


def test_case_goes_to_a_constructor():
    d = smt.Const("d", ev.evidence)
    n = smt.Int("n")
    l = kd.Lemma(ForAll([d], ForAll([n], Implies(ev(d, n), n >= 0))))
    l.induct(l.fix())
    with l.case(ev.SS):
        l.auto()
    with pytest.raises(ValueError, match="No open case for `SS`"):
        l.case(ev.SS)
    with pytest.raises(ValueError, match="No open case for `T_App`"):
        l.case(stlc.has.T_App)
    with pytest.raises(AttributeError):
        ev.SSS
    with l.case(ev.Zero):
        l.auto()
    l.qed()


def test_local_relation():
    @dataclass(frozen=True)
    class Leaf: ...

    @dataclass(frozen=True)
    class Node:
        left: "Tree"
        right: "Tree"

    type Tree = Leaf | Node

    @relation
    def full(d: Any, t: Tree, n: int) -> bool:
        match d, t:
            case d.FLeaf(), Leaf():
                return n == 0
            case d.FNode(m, d1, d2), Node(a, b):
                return n == m + 1 and full(d1, a, m) and full(d2, b, m)
            case _:
                return False

    d = full.FNode(0, full.FLeaf(), full.FLeaf())
    assert full(d, Node(Leaf(), Leaf()), 1)
    assert not full(d, Leaf(), 1)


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

    with pytest.raises(TypeError, match="`empty` never holds"):

        @relation
        def empty(d, n: int) -> bool:
            match d:
                case d.R1(d1):
                    return empty(d1, n)
                case _:
                    return False
