import itertools

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.relation import Relation
from kdrag.smt import And, Exists, ForAll, Not

from examples.soft_found.plf.smallstep import (
    E,
    Num,
    Plus,
    ST_Add,
    ST_Plus1,
    ST_Plus2,
    Tm,
    check_step,
    step,
)

k, m, n = smt.Ints("k m n")

# Without `reflect`

EvD = kd.Inductive("test_EvD")
EvD.declare("Zero")
EvD.declare("SS", ("k", smt.IntSort()), ("d1", EvD))
EvD = EvD.create()
d = smt.Const("d", EvD)
check_ev = smt.Function("test_check_ev", EvD, smt.IntSort(), smt.BoolSort())
check_ev = kd.define(
    "test_check_ev",
    [d, n],
    kd.cond(
        (d.is_Zero, n == 0),
        (d.is_SS, And(n == d.k + 2, check_ev(d.d1, d.k))),
    ),
)
ev = Relation("test_ev", check_ev)


def one_rule(name: str, premise) -> Relation:
    """The relation with `premise(d1, n)` for a rule `C(d1)`, where `d1` is evidence for `ev`"""
    D = kd.Inductive(f"{name}_D")
    D.declare("C", ("d1", EvD))
    D = D.create()
    d = smt.Const("d", D)
    return Relation(name, kd.define(f"check_{name}", [d, n], premise(d.d1, n)))


def test_the_python_and_the_definition_agree():
    add, two, three = ST_Add(), Plus(Num(1), Num(1)), Num(3)
    ds = [add, ST_Plus1(add), ST_Plus2(add), ST_Plus1(ST_Plus1(add))]
    es = [two, Num(2), Plus(two, three), Plus(Num(2), three), Plus(three, two)]
    es += [Plus(three, Num(2)), Plus(two, two), Plus(Num(2), two)]
    held = 0
    for d, e, e1 in itertools.product(ds, es, es):
        held += check_step(d, e, e1)
        assert check_step.agrees(d, e, e1)
    assert held == 4


def test_rules():
    assert ev.intro.Zero.thm.eq(ForAll([n], n == 0, ev(n)))
    assert ev.intro.SS.thm.eq(ForAll([k, n], And(n == 2 + k, ev(k)), ev(n)))
    kd.prove(ev(4), by=[ev.intro.Zero(0), ev.intro.SS(0, 2), ev.intro.SS(2, 4)])
    a, b, a1 = smt.Consts("a b a1", Tm)
    thm = ForAll([a, b, a1], step(a, a1), step(E.Plus(a, b), E.Plus(a1, b)))
    kd.prove(thm, by=[step.intro.ST_Plus1])


def test_which_rule_it_was():
    """z3 finds the rules that can have a conclusion from the definitions"""
    e1 = smt.Const("e1", Tm)
    by = [step.defn, check_step.defn]
    kd.prove(ForAll([n, e1], Not(step(E.Num(n), e1))), by=by)
    by = [ev.defn, check_ev.defn]
    thm = ForAll([n], ev(n), smt.Or(n == 0, Exists([k], n == 2 + k, ev(k))))
    kd.prove(thm, by=by)


def test_premise_of_another_relation():
    double = one_rule("test_double", lambda d1, n: check_ev(d1, 2 * n))
    assert double.intro.C.thm.eq(ForAll([n], ev(2 * n), double(n)))


def test_evidence_only_in_its_own_premise():
    """`not check_ev(d1, 0)` holds for a `d1` that is wrong, even if `ev(0)` is true"""
    error = "`C` must use each piece of evidence in one premise"
    with pytest.raises(TypeError, match=error):
        one_rule("test_not", lambda d1, n: Not(check_ev(d1, n)))
    with pytest.raises(TypeError, match=error):
        one_rule("test_twice", lambda d1, n: And(check_ev(d1, n), check_ev(d1, n + 2)))


def test_the_evidence_is_a_datatype():
    check = kd.define("test_check_int", [m, n], m == n)
    with pytest.raises(TypeError, match="must be a datatype, not Int"):
        Relation("test_int", check)
