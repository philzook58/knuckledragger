from dataclasses import dataclass

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.relation import InductiveRelation, Rule
from kdrag.smt import Exists, ForAll, Not, Or

m, n, k = smt.Ints("m n k")


def le_relation(name: str) -> InductiveRelation:
    le = InductiveRelation(name, int, int)

    @le.rule
    def Refl(n: int):
        return Rule(le(n, n))

    @le.rule
    def Step(m: int, n: int):
        return Rule(le(m, n + 1), premises=[le(m, n)])

    return le


def test_rules():
    le = le_relation("rel_le")
    assert le.intro.Refl.thm.eq(ForAll([n], le(n, n)))
    assert le.intro.Step.thm.eq(ForAll([m, n], le(m, n), le(m, n + 1)))
    kd.prove(le(3, 4), by=[le.intro.Refl(3), le.intro.Step(3, 3)])

    @kd.Theorem(ForAll([k, m, n], le(k, m), le(m, n), le(k, n)))
    def trans(l):
        l.fixes()
        _, h = l.intros()
        assert le.induct(l, on=h) == [le.rules.Refl, le.rules.Step]
        le.auto(l)

    @kd.Theorem(Not(le(4, 3)))
    def false_claim(l):
        l.intro()
        l.have(ForAll([m, n], le(m, n), m <= n))
        with l:
            l.fixes()
            le.induct(l, on=l.intro())
            le.auto(l)
        l.auto()


def test_cases_drops_impossible_rules():
    @dataclass(frozen=True)
    class Z: ...

    @dataclass(frozen=True)
    class S:
        pred: "RelNat"

    type RelNat = Z | S
    N = smt.sort_of(RelNat)
    even = InductiveRelation("rel_even", RelNat)

    @even.rule
    def Zero():
        return Rule(even(N.Z))

    @even.rule
    def Two(n: RelNat):
        return Rule(even(N.S(N.S(n))), premises=[even(n)])

    x = smt.Const("x", N)

    @kd.Theorem(Not(even(N.S(N.Z))))
    def one(l):
        assert even.cases(l, on=l.intro()) == []

    @kd.Theorem(ForAll([x], even(N.S(N.S(x))), even(x)))
    def down(l):
        l.fix()
        assert even.cases(l, on=l.intro()) == [even.rules.Two]
        l.auto()


def test_goals_have_their_rule():
    le = le_relation("rel_le_label")
    l = kd.Lemma(ForAll([m, n], le(m, n), m <= n))
    l.fixes()
    le.induct(l, on=l.intro())
    with l.case(le.rules.Step):
        assert l.top_goal().goal.eq(ForAll([m, n], le(m, n), m <= n, m <= n + 1))
        l.auto()
    with pytest.raises(ValueError, match="No open goal"):
        l.case(le.rules.Step)
    with l.case(le.rules.Refl):
        l.auto()
    l.qed()


def test_hypotheses_and_generalizing():
    """A hypothesis about a variable that changes is reverted, and one about another is kept"""
    le = le_relation("rel_le_gen")
    l = kd.Lemma(ForAll([k, m, n], k > 0, n < k, le(m, n), m < k))
    k1, _, _ = l.fixes()
    *_, h = l.intros()
    le.induct(l, on=h, generalizing=[])
    assert len(l.top_goal().ctx) == 1 and l.top_goal().ctx[0].eq(k1 > 0)
    le.auto(l)
    l.qed()


def test_same_variable_twice():
    lt = InductiveRelation("rel_lt", int, int)

    @lt.rule
    def Next(n: int):
        return Rule(lt(n, n + 1))

    @lt.rule
    def Up(m: int, n: int):
        return Rule(lt(m, n + 1), premises=[lt(m, n)])

    lt_less = kd.Lemma(ForAll([m, n], lt(m, n), m < n))
    lt_less.fixes()
    lt.induct(lt_less, on=lt_less.intro())
    lt.auto(lt_less)
    lt_less = lt_less.qed()

    @kd.Theorem(ForAll([n], Not(lt(n, n))))
    def irrefl(l):
        l.fix()
        lt.cases(l, on=l.intro())
        lt.auto(l, by=[lt_less])


def test_variable_only_in_a_side_condition():
    square = InductiveRelation("rel_square", int)

    @square.rule
    def Sq(m: int):
        return Rule(square(m * m))

    kd.prove(square(9), by=[square.intro.Sq(3)])

    @kd.Theorem(ForAll([n], square(n), Exists([m], n == m * m)))
    def root(l):
        l.fix()
        square.cases(l, on=l.intro())
        l.auto()


def test_quantified_side_condition():
    top = InductiveRelation("rel_top", smt.ArraySort(int, int), int)

    @top.rule
    def Top(f: smt.ArraySort(int, int), n: int):
        return Rule(top(f, n), premises=[ForAll([k], f[k] <= f[n])])

    @top.rule
    def Same(f: smt.ArraySort(int, int), m: int, n: int):
        return Rule(top(f, n), premises=[top(f, m), f[m] == f[n]])

    f = smt.Const("f", smt.ArraySort(int, int))

    @kd.Theorem(ForAll([f, n, k], top(f, n), f[k] <= f[n]))
    def is_max(l):
        *_, k = l.fixes()
        top.induct(l, on=l.intro(), generalizing=[k])
        top.auto(l)


def test_only_positive():
    """`Not(R(0))` must not mean that some tree is not a derivation of it"""
    R = InductiveRelation("rel_neg", int)

    @R.rule
    def Base():
        return Rule(R(0))

    for bad in [
        lambda n: Not(R(n)),
        lambda n: Or(R(n), n == 3),
        lambda n: Exists([k], R(k)),
        lambda n: ForAll([k], R(k)),
        lambda n: smt.If(R(n), n, 0) == 0,
    ]:

        def Bad(n: int):
            return Rule(R(1), premises=[bad(n)])

        with pytest.raises(TypeError, match="inside of the premise"):
            R.rule(Bad)

    # Another relation that is complete is an ordinary predicate
    Q = InductiveRelation("rel_not", int)

    @Q.rule
    def Other(n: int):
        return Rule(Q(n), premises=[Not(R(n))])

    @kd.Theorem(ForAll([n], R(n), n == 0))
    def only_zero(l):
        l.fix()
        R.cases(l, on=l.intro())
        l.auto()

    kd.prove(Q(1), by=[Q.intro.Other(1), only_zero(1)])

    @kd.Theorem(Not(Q(0)))
    def not_zero(l):
        Q.cases(l, on=l.intro())
        l.auto(by=[R.intro.Base])


def test_not_through_a_definition():
    """A definition can not hide a negative occurrence"""
    R = InductiveRelation("rel_hidden", int)
    decl = smt.Function("rel_hidden", smt.IntSort(), smt.BoolSort())
    hidden = kd.define("rel_hidden_not", [n], Not(decl(n)))

    @R.rule
    def Bad(n: int):
        return Rule(R(n), premises=[hidden(n)])

    with pytest.raises(ValueError, match="already used"):
        R.rules


def test_certificate():
    le = le_relation("rel_le_cert")
    refl, step = le.tree.Refl, le.tree.Step
    good = kd.prove(le.check(step(3, 3, refl(3)), 3, 4), by=[le.check.defn])
    kd.prove(le(3, 4), by=[good, le.of_check])
    kd.prove(Not(le.check(step(3, 3, refl(2)), 3, 4)), by=[le.check.defn])


def test_errors():
    R = InductiveRelation("rel_err", int)
    S = InductiveRelation("rel_err2", int)

    def NoType(n):
        return Rule(R(n))

    with pytest.raises(TypeError, match="annotate"):
        R.rule(NoType)

    def Wrong(n: int):
        return Rule(S(n))

    @S.rule
    def Any(n: int):
        return Rule(S(n))

    with pytest.raises(TypeError, match="conclusion"):
        R.rule(Wrong)

    @R.rule
    def Loop(n: int):
        return Rule(R(n), premises=[R(n)])

    with pytest.raises(TypeError, match="needs a rule"):
        R.rules

    @R.rule
    def Zero():
        return Rule(R(0))

    R.rules

    def Late(n: int):
        return Rule(R(n))

    with pytest.raises(TypeError, match="already used"):
        R.rule(Late)

    l = kd.Lemma(ForAll([n], S(n), n == n))
    l.fix()
    with pytest.raises(ValueError, match="is not `rel_err"):
        R.cases(l, on=l.intro())
