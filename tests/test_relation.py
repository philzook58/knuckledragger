import itertools

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.relation import relation
from kdrag.smt import Exists, ForAll, Not

from examples.soft_found.plf.smallstep import E, Num, Plus, Tm, step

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


def test_agree_on_steps():
    add, two, three = step.ST_Add(), Plus(Num(1), Num(1)), Num(3)
    ds = [
        add,
        step.ST_Plus1(add),
        step.ST_Plus2(add),
        step.ST_Plus1(step.ST_Plus1(add)),
    ]
    es = [two, Num(2), Plus(two, three), Plus(Num(2), three), Plus(three, two)]
    es += [Plus(three, Num(2)), Plus(two, two), Plus(Num(2), two)]
    held = 0
    for d, e, e1 in itertools.product(ds, es, es):
        held += step(d, e, e1)
        assert step.agrees(d, e, e1)
    assert held == 4


def test_evidence_proves_the_relation():
    d = ev.SS(2, ev.SS(0, ev.Zero()))
    checked = kd.prove(ev.term(d, 4), by=[ev.defn])
    kd.prove(ev(4), by=[checked, ev.holds_intro])


# The rules


def test_prove_from_evidence():
    two, three = ev.SS(0, ev.Zero()), Plus(Num(1), Num(2))
    assert ev.prove(two, 2).thm.eq(ev(2))
    # `value(Num(3))` is computed, and the evidence is for the right side
    d, e, e1 = step.ST_Plus2(step.ST_Add()), Plus(Num(3), three), Plus(Num(3), Num(3))
    assert step.prove(d, e, e1).thm.eq(step(e, e1))
    # Terms can have variables
    assert leq.prove(leq.Refl(), m, m).thm.eq(leq(m, m))


def test_prove_computes_the_conclusion():
    @reflect
    def total(n: int) -> int:
        return 0 if n <= 0 else n + total(n - 1)

    @relation
    def is_total(d, n: int, t: int) -> bool:
        match d:
            case d.Total() if t == total(n):
                return True
            case _:
                return False

    assert is_total.prove(is_total.Total(), 3, 6).thm.eq(is_total(3, 6))


def test_prove_deep_evidence():
    d = ev.Zero()
    for k in range(0, 200, 2):
        d = ev.SS(k, d)
    assert ev.prove(d, 200).thm.eq(ev(200))


def test_prove_names_the_wrong_rule():
    wrong = step.ST_Plus1(step.ST_Plus2(step.ST_Add()))
    three = Plus(Num(1), Num(2))
    with pytest.raises(kd.kernel.LemmaError, match="`ST_Plus2` does not prove"):
        step.prove(wrong, Plus(three, Num(4)), Plus(Num(3), Num(4)))
    with pytest.raises(kd.kernel.LemmaError, match=r"`SS` .* since it needs"):
        ev.prove(ev.SS(0, ev.Zero()), 3)
    with pytest.raises(TypeError, match="d is not evidence"):
        ev.prove(smt.Const("d", ev.evidence), 2)


def test_rules_are_named_like_the_patterns():
    a, b, a1 = smt.Consts("a b a1", Tm)
    assert step.intro.ST_Plus1.thm.eq(
        ForAll([a, b, a1], step(a, a1), step(E.Plus(a, b), E.Plus(a1, b)))
    )
    assert leq.intro.Refl.thm.eq(ForAll([m], leq(m, m)))
    with pytest.raises(AttributeError):
        leq.Stepp


def test_which_rule_it_was():
    """z3 finds the rules that can have a conclusion from the definitions"""
    k, e1 = smt.Int("k"), smt.Const("e1", Tm)
    kd.prove(ForAll([n, e1], Not(step(E.Num(n), e1))), by=[step.holds.defn, step.defn])
    by = [leq.holds.defn, leq.defn]
    step_rule = Exists([k], n == 1 + k, leq(m, k))
    kd.prove(ForAll([m, n], leq(m, n), smt.Or(m == n, step_rule)), by=by)


def test_premise_of_another_relation():
    @relation
    def doubled(d, n: int) -> bool:
        match d:
            case d.Double(k, d1) if n == 2 * k:
                return ev(d1, k)
            case _:
                return False

    assert doubled(doubled.Double(2, ev.SS(0, ev.Zero())), 4)
    k = smt.Int("k")
    assert doubled.intro.Double.thm.eq(ForAll([k], ev(k), doubled(2 * k)))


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

    by = [square.holds.defn, square.defn]
    kd.prove(ForAll([n], square(n), Exists([m], n == m * m)), by=by)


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


def test_induction_on_the_evidence():
    d = smt.Const("d", ev.evidence)

    def by_induction(claim):
        l = kd.Lemma(ForAll([d], ForAll([n], ev(d, n), claim)))
        l.induct(l.fix())
        l.auto(by=[ev.defn])
        l.auto(by=[ev.defn])
        return l.qed()

    kd.prove(Not(ev(3)), by=[by_induction(n % 2 == 0), ev.holds.defn])
    with pytest.raises(Exception, match="auto failed"):
        by_induction(n % 4 == 0)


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
