import itertools

import pytest

import kdrag as kd
import kdrag.smt as smt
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


def test_rules_are_named_like_the_patterns():
    a, b, a1 = smt.Consts("a b a1", Tm)
    assert step.intro.ST_Plus1.thm.eq(
        ForAll([a, b, a1], step(a, a1), step(E.Plus(a, b), E.Plus(a1, b)))
    )
    assert leq.intro.Refl.thm.eq(ForAll([m], leq(m, m)))
    with pytest.raises(AttributeError):
        leq.Stepp


def test_inversion():
    k = smt.Int("k")
    step_rule = Exists([k], n == 1 + k, leq(m, k))
    assert leq.inversion.thm.eq(ForAll([m, n], leq(m, n), smt.Or(n == m, step_rule)))
    # No rule has a number on the left
    e1 = smt.Const("e1", Tm)
    kd.prove(ForAll([n, e1], Not(step(E.Num(n), e1))), by=[step.inversion])
    with pytest.raises(kd.kernel.LemmaError):
        kd.prove(Not(leq(2, 3)), by=[leq.inversion(2, 3)])


def test_inversion_with_one_rule_of_another_relation():
    @relation
    def doubled(d, n: int) -> bool:
        match d:
            case d.Double(k, d1) if n == 2 * k:
                return ev(d1, k)
            case _:
                return False

    assert doubled(doubled.Double(2, ev.SS(0, ev.Zero())), 4)
    k = smt.Int("k")
    assert doubled.inversion.thm.eq(
        ForAll([n], doubled(n), Exists([k], n == 2 * k, ev(k)))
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

    assert square.inversion.thm.eq(ForAll([n], square(n), Exists([m], n == m * m)))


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
