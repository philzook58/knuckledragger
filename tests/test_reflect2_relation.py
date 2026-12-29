import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.reflect2 import relation
from kdrag.smt import ForAll, Not

n = smt.Int("n")


@relation
def even(d, n: int) -> bool:
    match d, n:
        case even.Zero(), 0:
            return True
        case even.SS(d1), _:
            return even(d1, n - 2)
        case _:
            return False


def test_evidence():
    four = even.SS(even.SS(even.Zero()))
    assert even(four, 4) and not even(four, 2)
    assert even.agrees(four, 4) and even.agrees(four, 2)


def test_induction_on_the_evidence():
    d = smt.Const("d", even.evidence)
    l = kd.Lemma(ForAll([d], ForAll([n], even(d, n), n % 2 == 0)))
    l.induct(l.fix())
    l.auto(by=[even.defn])
    l.auto(by=[even.defn])
    kd.prove(ForAll([d], Not(even(d, 3))), by=[l.qed()])


def test_evidence_of_another_relation():
    @relation
    def sum_even(d, m: int, n: int) -> bool:
        match d:
            case sum_even.Both(d1, d2):
                return even(d1, m) and even(d2, n)

    zero = even.Zero()
    assert sum_even(sum_even.Both(zero, even.SS(zero)), 0, 2)


def test_type_of_a_field():
    @relation
    def square(d, n: int) -> bool:
        match d:
            case square.Sq(m):
                m: int
                return n == m * m

    assert square(square.Sq(3), 9) and square.agrees(square.Sq(3), 8)

    with pytest.raises(TypeError, match="start the case `Sq` with the type of `m`"):

        @relation
        def untyped(d, n: int) -> bool:
            match d:
                case untyped.Sq(m):
                    return n == m * m


def test_relations_without_evidence():
    with pytest.raises(TypeError, match="has no `case nothing.Rule"):

        @relation
        def nothing(d, n: int) -> bool:
            return n == 0

    with pytest.raises(TypeError, match="`never` never holds"):

        @relation
        def never(d, n: int) -> bool:
            match d:
                case never.R(d1):
                    return never(d1, n)
