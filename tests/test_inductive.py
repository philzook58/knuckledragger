import pytest

import kdrag as kd
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Const,
    Consts,
    ForAll,
    Function,
    Implies,
    Ints,
    IntSort,
    Lambda,
    Not,
    SeqSort,
)

n, m, k = Ints("n m k")


def test_le_trans_by_rule_induction():
    le = Function("test_le", IntSort(), IntSort(), BoolSort())
    le = kd.inductive(
        le,
        le_n=ForAll([n], le(n, n)),
        le_S=ForAll([n, m], le(n, m), le(n, m + 1)),
    )
    # n appears twice in the conclusion of le_n: the second occurrence is an equation
    assert le.Ev.constructor(0).arity() == 0
    # induct on the second derivation, generalizing its left argument
    ind = le.induct(Lambda([m, k], ForAll([n], le(n, m), le(n, k))))
    kd.prove(
        ForAll([n, m, k], le(n, m), le(m, k), le(n, k)), by=[ind, le.le_n, le.le_S]
    )
    le_bound = kd.prove(
        ForAll([n, m], le(n, m), n <= m), by=[le.induct(Lambda([n, m], n <= m))]
    )
    # inversion alone cannot refute le(1, 0) over Int: le(1, -1), le(1, -2), ...
    kd.prove(Not(le(1, 0)), by=[le_bound])
    kd.prove(ForAll([n, m], le(n, m), n != m, le(n, m - 1)), by=[le.cases])


def test_uniform_parameter_is_not_stored():
    RS = ArraySort(IntSort(), IntSort(), BoolSort())
    R = Const("R", RS)
    x, y, z = Ints("x y z")
    tc = Function("test_tc", RS, IntSort(), IntSort(), BoolSort())
    tc = kd.inductive(
        tc,
        step=ForAll([R, x, y], R[x, y], tc(R, x, y)),
        trans=ForAll([R, x, y, z], tc(R, x, y), tc(R, y, z), tc(R, x, z)),
    )
    # trans stores only the middle point y, then two subderivations
    assert tc.Ev.constructor(1).arity() == 3
    assert tc.Ev.accessor(1, 0).name() == "trans_y"
    succ = Lambda([x, y], y == x + 1)
    # by=[tc.step, tc.trans] gets a wrong sat from z3 5.3.3 (knuckledragger#151)
    kd.prove(
        tc(succ, 0, 2),
        by=[tc.step(succ, 0, 1), tc.step(succ, 1, 2), tc.trans(succ, 0, 1, 2)],
    )
    ind = tc.induct(Lambda([R, x, y], Implies(R == succ, x < y)))
    kd.prove(ForAll([x, y], tc(succ, x, y), x < y), by=[ind])


def test_witness_evidence():
    S = SeqSort(IntSort())
    s1, s2, y = Consts("s1 s2 y", S)
    perm3 = Function("test_perm3", S, S, BoolSort())
    perm3 = kd.inductive(
        perm3,
        swap12=ForAll(
            [s1, s2], And(s1[0] == s2[1], s1[1] == s2[0], s1[2] == s2[2]), perm3(s1, s2)
        ),
        trans=ForAll([s1, y, s2], perm3(s1, y), perm3(y, s2), perm3(s1, s2)),
    )
    a, b, c = Ints("a b c")
    l = kd.Lemma(
        perm3(
            kd.smt.Unit(a) + kd.smt.Unit(b) + kd.smt.Unit(c),
            kd.smt.Unit(b) + kd.smt.Unit(a) + kd.smt.Unit(c),
        )
    )
    l.apply(perm3.swap12)
    l.auto()
    l.qed()


def test_grouped_premise_and_no_binders():
    p = Function("test_p", IntSort(), BoolSort())
    q = kd.smt.Bool("test_q")
    p = kd.inductive(
        p,
        base=Implies(q, p(0)),
        step=ForAll([n], And(n >= 0, p(n)), p(n + 1)),
    )
    # n is under n + 1 in the conclusion, so it is stored as a witness
    assert p.Ev.constructor(1).arity() == 2
    kd.prove(Implies(q, p(2)), by=[p.base, p.step])
    kd.prove(ForAll([n], p(n), n >= 0), by=[p.induct(Lambda([n], n >= 0))])


def test_rule_errors():
    f = Function("test_bad", IntSort(), BoolSort())
    g = Function("test_other", IntSort(), BoolSort())
    with pytest.raises(ValueError, match="conclusion"):
        kd.inductive(f, r=ForAll([n], f(n), g(n)))
    with pytest.raises(ValueError, match="whole premise"):
        kd.inductive(f, r=ForAll([n], Not(f(n)), f(n + 1)))
    with pytest.raises(ValueError, match="clashes"):
        kd.inductive(f, name=f(0))
    with pytest.raises(ValueError, match="at least one rule"):
        kd.inductive(f)


def test_inductive_string_still_parses_datatypes():
    T = kd.inductive(
        "inductive test_tree where | leaf : test_tree | node : test_tree -> test_tree -> test_tree"
    )
    assert T.num_constructors() == 2
