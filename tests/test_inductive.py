import pytest

import kdrag as kd
import kdrag.theories.nat as nat
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Const,
    Consts,
    Exists,
    ForAll,
    Function,
    Implies,
    Ints,
    IntSort,
    IntVal,
    Lambda,
    Not,
    SeqSort,
    Store,
    Unit,
)

n, m, k = Ints("n m k")
x, y, z = Ints("x y z")


def test_le_trans_by_rule_induction():
    le = Function("test_le", IntSort(), IntSort(), BoolSort())
    le = kd.inductive(
        le,
        le_n=ForAll([n], le(n, n)),
        le_S=ForAll([n, m], le(n, m), le(n, m + 1)),
    )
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


def test_inversion_refutes_on_peano_nat():
    a, b = Consts("a b", nat.Nat)
    le = Function("test_nat_le", nat.Nat, nat.Nat, BoolSort())
    le = kd.inductive(
        le,
        le_n=ForAll([a], le(a, a)),
        le_S=ForAll([a, b], le(a, b), le(a, nat.S(b))),
    )
    kd.prove(Not(le(nat.S(nat.Z), nat.Z)), by=[le.cases])


def test_relation_parameter():
    RS = ArraySort(IntSort(), IntSort(), BoolSort())
    R = Const("R", RS)
    tc = Function("test_tc", RS, IntSort(), IntSort(), BoolSort())
    tc = kd.inductive(
        tc,
        step=ForAll([R, x, y], R[x, y], tc(R, x, y)),
        trans=ForAll([R, x, y, z], tc(R, x, y), tc(R, y, z), tc(R, x, z)),
    )
    succ = Lambda([x, y], y == x + 1)
    # by=[tc.step, tc.trans] gets a wrong sat from z3 5.3.3 (knuckledragger#151)
    steps = [tc.step(succ, 0, 1), tc.step(succ, 1, 2), tc.trans(succ, 0, 1, 2)]
    kd.prove(tc(succ, 0, 2), by=steps)
    ind = tc.induct(Lambda([R, x, y], Implies(R == succ, x < y)))
    kd.prove(ForAll([x, y], tc(succ, x, y), x < y), by=[ind])


def test_sequences():
    S = SeqSort(IntSort())
    s1, s2, s3 = Consts("s1 s2 s3", S)
    perm3 = Function("test_perm3", S, S, BoolSort())
    perm3 = kd.inductive(
        perm3,
        swap12=ForAll(
            [s1, s2],
            And(s1[0] == s2[1], s1[1] == s2[0], s1[2] == s2[2]),
            perm3(s1, s2),
        ),
        trans=ForAll([s1, s2, s3], perm3(s1, s2), perm3(s2, s3), perm3(s1, s3)),
    )
    a, b = [
        Unit(IntVal(i)) + Unit(IntVal(j)) + Unit(IntVal(3)) for i, j in [(1, 2), (2, 1)]
    ]
    kd.prove(perm3(a, a), by=[perm3.trans(a, b, a), perm3.swap12])


def test_rule_shapes():
    # grouped premises, a rule without binders, a quantified side condition
    q = kd.smt.Bool("test_q")
    g = Function("test_g", IntSort(), IntSort())
    p = Function("test_p", IntSort(), BoolSort())
    p = kd.inductive(
        p,
        base=Implies(q, p(0)),
        step=ForAll([n], And(n >= 0, p(n)), p(n + 1)),
        big=ForAll([n], ForAll([m], g(m) >= n), p(n)),
    )
    kd.prove(Implies(q, p(2)), by=[p.base, p.step])
    # an existential side condition and four recursive premises
    t = Function("test_tree", IntSort(), BoolSort())
    t = kd.inductive(
        t,
        leaf=ForAll([n], Exists([k], n == 2 * k), t(n)),
        node=ForAll([n, m, k, x], t(n), t(m), t(k), t(x), t(n + m + k + x + 1)),
    )
    kd.prove(t(5), by=[t.leaf(0), t.leaf(2), t.node(0, 0, 2, 2)])
    # a lambda in a conclusion and arrays
    A = Const("A", ArraySort(IntSort(), IntSort()))
    arr = Function("test_arr", ArraySort(IntSort(), IntSort()), BoolSort())
    arr = kd.inductive(
        arr,
        zero=arr(Lambda([x], IntVal(0))),
        bump=ForAll([A, x], arr(A), arr(Store(A, x, A[x] + 1))),
    )
    kd.prove(
        ForAll([A], arr(A), ForAll([x], A[x] >= 0)),
        by=[arr.induct(Lambda([A], ForAll([x], A[x] >= 0)))],
    )


def test_many_rules():
    big = Function("test_big", IntSort(), IntSort(), BoolSort())
    rules = {
        f"r{i}": ForAll([x, y], big(x, y), big(x + i, 2 * y + i)) for i in range(1, 20)
    }
    big = kd.inductive(big, r0=big(0, 0), **rules)
    ind = big.induct(Lambda([x, y], And(x >= 0, y >= x)))
    kd.prove(ForAll([x, y], big(x, y), y >= x), by=[ind])


def test_rule_errors():
    f = Function("test_bad", IntSort(), BoolSort())
    g = Function("test_other", IntSort(), BoolSort())
    with pytest.raises(ValueError, match="conclusion"):
        kd.inductive(f, r=ForAll([n], f(n), g(n)))
    # these would make the rules non-monotone, so no least relation need exist
    with pytest.raises(ValueError, match="whole premise"):
        kd.inductive(f, r=ForAll([n], Not(f(n)), f(n + 1)))
    with pytest.raises(ValueError, match="whole premise"):
        kd.inductive(f, r=ForAll([n], f(kd.smt.If(f(0), n, 0))))
    with pytest.raises(ValueError, match="whole premise"):
        kd.inductive(f, r=ForAll([n], ForAll([m], f(m)), f(n)))
    hb = Function("test_hb", BoolSort(), BoolSort())
    with pytest.raises(ValueError, match="whole premise"):
        kd.inductive(hb, r=hb(Not(hb(True))))
    with pytest.raises(ValueError, match="clashes"):
        kd.inductive(f, cases=f(0))
    with pytest.raises(ValueError, match="at least one rule"):
        kd.inductive(f)
    kd.inductive(f, r=f(0))
    with pytest.raises(ValueError, match="already defined"):  # e.g. a rerun cell
        kd.inductive(f, r=f(1))
    h = kd.define("test_hdef", [n], n > 0)
    with pytest.raises(ValueError, match="already defined"):
        kd.inductive(h, r=h(1))


def test_indrel_wrapper():
    ev = Function("test_ev", IntSort(), BoolSort())
    ev = kd.inductive(ev, ev_0=ev(0), ev_SS=ForAll([n], ev(n), ev(n + 2)))
    assert isinstance(ev, kd.IndRel) and ev.decl.name() == "test_ev"
    assert ev(n).eq(ev.decl(n)) and list(ev.rules) == ["ev_0", "ev_SS"]
    with pytest.raises(AttributeError, match="no rule or attribute ev_S"):
        ev.ev_S


lemma_db_ev = Function("test_db_ev", IntSort(), BoolSort())
lemma_db_ev = kd.inductive(lemma_db_ev, db_0=lemma_db_ev(0))


def test_lemma_db_sees_indrel_proofs():
    names = [k for k in kd.utils.lemma_db() if ".lemma_db_ev." in k]
    assert sorted(k.rsplit(".", 1)[1] for k in names) == ["cases", "db_0"]


def test_linductive_parses_datatypes():
    T = kd.linductive(
        "inductive test_tree_dt where | leaf : test_tree_dt | node : test_tree_dt -> test_tree_dt -> test_tree_dt"
    )
    assert T.num_constructors() == 2
