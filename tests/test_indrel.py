import pytest

import kdrag as kd
from kdrag.smt import (
    And,
    BoolSort,
    Exists,
    ForAll,
    Function,
    If,
    Implies,
    Ints,
    IntSort,
    Lambda,
    Not,
    Or,
)

x, y, n, m, k = Ints("x y n m k")


def instantiate(induct, P):
    pf = kd.kernel.instan([P], induct)
    return kd.prove(kd.rewrite.beta(pf.thm), by=[pf])


def test_ev():
    ev = Function("test_ev", IntSort(), BoolSort())
    body = Or(x == 0, Exists([n], And(x == n + 2, ev(n))))
    ev, induct = kd.define_indrel("test_ev", [x], body)
    # the definition is the fixed point equation
    kd.prove(ForAll([x], ev(x) == body), by=[ev.defn])
    # the rule shapes follow from the definition
    kd.prove(ev(0), by=[ev.defn])
    kd.prove(ForAll([n], ev(n), ev(n + 2)), by=[ev.defn])
    parity = kd.prove(
        ForAll([x], ev(x), x % 2 == 0),
        by=[instantiate(induct, Lambda([x], x % 2 == 0))],
    )
    kd.prove(Not(ev(1)), by=[parity])
    kd.prove(ev(4), by=[ev.defn])


def test_le_argument_order():
    le = Function("test_le", IntSort(), IntSort(), BoolSort())
    le, induct = kd.define_indrel(
        "test_le", [x, y], Or(x == y, Exists([m], And(y == m + 1, le(x, m))))
    )
    # argument order matters here: le(x, y) → x ≤ y but not y ≤ x
    kd.prove(
        ForAll([x, y], le(x, y), x <= y),
        by=[instantiate(induct, Lambda([x, y], x <= y))],
    )
    le_n = kd.prove(ForAll([n], le(n, n)), by=[le.defn])
    le_S = kd.prove(ForAll([n, m], le(n, m), le(n, m + 1)), by=[le.defn])
    ind = instantiate(induct, Lambda([m, k], ForAll([n], le(n, m), le(n, k))))
    kd.prove(ForAll([n, m, k], le(n, m), le(m, k), le(n, k)), by=[ind, le_n, le_S])


def test_positive():
    f = Function("test_pos", IntSort(), BoolSort())
    assert kd.kernel.positive(f, Implies(x > 0, And(f(x), ForAll([m], f(m)))))
    assert kd.kernel.positive(f, If(x == 0, x > 0, f(x - 1)))
    for e in [
        Not(f(x)),
        Implies(f(0), f(x)),
        f(x) == True,
        If(f(0), f(x), x > 0),
        If(x > 0, Not(f(x)), f(x)),
        f(If(f(0), x, 0)),
        Lambda([m], f(m))[x],
    ]:
        assert not kd.kernel.positive(f, e), e


def test_define_indrel_errors():
    f = Function("test_bad", IntSort(), BoolSort())
    with pytest.raises(ValueError, match="positively"):
        kd.define_indrel("test_bad", [x], Not(f(x)))
    with pytest.raises(ValueError, match="distinct constants"):
        kd.define_indrel("test_bad", [x, x], x == 0)
    kd.define_indrel("test_bad", [x], x == 0)
    with pytest.raises(ValueError, match="already defined"):
        kd.define_indrel("test_bad", [x], x == 1)
    # a definition that already mentions the relation could hide a negation
    g = Function("test_hidden", IntSort(), BoolSort())
    kd.define("test_not_hidden", [x], Not(g(x)))
    with pytest.raises(ValueError, match="already used in the definition"):
        kd.define_indrel("test_hidden", [x], x == 0)
    kd.define("test_bad_def", [x], x > 0)
    with pytest.raises(ValueError, match="already defined"):
        kd.define_indrel("test_bad_def", [x], x == 1)
