import pytest

import kdrag as kd
from kdrag.smt import (
    And,
    BoolRef,
    Bools,
    Const,
    Consts,
    Int,
    BoolSort,
    BoolVal,
    Eq,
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
    thm = kd.rewrite.beta(pf.thm)
    assert isinstance(thm, BoolRef)
    return kd.prove(thm, by=[pf])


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


def test_arguments_of_different_sorts():
    # parity(n, b): b says whether n is even. A swapped argument order in the
    # induction schema would be ill-sorted rather than subtly wrong.
    b, c = Bools("b c")
    parity = Function("test_parity", IntSort(), BoolSort(), BoolSort())
    parity, induct = kd.define_indrel(
        "test_parity",
        [n, b],
        Or(And(n == 0, b), Exists([m, c], And(n == m + 1, b == Not(c), parity(m, c)))),
    )
    kd.prove(
        parity(2, True),
        by=[parity.defn(2, True), parity.defn(1, False), parity.defn(0, True)],
    )
    kd.prove(
        ForAll([n, b], parity(n, b), b == (n % 2 == 0)),
        by=[instantiate(induct, Lambda([n, b], b == (n % 2 == 0)))],
    )


# Only monotonicity is needed: the least fixed point of a monotone body always
# exists (Knaster–Tarski), with no well-foundedness condition on the recursion.


def test_missing_guard_is_still_nat():
    # no x >= 0 guard needed: a negative x would need an ever more negative start
    nat = Function("test_nat", IntSort(), BoolSort())
    nat, induct = kd.define_indrel("test_nat", [x], Or(x == 0, nat(x - 1)))
    kd.prove(ForAll([x], nat(x), x >= 0), by=[instantiate(induct, Lambda([x], x >= 0))])
    kd.prove(nat(2), by=[nat.defn(2), nat.defn(1), nat.defn(0)])


def test_no_base_case_is_empty():
    # nat(x) == nat(x - 1) also holds of everything; the least fixed point is empty
    nat = Function("test_nobase", IntSort(), BoolSort())
    nat, induct = kd.define_indrel("test_nobase", [x], nat(x - 1))
    kd.prove(
        ForAll([x], Not(nat(x))), by=[instantiate(induct, Lambda([x], BoolVal(False)))]
    )


def test_accessibility_on_int_is_empty():
    # an infinitary premise: x is accessible if everything below it is.
    # < on Int has infinite descending chains, so nothing is accessible.
    acc = Function("test_acc", IntSort(), BoolSort())
    acc, induct = kd.define_indrel("test_acc", [x], ForAll([y], y < x, acc(y)))
    kd.prove(
        ForAll([x], Not(acc(x))), by=[instantiate(induct, Lambda([x], BoolVal(False)))]
    )


def test_assumes_do_not_relativize_induction():
    # xa.assumes == (xa >= 0). A ForAll that added it would make the induction
    # principle only about xa >= 0, and it could not show that f(-2) fails.
    x0 = Int("x0")
    xa = Const("xa", Lambda([x0], x0 >= 0))
    f = Function("test_assumes", IntSort(), BoolSort())
    f, induct = kd.define_indrel("test_assumes", [xa], Or(xa == -1, f(xa - 1)))
    kd.prove(f(0), by=[f.defn(0), f.defn(-1)])
    kd.prove(Not(f(-2)), by=[instantiate(induct, Lambda([x0], x0 >= -1))])


@pytest.mark.xfail(
    strict=True, reason="#154: definitions may mention undefined symbols"
)
def test_negation_hidden_in_earlier_definition():
    ev = Function("test_hidden", IntSort(), BoolSort())
    kd.define("test_not_hidden", [x], Not(ev(x)))
    not_ev = Function("test_not_hidden", IntSort(), BoolSort())
    with pytest.raises(ValueError):
        kd.define_indrel("test_hidden", [x], not_ev(x))


def test_monotonicity_is_semantic():
    # z3 proves monotonicity, so monotone bodies need not be syntactically positive
    monotone = [
        lambda f: Implies(x > 0, And(f(x), ForAll([m], f(m)))),
        lambda f: Not(Not(f(x))),
        lambda f: Eq(f(x), BoolVal(True)),
        lambda f: If(f(x), BoolVal(True), BoolVal(False)),
        lambda f: Lambda([m], f(m))[x],
        lambda f: f(If(f(0), x, 0)),  # when f(0) fails, this is f(0)
    ]
    for i, mk in enumerate(monotone):
        f = Function(f"test_mono{i}", IntSort(), BoolSort())
        kd.define_indrel(f"test_mono{i}", [x], mk(f))
    nonmonotone = [
        lambda f: Not(f(x)),
        lambda f: Implies(f(0), f(x)),
        lambda f: If(f(0), f(x), x > 0),
        lambda f: If(x > 0, Not(f(x)), f(x)),
        lambda f: If(f(x), BoolVal(False), BoolVal(True)),  # the liar, through If
    ]
    for i, mk in enumerate(nonmonotone):
        f = Function(f"test_nonmono{i}", IntSort(), BoolSort())
        with pytest.raises(ValueError, match="monotonically"):
            kd.define_indrel(f"test_nonmono{i}", [x], mk(f))


def test_big_step_semantics():
    Expr = kd.Inductive("test_indrel_expr")
    Expr.declare("Lit", ("lit_val", IntSort()))
    Expr.declare("Add", ("add_l", Expr), ("add_r", Expr))
    Expr.declare("Neg", ("neg_e", Expr))
    Expr = Expr.create()
    e, a, b = Consts("e a b", Expr)
    ev = Function("test_bigstep", Expr, IntSort(), BoolSort())
    ev, induct = kd.define_indrel(
        "test_bigstep",
        [e, x],
        Or(
            e == Expr.Lit(x),
            Exists(
                [a, b, n, m], And(e == Expr.Add(a, b), ev(a, n), ev(b, m), x == n + m)
            ),
            Exists([a, n], And(e == Expr.Neg(a), ev(a, n), x == -n)),
        ),
    )
    one, two = Expr.Lit(1), Expr.Lit(2)
    kd.prove(
        ev(Expr.Add(one, Expr.Neg(two)), -1),
        by=[ev.defn(Expr.Add(one, Expr.Neg(two)), -1), ev.defn(one, 1)]
        + [ev.defn(Expr.Neg(two), -2), ev.defn(two, 2)],
    )


def test_define_indrel_errors(monkeypatch):
    # redefinition is rejected by define, which kdrag.all relaxes
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = Function("test_bad", IntSort(), BoolSort())
    with pytest.raises(ValueError, match="monotonically"):
        kd.define_indrel("test_bad", [x], Not(f(x)))
    with pytest.raises(ValueError, match="distinct constants"):
        kd.define_indrel("test_bad", [x, x], x == 0)
    kd.define_indrel("test_bad", [x], x == 0)
    with pytest.raises(ValueError, match="Redefining"):
        kd.define_indrel("test_bad", [x], x == 1)
    kd.define("test_bad_def", [x], x > 0)
    with pytest.raises(ValueError, match="Redefining"):
        kd.define_indrel("test_bad_def", [x], x == 1)
