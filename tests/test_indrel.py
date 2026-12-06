import pytest

import kdrag as kd
import kdrag.config
from kdrag.contrib.recursion import indrel, indrel_axiom
from kdrag.smt import (
    And,
    ArraySort,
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


class Impl:
    """One implementation, adding a suffix so that definitions do not clash"""

    def __init__(self, tag, define):
        self.tag, self.define = tag, define

    def __call__(self, name, *args):
        return self.define(f"{name}_{self.tag}", *args)


@pytest.fixture(params=["proved", "axiom"])
def define_indrel(request):
    mod = indrel if request.param == "proved" else indrel_axiom
    return Impl(request.param, mod.define_indrel)


def instantiate(induct, P):
    pf = kd.kernel.instan([P], induct)
    thm = kd.rewrite.beta(pf.thm)
    assert isinstance(thm, BoolRef)
    return kd.prove(thm, by=[pf])


def test_ev(define_indrel):
    def body(ev):
        return Or(x == 0, Exists([n], And(x == n + 2, ev(n))))

    ev, induct = define_indrel("test_ev", [x], body)
    # the definition is the fixed point equation
    kd.prove(ForAll([x], ev(x) == body(ev)), by=[ev.defn])
    # the rule shapes follow from the definition
    kd.prove(ev(0), by=[ev.defn])
    kd.prove(ForAll([n], ev(n), ev(n + 2)), by=[ev.defn])
    parity = kd.prove(
        ForAll([x], ev(x), x % 2 == 0),
        by=[instantiate(induct, Lambda([x], x % 2 == 0))],
    )
    kd.prove(Not(ev(1)), by=[parity])
    kd.prove(ev(4), by=[ev.defn])
    # rule induction also gives the premise ev(n), here enough without ev.defn
    kd.prove(
        ForAll([x], ev(x), x > 0, ev(x - 2)),
        by=[instantiate(induct, Lambda([x], Implies(x > 0, ev(x - 2))))],
    )


def test_le_argument_order(define_indrel):
    le, induct = define_indrel(
        "test_le", [x, y], lambda le: Or(x == y, Exists([m], And(y == m + 1, le(x, m))))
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


def test_arguments_of_different_sorts(define_indrel):
    # parity(n, b): b says whether n is even. A swapped argument order in the
    # induction schema would be ill-sorted rather than subtly wrong.
    b, c = Bools("b c")
    parity, induct = define_indrel(
        "test_parity",
        [n, b],
        lambda parity: Or(
            And(n == 0, b), Exists([m, c], And(n == m + 1, b == Not(c), parity(m, c)))
        ),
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


def test_missing_guard_is_still_nat(define_indrel):
    # no x >= 0 guard needed: a negative x would need an ever more negative start
    nat, induct = define_indrel("test_nat", [x], lambda nat: Or(x == 0, nat(x - 1)))
    kd.prove(ForAll([x], nat(x), x >= 0), by=[instantiate(induct, Lambda([x], x >= 0))])
    kd.prove(nat(2), by=[nat.defn(2), nat.defn(1), nat.defn(0)])


def test_no_base_case_is_empty(define_indrel):
    # nat(x) == nat(x - 1) also holds of everything; the least fixed point is empty
    nat, induct = define_indrel("test_nobase", [x], lambda nat: nat(x - 1))
    kd.prove(
        ForAll([x], Not(nat(x))), by=[instantiate(induct, Lambda([x], BoolVal(False)))]
    )


def test_accessibility_on_int_is_empty(define_indrel):
    # an infinitary premise: x is accessible if everything below it is.
    # < on Int has infinite descending chains, so nothing is accessible.
    acc, induct = define_indrel("test_acc", [x], lambda acc: ForAll([y], y < x, acc(y)))
    kd.prove(
        ForAll([x], Not(acc(x))), by=[instantiate(induct, Lambda([x], BoolVal(False)))]
    )


def test_assumes_do_not_relativize_induction(define_indrel):
    # xa.assumes == (xa >= 0). A ForAll that added it would make the induction
    # principle only about xa >= 0, and it could not show that f(-2) fails.
    x0 = Int("x0")
    xa = Const("xa", Lambda([x0], x0 >= 0))
    f, induct = define_indrel("test_assumes", [xa], lambda f: Or(xa == -1, f(xa - 1)))
    kd.prove(f(0), by=[f.defn(0), f.defn(-1)])
    kd.prove(Not(f(-2)), by=[instantiate(induct, Lambda([x0], x0 >= -1))])


@pytest.mark.xfail(
    strict=True, reason="#154: definitions may mention undefined symbols"
)
def test_negation_hidden_in_earlier_definition(define_indrel):
    ev = Function(f"test_hidden_{define_indrel.tag}", IntSort(), BoolSort())
    not_ev = kd.define(f"test_not_hidden_{define_indrel.tag}", [x], Not(ev(x)))
    with pytest.raises(ValueError):
        define_indrel("test_hidden", [x], lambda ev: not_ev(x))


def test_monotone_bodies(define_indrel):
    # The proved version only needs z3 to prove monotonicity. The axiom version
    # accepts only syntactically positive bodies, so it rejects most of these.
    define_indrel(
        "test_pos", [x], lambda f: Implies(x > 0, And(f(x), ForAll([m], f(m))))
    )
    monotone = [
        lambda f: Not(Not(f(x))),
        lambda f: Eq(f(x), BoolVal(True)),
        lambda f: If(f(x), BoolVal(True), BoolVal(False)),
        lambda f: Lambda([m], f(m))[x],
        lambda f: f(If(f(0), x, 0)),  # when f(0) fails, this is f(0)
    ]
    for i, body in enumerate(monotone):
        if define_indrel.tag == "axiom":
            with pytest.raises(ValueError, match="positively"):
                define_indrel(f"test_mono{i}", [x], body)
        else:
            define_indrel(f"test_mono{i}", [x], body)
    nonmonotone = [
        lambda f: Not(f(x)),
        lambda f: Implies(f(0), f(x)),
        lambda f: If(f(0), f(x), x > 0),
        lambda f: If(x > 0, Not(f(x)), f(x)),
        lambda f: If(f(x), BoolVal(False), BoolVal(True)),  # the liar, through If
    ]
    for i, body in enumerate(nonmonotone):
        with pytest.raises(ValueError, match="monotonically|positively"):
            define_indrel(f"test_nonmono{i}", [x], body)


def test_graph_of_recursive_function(define_indrel):
    # The graph of f(x) = If(x <= 0, 0, f(x - 1) + 1), with the recursive call
    # through an array g that only matters at x - 1. x and y only occur under
    # binders, so z3 has no triggers for them. Rule induction used to rely on
    # finding some anyway, and timed out in some contexts (not reproduced here).
    g, h = Consts("g h", ArraySort(IntSort(), IntSort()))

    def body(g):
        return If(x <= 0, 0, g[x - 1] + 1)

    def calls(m):
        return And(x > 0, m == x - 1)

    respects = kd.prove(
        ForAll([x, g, h], ForAll([m], calls(m), g[m] == h[m]), body(g) == body(h))
    )
    G, induct = define_indrel(
        "test_graph",
        [x, y],
        lambda G: Exists([g], And(y == body(g), ForAll([m], calls(m), G(m, g[m])))),
    )
    # the graph is single-valued
    kd.prove(
        ForAll([x, y], G(x, y), ForAll([k], G(x, k), k == y)),
        by=[
            instantiate(induct, Lambda([x, y], ForAll([k], G(x, k), k == y))),
            G.defn,
            respects,
        ],
    )


def test_big_step_semantics(define_indrel):
    Expr = kd.Inductive(f"test_indrel_expr_{define_indrel.tag}")
    Expr.declare("Lit", ("lit_val", IntSort()))
    Expr.declare("Add", ("add_l", Expr), ("add_r", Expr))
    Expr.declare("Neg", ("neg_e", Expr))
    Expr = Expr.create()
    e, a, b = Consts("e a b", Expr)
    ev, induct = define_indrel(
        "test_bigstep",
        [e, x],
        lambda ev: Or(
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


def test_define_indrel_errors(define_indrel, monkeypatch):
    # redefinition is rejected by define, which kdrag.all relaxes
    monkeypatch.setattr(kd.config, "strict_define", True)
    with pytest.raises(ValueError, match="monotonically|positively"):
        define_indrel("test_bad", [x], lambda f: Not(f(x)))
    with pytest.raises(ValueError, match="distinct constants"):
        define_indrel("test_bad", [x, x], lambda f: x == 0)
    define_indrel("test_bad", [x], lambda f: x == 0)
    with pytest.raises(ValueError, match="Redefining"):
        define_indrel("test_bad", [x], lambda f: x == 1)
    kd.define(f"test_bad_def_{define_indrel.tag}", [x], x > 0)
    with pytest.raises(ValueError, match="Redefining"):
        define_indrel("test_bad_def", [x], lambda f: x == 1)
