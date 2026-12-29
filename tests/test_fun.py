import pytest

import kdrag as kd
from kdrag import Fun, prove
from kdrag.smt import Consts, Exists, ForAll, Function, If, Implies, Ints, IntSort

x, y = Ints("x y")


def test_fun_names_binders_and_passes_goal_last():
    seen = []

    def body(a, b, goal):
        seen.extend([a, b, goal])
        return prove(goal)

    pf = Fun(ForAll([x, y], y > 0, x + y > x), body)
    a, b, goal = seen
    assert str(a).startswith("a!") and str(b).startswith("b!")
    assert goal.eq(Implies(b > 0, a + b > a))
    assert pf.thm.eq(ForAll([x, y], Implies(y > 0, x + y > x)))


def test_fun_opens_consecutive_quantifiers():
    thm = ForAll([x], ForAll([y], x + y == y + x))
    assert Fun(thm, lambda a, b, goal: prove(goal)).thm.eq(thm)


def test_fun_instantiates_lemmas_at_the_binders():
    sq1 = kd.define("test_fun_sq1", [x], x * x + 1)
    sq1_pos = prove(ForAll([x], sq1(x) > 0), by=[sq1.defn])
    thm = ForAll([x, y], sq1(x) + sq1(y) > 0)
    pf = Fun(thm, lambda a, b, goal: prove(goal, by=[sq1_pos(a), sq1_pos(b)]))
    assert pf.thm.eq(thm)


def test_fun_name_count_errors():
    thm = ForAll([x, y], x + y == y + x)
    with pytest.raises(ValueError, match="Need 2 names"):
        Fun(thm, lambda a, goal: prove(goal))
    with pytest.raises(ValueError, match="No ∀ left"):
        Fun(thm, lambda a, b, c, goal: prove(goal))


def test_fun_rejects_star_args_and_defaults():
    thm = ForAll([x], x == x)
    with pytest.raises(ValueError, match="plain positional"):
        Fun(thm, lambda *args: prove(args[-1]))
    with pytest.raises(ValueError, match="plain positional"):
        Fun(thm, lambda a, goal=None: prove(goal))


def test_fun_rejects_a_proof_of_the_wrong_goal():
    with pytest.raises(ValueError, match="proof of its goal"):
        Fun(ForAll([x], x == x), lambda a, goal: prove(a + 0 == a))


def test_by_method_takes_lemmas_variadically():
    sq = kd.define("test_by_sq", [x], x * x)
    sq_nonneg = ForAll([x], sq(x) >= 0).by(sq.defn)
    pf = (sq(x) + sq(y) >= 0).by(sq_nonneg(x), sq_nonneg(y))
    assert pf.thm.eq(sq(x) + sq(y) >= 0)


def test_exact_method_infers_the_instance():
    add_comm = ForAll([x, y], x + y == y + x).by()
    assert (3 + y == y + 3).exact(add_comm).thm.eq(3 + y == y + 3)


def test_fun_method_and_decorator():
    add_comm = ForAll([x, y], x + y == y + x).by()
    thm = ForAll([x], x + 1 == 1 + x)
    assert thm.fun(lambda a, goal: goal.by(add_comm(a, 1))).thm.eq(thm)

    @thm.fun
    def succ_comm(a, goal):
        h = add_comm(a, 1)
        return goal.by(h)

    assert succ_comm.thm.eq(thm)


def test_induct():
    f = Function("test_induct_f", IntSort(), IntSort(), IntSort())
    f = kd.define("test_induct_f", [x, y], If(x <= 0, y, f(x - 1, y + 1)))
    # `y` changes in the recursive call, so the hypothesis must hold for all `y`
    thm = ForAll([x, y], x >= 0, f(x, y) == x + y)
    assert thm.induct(f.defn).thm.eq(thm)
    with pytest.raises(ValueError, match="auto failed"):
        ForAll([x, y], f(x, y) == x + y).induct(f.defn, timeout=100)
    with pytest.raises(ValueError, match="induct needs a ForAll"):
        Exists([x], x == x).induct()


def test_induct_cases():
    L = kd.Inductive("InductCasesList")
    L.declare("Nil")
    L.declare("Cons", ("head", IntSort()), ("tail", L))
    L = L.create()
    xs, ys = Consts("xs ys", L)
    app = Function("test_induct_app", L, L, L)
    body = If(L.is_Nil(xs), ys, L.Cons(xs.head, app(xs.tail, ys)))
    app = kd.define("test_induct_app", [xs, ys], body)
    app_nil = ForAll([ys], app(L.Nil, ys) == ys).by(app.defn)
    thm = ForAll([xs], app(xs, L.Nil) == xs)

    # Each case has its own lemmas, one or a list
    assert thm.induct(Nil=app_nil, Cons=[app.defn]).thm.eq(thm)
    # and does not have those of the others
    with pytest.raises(ValueError, match="auto failed"):
        thm.induct(Nil=[app.defn], timeout=100)

    with pytest.raises(ValueError, match=r"no case \['Snoc'\], only \['Nil', 'Cons'\]"):
        thm.induct(Snoc=app.defn)
    with pytest.raises(ValueError, match=r"induct on Int has no case \['succ'\]"):
        ForAll([x], x == x).induct(succ=[])
