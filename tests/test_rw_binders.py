import pytest

import kdrag as kd
import kdrag.smt as smt
import kdrag.theories.zf.zf as zf
from kdrag.smt import And, ForAll, If, Implies, Lambda

I, R = smt.IntSort(), smt.RealSort()
i, j, k, n = smt.Ints("i j k n")
x = smt.Real("x")
absi = kd.define("absi_rw", [k], If(k >= 0, k, -k))
abs_of_nonneg = ForAll(k, k >= 0, absi(k) == k).by(absi.defn)
add_zero = ForAll(x, x + 0 == x).by()


def test_rw_under_exists():
    """#100: rewrite with elem_sing under the ∃B that bigunion_ax introduces."""
    y = smt.Const("y", zf.ZFSet)
    l = kd.Lemma(ForAll(y, zf.bigunion(zf.sing(y)) == y))
    y = l.fix()
    l.rw(zf.ext_ax)
    z = l.fix()
    l.rw(zf.bigunion_ax)
    l.rw(zf.elem_sing)
    B = smt.Const("B", zf.ZFSet)
    assert l.goal.arg(0).eq(smt.Exists(B, And(B == y, zf.elem(z, B))))
    l.simp()
    l.qed()


def test_rw_premise_under_lambda_assumes_guard():
    G = smt.Function("G", smt.ArraySort(I, I), smt.BoolSort())
    gen = lambda f: Lambda(i, If(And(0 <= i, i < n), f(i), 0))
    l = kd.Lemma(G(gen(lambda i: absi(i) + 1)) == G(gen(lambda i: i + 1)))
    l.rw(abs_of_nonneg)
    assert l.goal.eq(ForAll(i, Implies(And(i >= 0, i < n), i >= 0)))
    l.auto()
    l.auto()
    l.qed()


def test_rw_premise_under_lambda_on_bound_variable():
    G = smt.Function("G", smt.ArraySort(I, I), smt.BoolSort())
    l = kd.Lemma(G(Lambda(i, absi(i * i) + 1)) == G(Lambda(i, i * i + 1)))
    l.rw(abs_of_nonneg)
    assert l.goal.eq(ForAll(i, i * i >= 0))
    l.auto()
    l.auto()
    l.qed()


def test_rw_closed_premise_under_lambda():
    F = smt.Function("F", smt.ArraySort(I, I), smt.BoolSort())
    l = kd.Lemma(Implies(n >= 1, F(Lambda(i, absi(n) * i)) == F(Lambda(i, n * i))))
    l.intro()
    l.rw(abs_of_nonneg, by=[])
    l.auto()
    l.qed()


@pytest.mark.parametrize("seed", [0, 3, 9, 14])
def test_rw_nested_guarded_lambdas(seed):
    """The #129 shape: z3 can't lift an equality of these lambdas itself."""
    smt.set_param("smt.random_seed", seed)
    M = smt.Const("M", smt.ArraySort(I, smt.ArraySort(I, R)))

    def g2(f):
        inner = Lambda(j, If(And(0 <= j, j < 4), f(i, j), smt.RealVal(0)))
        return Lambda(i, If(And(0 <= i, i < n), inner, smt.K(I, smt.RealVal(0))))

    H = smt.Function("H", g2(lambda i, j: M[i][j]).sort(), smt.BoolSort())
    l = kd.Lemma(H(g2(lambda i, j: M[i][j] + 0)) == H(g2(lambda i, j: M[i][j])))
    l.rw(add_zero)
    l.auto()
    l.qed()
    smt.set_param("smt.random_seed", 0)


def test_rw_hypothesis_under_binder():
    f = smt.Function("f", I, I)
    l = kd.Lemma(Implies(ForAll(k, f(k) == k + 1), ForAll(i, f(i) > i)))
    l.intro()
    l.rw(0)
    assert l.goal.eq(ForAll(i, i + 1 > i))
    l.auto()
    l.qed()


def test_rw_left_to_right():
    f, y = smt.Function("f", R, R), smt.Real("y")
    l = kd.Lemma(f(x + 0) == f(y + 0))
    l.rw(add_zero)
    assert l.goal.eq(f(x) == f(y + 0))


def test_rw_alpha_equivalent_instance():
    """A rule instantiated at a lambda with other binder names still applies."""
    y = smt.Real("y")
    P = smt.Const("P", smt.ArraySort(R, R))
    F = smt.Function("F", smt.ArraySort(R, R), smt.BoolSort())
    Gf = kd.define("Gf_rw", [P], F(P))
    l = kd.Lemma(Implies(F(Lambda(y, y + 1)), Gf(Lambda(x, x + 1))))
    l.rw(Gf.defn(Lambda(y, y + 1)))
    assert l.goal.eq(Implies(F(Lambda(y, y + 1)), F(Lambda(y, y + 1))))
    l.auto()
    l.qed()


def test_rw_undetermined_variables():
    v, m = smt.Ints("v m")
    rule = ForAll([v, m], v + m - m == v).by()
    l = kd.Lemma(n > 0)
    with pytest.raises(ValueError, match="does not determine"):
        l.rw(rule, rev=True)
