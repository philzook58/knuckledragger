import kdrag.contrib.junk_drawer.theories.nat as nat
import kdrag as kd
import kdrag.smt as smt
import kdrag.rewrite as rw
from kdrag.contrib.reflect2 import reflect
def test_add():
    rules = [nat.add_Z, nat.add_S] # [rw.rewrite_of_expr(rule) for rule in [nat.add_Z, nat.add_S]]
    assert kd.rewrite.rewrite(nat.S(nat.Z) + nat.Z, rules).eq(nat.S(nat.Z))

def test_rewrite():
    x, y, z = smt.Reals("x y z")
    succ_0 = smt.ForAll([x], x + 0 == x)
    succ_0_rule = rw.rewrite_of_expr(succ_0)
    vs, lhs, rhs, pf = succ_0_rule
    assert rw.rewrite1(y + 0, vs, lhs, rhs).eq(y)
    t = (y + 0) + 0
    assert rw.rewrite_once(t, [succ_0_rule]).eq(y)
    assert rw.rewrite(t, [succ_0]).eq(y)

    succ_0 = kd.prove(succ_0)
    assert kd.tactics.simp(t, by=[succ_0]).thm.eq(t == y)

    x,y,z = smt.Reals("x y z")
    assert len((((x + x) + x) + x).children()) == 2
    assert rw.rewrite(((x + x) + x) + x, [smt.ForAll([x,y,z], (x + y) + z == x + (y + z))]).arg(0).eq(x)

    

def test_beta_keeps_outer_vars_and_avoids_capture():
    x, y, z = smt.Ints("x y z")
    f = smt.Function("f", smt.IntSort(), smt.IntSort(), smt.IntSort())
    # The lambda body mentions the outer binder y
    t = smt.Lambda([y], smt.Lambda([z], f(z, y))[3])
    assert kd.rewrite.beta(t).eq(smt.Lambda([y], f(3, y)))
    # The argument x + 1 goes under a binder also named x
    t = smt.Lambda([x], smt.Lambda([z], smt.Exists([x], f(x, z) > 0))[x + 1])
    t2 = kd.rewrite.beta(t)
    assert not kd.rewrite.has_beta_redex(t2)
    kd.prove(t == t2)
    assert not t2.eq(smt.Lambda([x], smt.Exists([x], f(x, x + 1) > 0)))


def test_unfold_and_ext_beta_reduce():
    x, y = smt.Ints("x y")
    F = smt.Array("F", smt.IntSort(), smt.IntSort())
    add = kd.define("beta_test_add", [x], smt.Lambda([y], x + y))
    shift = kd.define("beta_test_shift", [F], smt.Lambda([x], F[x + 1]))
    l = kd.Lemma(shift(add(y)) == add(y + 1))
    l.unfold(shift, add)
    assert not kd.rewrite.has_beta_redex(l.top_goal().goal)
    l.ext()
    assert not kd.rewrite.has_beta_redex(l.top_goal().goal)
    l.fix()
    l.auto()
    l.qed()


def test_simp_continues_after_a_pass_that_only_unfolds():
    @reflect
    def sumn(x: int) -> int:
        acc = 0
        for i in range(x):
            acc += i
        return acc

    # sumn(4) unfolds to a call of the loop function, which z3 cannot simplify.
    assert rw.full_simp(sumn.term(4)).eq(smt.IntVal(6))
    trace = []
    assert rw.simp(sumn.term(4), trace=trace, max_iter=10).eq(smt.IntVal(6))
    kd.prove(sumn.term(4) == 6, by=trace)
