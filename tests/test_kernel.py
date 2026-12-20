import pytest
import kdrag.smt as smt

import kdrag as kd
import kdrag.contrib.junk_drawer.theories.nat
import kdrag.int as int_
import kdrag.real as R
import kdrag.contrib.junk_drawer.theories.bitvec as bitvec
import kdrag.contrib.junk_drawer.theories.real.complex as complex
import kdrag.contrib.junk_drawer.theories.algebra.group as group
import kdrag.contrib.junk_drawer.theories as datatypes
import kdrag.contrib.junk_drawer.theories.logic.axioms as axioms
import re

if smt.solver != smt.VAMPIRESOLVER:
    import kdrag.contrib.junk_drawer.theories.real.interval

import kdrag.contrib.junk_drawer.theories.seq as seq

import kdrag.utils as utils


def test_axiom_rejects_non_bool():
    with pytest.raises(TypeError):
        kd.axiom(smt.IntVal(1))  # type: ignore[arg-type]


def test_define_single_argument():
    x = smt.Int("single_define_x")
    f = kd.define("single_argument_definition", x, x + 1)
    assert f.arity() == 1
    assert f.domain(0) == smt.IntSort()
    assert f.defn(x).thm.eq(f(x) == x + 1)
    kd.prove(f(3) == 4, by=[f.defn])


def test_define_nullary():
    f = kd.kernel.define("nullary_definition", [], smt.IntVal(42))
    assert isinstance(f, smt.FuncDeclRef)
    assert f.arity() == 0
    kd.prove(f() == 42, by=[f.defn])


@pytest.mark.parametrize(
    "body",
    [smt.IntVal(42), smt.BoolVal(True), smt.K(smt.IntSort(), smt.RealVal(0))],
)
def test_define_const(body):
    c = kd.define_const("defined_constant_" + str(body.sort()), body)
    assert isinstance(c, smt.ExprRef)
    assert c.sort() == body.sort()
    assert c.defn.thm.eq(smt.Eq(c, body))
    assert kd.rewrite.unfold(c).eq(body)


def test_true_infer():
    kd.prove(smt.BoolVal(True))


def test_proof_call_forall_then_implies():
    x = smt.Int("x")
    pf = kd.prove(smt.ForAll([x], smt.Implies(x > 0, x >= 0)))
    positive = kd.prove(smt.IntVal(1) > 0)
    assert pf(1, positive).thm.eq(smt.IntVal(1) >= 0)


def test_proof_call_implies_then_forall():
    x = smt.Int("x")
    pf = kd.prove(smt.Implies(smt.BoolVal(True), smt.ForAll([x], x == x)))
    truth = kd.prove(smt.BoolVal(True))
    assert pf(truth, 1).thm.eq(smt.IntVal(1) == 1)


def test_proof_call_nested_forall_with_different_arities():
    x, y, z = smt.Ints("x y z")
    pf = kd.prove(smt.ForAll([x], smt.ForAll([y, z], x + y + z == z + y + x)))
    assert pf(1, 2, 3).thm.eq(smt.IntVal(1) + 2 + 3 == smt.IntVal(3) + 2 + 1)


def test_have_returns_formula_for_obtain():
    x = smt.Int("x")
    l = kd.Lemma(smt.Exists(x, x > 0))
    formula = smt.Exists(x, x == 1)
    witness = l.have(formula, by=[])
    assert witness.eq(formula)
    value, fact = l.obtain(witness)
    assert fact.eq(value == 1)
    l.exists(value)
    l.auto()
    l.qed()


def test_have_returns_formula_for_pending_goal():
    x = smt.Int("x")
    l = kd.Lemma(smt.Implies(x > 0, x > -2))
    l.intro()
    h = l.have(x > -1)
    assert h.eq(x > -1)
    assert l.goal.eq(h)
    l.auto()  # Prove the new fact before continuing the original goal.
    l.auto()
    l.qed()


def test_false_infer():
    with pytest.raises(Exception) as _:
        kd.kernel.prove(smt.BoolVal(False))



def test_explosion():
    a = kd.axiom(smt.BoolVal(False), by="False axiom")
    with pytest.raises(Exception) as _:
        kd.utils.sanity_check_consistency([a])


def test_eq_chain():
    x, y, z = smt.Ints("x y z")
    l1 = kd.axiom(x == y)
    l2 = kd.axiom(y == z)

    @kd.Theorem(x == z)
    def x_eq_z(l):
        l.eq(y, by=[l1])
        l.eq(z, by=[l2])


def test_skolem():
    x, y = smt.Ints("x y")
    z = smt.Real("z")

    thm = smt.Exists([x, y, z], smt.And(x == x, y == y, z == z))
    pf = kd.kernel.prove(thm)
    vs, pf1 = kd.tactics.skolem(pf)
    print(vs, pf1)
    assert smt.Exists(vs, pf1.thm).body().eq(thm.body())

    thm = smt.ForAll([x, y, z], smt.And(x == x, y == y, z == z))
    pf = kd.kernel.prove(thm)
    assert kd.kernel.instan(
        [smt.IntVal(3), smt.IntVal(4), smt.RealVal(5)], pf
    ).thm == smt.And(
        smt.IntVal(3) == smt.IntVal(3),
        smt.IntVal(4) == smt.IntVal(4),
        smt.RealVal(5) == smt.RealVal(5),
    )


def test_datatype():
    Foo = smt.Datatype("Foo")
    Foo.declare("foo", ("bar", smt.IntSort()), ("baz", smt.BoolSort()))
    Foo = Foo.create()
    x = Foo.foo(1, True)
    assert smt.simplify(x.bar).eq(smt.IntVal(1))
    assert smt.simplify(x.baz).eq(smt.BoolVal(True))


def test_qforall():
    x, y = smt.Reals("x y")
    assert kd.QForAll([x], x > 0).eq(smt.ForAll([x], x > 0))
    assert kd.QForAll([x], x == 10, x == 14, x > 0).eq(
        smt.ForAll([x], smt.Implies(x == 10, smt.Implies(x == 14, x > 0)))
    )
    assert kd.QForAll([x, y], x > 0, y > 0).eq(
        smt.ForAll([x, y], smt.Implies(x > 0, y > 0))
    )
    NatI = int_.NatI
    x = smt.Const("x", NatI)
    assert kd.QForAll([x], x == NatI.mk(14)).eq(
        smt.ForAll([x], smt.Implies(x.wf(), x == NatI.mk(14)))
    )


def test_record():
    foo = kd.Struct("foo42890", ("bar", smt.IntSort()), ("baz", smt.BoolSort()))
    assert smt.simplify(foo.mk(1, True).bar).eq(smt.IntVal(1))


def test_seq():
    seq.induct(smt.Const("z", smt.SeqSort(smt.IntSort())), lambda x: x == x)
    seq.Seq(smt.IntSort())


"""
def test_cond():
    c = kd.notation.Cond()
    assert (
        c.when(smt.BoolVal(True))
        .then(smt.IntVal(1))
        .otherwise(smt.IntVal(2))
        .eq(smt.If(smt.BoolVal(True), smt.IntVal(1), smt.IntVal(2)))
    )
    c = kd.notation.Cond()
    assert (
        c.when(smt.BoolVal(True))
        .then(smt.IntVal(1))
        .when(smt.BoolVal(False))
        .then(smt.Int("y"))
        .otherwise(smt.IntVal(2))
        .eq(
            smt.If(
                smt.BoolVal(True),
                smt.IntVal(1),
                smt.If(smt.BoolVal(False), smt.Int("y"), smt.IntVal(2)),
            )
        )
    )
"""


def test_cond():
    x = smt.Real("x")
    assert kd.cond(
        (x > 0, 3 * x), (x < 0, 2 * x), (x == 0, 5 * x), default=smt.Real("undefined")
    ).eq(
        smt.If(
            x > 0,
            3 * x,
            smt.If(x < 0, 2 * x, smt.If(x == 0, 5 * x, smt.Real("undefined"))),
        )
    )
    with pytest.raises(Exception) as _:
        kd.cond((x < 0, 2 * x), (x > 0, 3 * x))


def test_Lemma():
    x = smt.Int("x")
    l = kd.tactics.Lemma(x != x + 1)
    l.have(x != x + 1, by=[])
    l.assumption()
    l.qed()

    p, q, r = smt.Bools("p q r")
    l = kd.tactics.Lemma(smt.Implies(p, p))
    l.qed()

    l = kd.tactics.Lemma(kd.QForAll([p, q], p, q, p))
    p1, q1 = l.fixes()
    l.intro()
    l.cases(p1)
    l.auto()
    l.auto()
    l.qed()

    y = smt.Int("y")
    l = kd.tactics.Lemma(smt.Exists([x, y], smt.And(x == 2, y == 3)))
    l.exists(smt.IntVal(2), smt.IntVal(3))
    l.auto()
    l.qed()

    x, y, z = smt.Ints("x y z")
    P = smt.Function("P", smt.IntSort(), smt.BoolSort())
    myax = kd.axiom(smt.ForAll([z], P(z)))
    l = kd.tactics.Lemma(kd.QForAll([x], P(x)))
    x1 = l.fix()
    l.apply(myax)
    l.qed()

    p, q = smt.Bools("p q")
    l = kd.Lemma(smt.Implies(p, smt.Or(p, q)))
    l.intro()
    l.left()
    l.auto()
    l.qed()

    l = kd.Lemma(smt.Implies(q, smt.Or(p, p, p, q, p)))
    l.intro()
    l.left(3)
    l.auto()
    l.qed()

    l = kd.Lemma(smt.Implies(p, smt.Or(q, q, q, p)))
    l.intro()
    l.right()
    l.qed()

    x = smt.Int("x")
    sqr = kd.define("mysqr90924", [x], x * x)
    l = kd.Lemma(smt.ForAll([x], sqr(x) == x * x))
    l.fix()
    l.unfold(sqr)
    print(l)
    l.auto()
    l.qed()
    l = kd.Lemma(smt.ForAll([x], sqr(sqr(x)) == x * x * x * x))
    l.fix()
    l.unfold(sqr)
    l.unfold(sqr)
    l.auto()
    l.qed()

    x, y = smt.Ints("x y")
    even = kd.define("myeven313", [x], smt.Exists([y], x == 2 * y))
    odd = kd.define("myodd325", [x], smt.Exists([y], x == 2 * y + 1))

    evdef2 = kd.kernel.prove(
        smt.ForAll([x], even(x) == smt.Exists([y], x == 2 * y)), by=[even.defn]
    )
    l = kd.Lemma(kd.QForAll([x], even(x), even(x + 2)))
    x1 = l.fix()
    l.intro()
    l.rw(even.defn)
    l.rw(even.defn, at=0)
    y1, _ = l.obtain(0)
    l.exists(y1 + 1)
    l.auto()
    l.qed()
    # kd.kernel.prove(kd.QForAll([x], even(x), even(x+2)), by=[even.defn])
    # l.exists(y1 + 1)
    # evdef2.thm.body()

    l = kd.Lemma(kd.QForAll([x], even(x), even(x + 2)))
    [
        x1 := l.fix(),
        l.intro(),
        l.rw(even.defn),
        l.rw(even.defn, at=0),
        y1 := l.obtain(0)[0],
        l.exists(y1 + 1),
        l.auto(),
    ]
    l.qed()

    IntList = smt.Datatype("IntList")
    IntList.declare("nil")
    IntList.declare("cons", ("car", smt.IntSort()), ("cdr", IntList))
    IntList = IntList.create()

    x, y = smt.Consts("x y", IntList)
    z = smt.Int("z")

    l = kd.prove(
        smt.ForAll(
            [x], smt.Or(x == IntList.nil, smt.Exists([y, z], x == IntList.cons(z, y)))
        )
    )
    l = kd.Lemma(
        smt.ForAll(
            [x], smt.Or(x == IntList.nil, smt.Exists([z, y], x == IntList.cons(z, y)))
        )
    )
    [
        x1 := l.fix(),
        l.cases(x1),
        [l.left(), l.auto()],
        [l.right(), l.exists(x1.car, x1.cdr), l.auto()],
    ]
    l.qed()


def test_eq():
    x, y = smt.Ints("x y")
    assert smt.Eq(smt.IntVal(2) + smt.IntVal(3), smt.IntVal(5)).arg(1).eq(smt.IntVal(5))
    assert smt.Eq((x >= 14), smt.Exists([y], x == 2 * y)).arg(0).eq(x >= 14)
    assert smt.Eq((x >= 14), x >= 13).arg(0).eq(x >= 14)


def test_pred():
    Even = kd.Struct(
        "Even4899",
        ("val", kd.Z),
        ("div2", kd.Z),
        pred=lambda x: 2 * x.div2 == x.val,
    )
    kd.prove(Even(0, 0).wf())


def test_induct():
    List = smt.Datatype("List")
    List.declare("nil")
    List.declare("cons", ("head", smt.IntSort()), ("tail", List))
    List = List.create()
    x = smt.Const("x", List)
    assert (
        kd.kernel.induct_inductive(x, smt.Lambda([x], smt.BoolVal(True))) is not None
    )


# TODO: test unsound
# take each module and run z3 on it for 10 seconds. It better come back unknown


def test_beta():
    x = smt.Int("x")
    y = smt.Bool("y")
    t = smt.Lambda([x, y], x + 1)
    assert axioms.beta_conv(t, smt.IntVal(3), smt.BoolVal(True)).thm.eq(
        t[smt.IntVal(3), smt.BoolVal(True)] == smt.IntVal(3) + smt.IntVal(1)
    )
    t = smt.Lambda([x], x)
    assert axioms.beta_conv(t, smt.IntVal(42)).thm.eq(
        smt.Eq(t[smt.IntVal(42)], smt.IntVal(42))
    )




"""
This is causing failure in vampire becausei tdoesn't support multiarity array
def test_lambda_2():
    

    test = kd.define_const("test2", smt.Lambda([z, x], z))
    # print("body", test.defn.thm.body())
    # print("ax", smt.ForAll([z, x], test[z, x] == z).body())
    assert test.defn.thm.body().eq(smt.ForAll([z, x], test[z, x] == z).body())
    # print(smt.ForAll([y, x, z, w], test(y, x)[z, w] == x + y).body())
    # print(test.defn.thm.body())
    # assert test.defn.thm.body().eq(
    #    smt.ForAll([y, x, z, w], test(y, x)[z, w] == x + y).body()
    # )
"""

def test_bv():
    bv8 = bitvec.BitVecSort(8)


def test_forget():
    x, y = smt.Ints("x y")
    assert kd.kernel.forget(
        [smt.IntVal(2), smt.IntVal(3)], smt.Exists([x, y], smt.And(x == 2, y == 3))
    ).thm.eq(
        smt.Implies(
            smt.And(smt.IntVal(2) == 2, smt.IntVal(3) == 3),
            smt.Exists([x, y], smt.And(x == 2, y == 3)),
        )
    )

def test_no_mix_keyword():
    Point = kd.Struct("Point238", ("x", smt.IntSort()), ("y", smt.IntSort()))
    with pytest.raises(Exception) as _:
        Point(1,y=2)


def test_smart_prove():
    x = smt.Int("x")
    f = kd.define("mysilly_f20", [x], x + 1)
    g = kd.define("mysilly_g20", [x], x + 1)
    d = kd.define("mysilly_d20", [x], f(x))
    kd.prove(smt.ForAll([x], f(x) == x + 1), unfold=1)
    kd.prove(
        smt.ForAll([x], f(x) == x + 1),
        by=[f.defn],
    )
    kd.prove(
        smt.ForAll([x], f(x) == g(x)),
        unfold=1,
    )
    kd.prove(
        smt.ForAll([x], d(x) == x + 1),
        unfold=2,
    )
    #with pytest.raises(Exception) as _:
    #    kd.prove(smt.ForAll([x], f(x) == g(x)), unfold=[g])
    with pytest.raises(kd.kernel.LemmaError):
        kd.prove(smt.ForAll([x], d(x) == x+1), unfold=1)


def test_assumes():
    x = smt.Int("x")
    x.assumes = x >= 0
    kd.QForAll([x], x > 1).eq(smt.ForAll([x], smt.Implies(x >= 0, x > 1)))



@pytest.mark.slow
def test_smtfile_dump():
    x,y,z = smt.Ints("x y z")
    with pytest.raises(kd.kernel.LemmaError):
        kd.kernel.prove(smt.Not(smt.Exists([x,y,z], x > 0, y > 0, z > 0, x**3 + y**3 == z**3)))


def test_instan_rejects_ill_sorted_terms():
    # substitute_vars does not check sorts and can leave loose bound variables.
    r, x = smt.Reals("r x")
    pf = kd.prove(smt.ForAll([r], smt.Implies(smt.ForAll([x], x == x), r <= r)))
    with pytest.raises(TypeError):
        kd.kernel.instan([smt.IntVal(0)], pf)
    with pytest.raises(TypeError):
        kd.kernel.specialize([smt.IntVal(0)], pf.thm)
    zero = smt.RealVal(0)
    assert pf(0).thm.eq(smt.Implies(smt.ForAll([x], x == x), zero <= zero))


def test_trans_cong_binder():
    x, y, z = smt.Ints("x y z")
    with pytest.raises(AssertionError):
        kd.kernel.trans(kd.axiom(x == y), kd.axiom(x == z))
    # Two binders of different sorts keep their order and names
    r = smt.Real("r")
    g = smt.Function("g", smt.IntSort(), smt.RealSort(), smt.RealSort())
    q = smt.ForAll([x, r], g(x, r) + 0 > r)
    vs, body = kd.utils.open_binder(q)
    pf = kd.prove(smt.ForAll(vs, body == (g(*vs) > vs[1])))
    assert kd.kernel.cong_binder(q, pf).thm.eq(smt.Eq(q, smt.ForAll([x, r], g(x, r) > r)))
    # The lemma must be about q's own body
    with pytest.raises(AssertionError):
        kd.kernel.cong_binder(smt.ForAll([x, r], g(x, r) + 1 > r), pf)
    with pytest.raises(AssertionError):
        kd.kernel.cong_binder(q, pf.thm)
    # Inner binders are untouched, including shadowing ones
    q = smt.ForAll([x], smt.Exists([x], x + 0 > y))
    vs, body = kd.utils.open_binder(q)
    pf = kd.prove(smt.ForAll(vs, body == smt.Exists([x], x > y)))
    assert kd.kernel.cong_binder(q, pf).thm.arg(1).eq(smt.ForAll([x], smt.Exists([x], x > y)))


def test_define_choice_joint_witness():
    x, y = smt.Ints("choice_x choice_y")
    b = smt.Bool("choice_b")
    ex = smt.Exists([y, b], smt.And(y * y == x, b == (y > 0)))
    (root, positive), spec = kd.define_choice(
        ["test_choice.root", "test_choice.positive"], [x], ex
    )
    assert kd.kernel.is_declared(root)
    assert kd.kernel.is_declared(positive)
    assert spec.thm.eq(
        smt.RawForAll(
            [x],
            smt.Implies(ex, smt.And(root(x) * root(x) == x, positive(x) == (root(x) > 0))),
        )
    )
    kd.prove(root(4) * root(4) == 4, by=[spec(4)])
    # An empty fiber leaves the specification satisfiable.
    solver = smt.Z3Solver()
    solver.add(spec(-1).thm, root(-1) == 0)
    assert solver.check() == smt.sat


def test_define_choice_checks_freshness():
    x = smt.Int("choice_x")
    ex = smt.Exists(x, x > 0)
    kd.declare("test_choice.reserved", smt.BoolSort())
    with pytest.raises(ValueError, match="already in use"):
        kd.define_choice("test_choice.reserved", [], ex)

    raw = smt.Int("test_choice.prior")
    kd.axiom(raw == 0)
    with pytest.raises(ValueError, match="already in use"):
        kd.define_choice("test_choice.prior", [], ex)

    candidate = smt.Int("test_choice.circular")
    with pytest.raises(ValueError, match="occurs in its specification"):
        kd.define_choice("test_choice.circular", [], smt.Exists(x, x == candidate + 1))
    assert not kd.kernel.is_declared(candidate)
    kd.define_choice("test_choice.circular", [], ex)

    mapped = smt.Function("test_choice.mapped", smt.IntSort(), smt.IntSort())
    term = smt.Map(mapped, smt.K(smt.IntSort(), smt.IntVal(0)))[0]
    kd.axiom(term == 1)
    y = smt.Int("choice_y")
    with pytest.raises(ValueError, match="already in use"):
        kd.define_choice("test_choice.mapped", [x], smt.Exists(y, y > x))

    with pytest.raises(ValueError, match="already in use"):
        kd.define_choice(
            ["test_choice.zero", "test_choice.reserved"], [], smt.Exists([x, y], x == y)
        )
    (zero,), spec = kd.define_choice("test_choice.zero", [], smt.Exists(x, x == 0))
    kd.prove(zero() == 0, by=[spec])
    with pytest.raises(ValueError, match="Cannot redefine"):
        kd.define("test_choice.zero", [], smt.IntVal(1))


def test_derived_choice_tactics():
    x, y = smt.Ints("choice_x choice_y")
    all_x = smt.ForAll(x, x * x >= 0)
    (a,), herb = kd.kernel.herb(all_x, prefixes="counterexample")
    (b,), _ = kd.tactics.herb(all_x, prefixes="counterexample")
    assert a.decl().name().startswith("counterexample!herb")
    assert a.eq(b) and kd.kernel.is_declared(a)
    assert herb.thm.eq(smt.Implies(a * a >= 0, all_x))

    ex = smt.Exists(y, y == 3)
    (c,), witness = kd.tactics.skolem(kd.prove(ex))
    assert kd.kernel.is_declared(c) and witness.thm.eq(c == 3)

    (f,), chosen = kd.tactics.choose(kd.prove(smt.ForAll(x, smt.Exists(y, y == x + 1))))
    kd.prove(f(3) == 4, by=[chosen(3)])


def test_choice_replay_with_alpha_equivalent_binders():
    x, y, z, w = smt.Ints("choice_x choice_y choice_z choice_w")
    all_x = smt.ForAll(x, smt.Exists(z, x + z > 0))
    all_y = smt.ForAll(y, smt.Exists(w, y + w > 0))
    (a,), _ = kd.kernel.herb(all_x, prefixes="replay")
    (b,), herb = kd.kernel.herb(all_y, prefixes="replay")
    assert a.eq(b)
    assert herb.thm.eq(smt.Implies(smt.Exists(w, b + w > 0), all_y))

    ex = smt.Exists(x, x > 0)
    (c,), spec = kd.kernel.obtain(ex)
    (d,), _ = kd.kernel.obtain(ex)
    assert c.eq(d) and spec.thm.arg(0).eq(ex)


def test_choice_replay_with_overlapping_prefixes():
    x, y = smt.Ints("choice_x choice_y")
    ex = smt.ForAll([x, y], x != y)
    first, _ = kd.kernel.herb(ex, prefixes="overlap first")
    second, _ = kd.kernel.herb(ex, prefixes="overlap second")
    replay, _ = kd.kernel.herb(ex, prefixes="overlap second")
    assert set(first).isdisjoint(second)
    assert all(a.eq(b) for a, b in zip(second, replay))
