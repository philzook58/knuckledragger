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
import subprocess
import sys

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


def test_hashed_const_names():
    x, y = smt.Ints("hashed_x hashed_y")
    # Alpha equivalent formulas get the same constants; other formulas do not
    (c,), _ = kd.kernel.herb(smt.ForAll([x], x + 1 > x))
    (c2,), _ = kd.kernel.herb(smt.ForAll([y], y + 1 > y), prefixes="hashed_x")
    (d,), _ = kd.kernel.herb(smt.ForAll([x], x + 2 > x))
    assert c.eq(c2) and not c.eq(d)
    # obtain and herb never share a name
    (e,), _ = kd.kernel.obtain(smt.Exists([x], x + 1 > x))
    assert not e.eq(c)


def test_hashed_const_collision():
    x = smt.Int("collide_x")
    q1, q2 = smt.ForAll([x], x > 1), smt.ForAll([x], x > 2)
    (c,), _ = kd.kernel.herb(q1)
    # Pretend q2 hashed to q1's name
    kd.kernel._hashed_consts[c.decl().name()] = (q2, 0)
    try:
        with pytest.raises(ValueError, match="Hash collision"):
            kd.kernel.herb(q1)
    finally:
        kd.kernel._hashed_consts[c.decl().name()] = (q1, 0)


def test_structural_hash_ignores_sort_declaration_order():
    # z3's hash of an uninterpreted sort counts the sorts declared before it
    code = """
import sys
import kdrag.smt as smt
import kdrag.kernel as kernel
for i in range(int(sys.argv[1])):
    smt.DeclareSort(f"HashOrderOther{i}")
S = smt.DeclareSort("HashOrderS")
x = smt.Const("x", S)
print(kernel.herb(smt.ForAll([x], x == x))[0][0])
"""
    names = {
        subprocess.run(
            [sys.executable, "-c", code, str(n)], capture_output=True, text=True, check=True
        ).stdout
        for n in (0, 3)
    }
    assert len(names) == 1


def test_structural_hash_nested_and():
    # sexpr prints both as (and a b c)
    a, b, c = smt.Bools("a b c")
    t1, t2 = smt.And(a, b, c), smt.And(a, smt.And(b, c))
    assert t1.sexpr() == t2.sexpr()
    assert kd.kernel.structural_hash(t1) != kd.kernel.structural_hash(t2)


def test_open_binder_and_choose_deterministic():
    x, y = smt.Ints("x y")
    q = smt.ForAll([x], smt.Exists([y], y > x))
    vs1, body1 = kd.kernel.open_binder(q)
    vs2, body2 = kd.kernel.open_binder(q)
    assert vs1[0].eq(vs2[0]) and body1.eq(body2)
    pf = kd.prove(q)
    (f1,), pf1 = kd.kernel.choose(pf)
    (f2,), pf2 = kd.kernel.choose(pf)
    assert f1 == f2 and pf1.thm.eq(pf2.thm)
