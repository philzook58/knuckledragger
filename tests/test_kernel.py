import pytest
import kdrag.smt as smt

import kdrag as kd
import kdrag.contrib.junk_drawer.theories.nat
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
    body = smt.IntVal(42)
    unfolding = kd.kernel.define("nullary_definition", [], body)
    f = unfolding.decl
    assert isinstance(f, smt.FuncDeclRef)
    assert f.arity() == 0
    assert not kd.definitions.is_defined(f())
    assert kd.define(f.name(), [], body).eq(f)
    assert f.defn is unfolding.ax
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

    l = kd.tactics.Lemma(smt.ForAll([p, q], p, q, p))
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
    l = kd.tactics.Lemma(smt.ForAll([x], P(x)))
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
    l = kd.Lemma(smt.ForAll([x], even(x), even(x + 2)))
    x1 = l.fix()
    l.intro()
    l.rw(even.defn)
    l.rw(even.defn, at=0)
    y1, _ = l.obtain(0)
    l.exists(y1 + 1)
    l.auto()
    l.qed()
    # kd.kernel.prove(smt.ForAll([x], even(x), even(x+2)), by=[even.defn])
    # l.exists(y1 + 1)
    # evdef2.thm.body()

    l = kd.Lemma(smt.ForAll([x], even(x), even(x + 2)))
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
    assert smt.ForAll([x], x > 1).eq(
        smt.RawForAll([x], smt.Implies(x >= 0, x > 1))
    )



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


def test_ext_overloaded_eq():
    """A user's `==` must not change what the axiom says"""
    T = kd.Inductive("ExtOverloadedEq")
    T.declare("A")
    T.declare("B")
    T = T.create()
    kd.notation.eq.register(T, lambda x, y: smt.BoolVal(True))
    Z = smt.IntSort()
    a, b = smt.K(Z, T.A), smt.K(Z, T.B)
    with pytest.raises(kd.kernel.LemmaError):
        kd.prove(smt.BoolVal(False), by=[kd.kernel.ext([Z], T)(a, b)])


def test_define_fresh_name():
    """A skolem symbol stands for an unknown value, so it cannot get a definition"""
    x, y = smt.Ints("x y")
    (c,), _ = kd.kernel.herb(smt.ForAll([x], x == 0))
    (d,), _ = kd.kernel.obtain(smt.Exists([x], x > 0))
    ex = kd.prove(smt.ForAll([x], smt.Exists([y], y > x)))
    (f,), _ = kd.kernel.choose(ex)
    # defining c as 0 would prove that every x is 0
    for name in [c.decl().name(), d.decl().name(), f.name()]:
        with pytest.raises(ValueError, match="reserved"):
            kd.define(name, [], smt.IntVal(0))


def test_proofstate_by_context_boolref():
    """ProofState.auto accepts in-context BoolRef hypotheses in by= and rejects out-of-context ones."""
    x = smt.Int("by_ctx_x")
    # Single and list BoolRef in context work in auto() and have()
    l = kd.Lemma(smt.Implies(x > 0, x > -2))
    h = l.intro()
    h2 = l.have(x > -1, by=[h])
    l.auto(by=h2)
    pf = l.qed()
    assert isinstance(pf, kd.Proof)

    # Out-of-context BoolRef is rejected soundly
    l2 = kd.Lemma(x > -1)
    with pytest.raises(kd.kernel.LemmaError, match="not in the current proof context"):
        l2.auto(by=[x > 0])


def test_proof_call_implication_boolref_error():
    """Applying an implication Proof to a BoolRef gives an actionable error message."""
    x = smt.Int("call_imp_x")
    pf = kd.prove(smt.Implies(x > 0, x > -1))
    with pytest.raises(AssertionError, match=r"pass this theorem in by=\[\.\.\.\]"):
        pf(x > 0)


def test_proof_direct_construction_error():
    """Calling Proof(...) directly raises a clear TypeError guiding users to prove/@Theorem."""
    p = smt.Bool("direct_proof_p")
    for args in [(), (p,), (p, ["reason"])]:
        with pytest.raises(TypeError, match="Never construct Proof"):
            kd.Proof(*args)


def test_make_unfolding_arity():
    """The arguments must be exactly the binders, not only start with them."""
    n, m = smt.Ints("n m")
    f = kd.define("unfolding_arity_f", [n, m], n - m + 1)
    g = kd.define("unfolding_arity_g", [n], n + 1)
    # Unfolding with the first one gave f(5, 3) == 1, and with the second a term with a loose Var
    for thm in [
        smt.ForAll([n], f(n, n) == 1),
        smt.ForAll([n, m], g(n) == n + 1 + 0 * m),
    ]:
        pf = kd.prove(thm, by=[f.defn, g.defn])
        with pytest.raises(AssertionError):
            kd.kernel.make_unfolding(pf)


def test_unfolding_direct_construction_error():
    """`unfold_defns` trusts the body, so it must come from the proof."""
    n = smt.Int("n")
    f = kd.define("unfolding_direct_f", [n], n + 1)
    with pytest.raises(TypeError, match="Never construct Unfolding"):
        kd.kernel.Unfolding(
            name="unfolding_direct_f",
            decl=f,
            args=[n],
            body=n,
            ax=f.defn,
            _subst_fun_body=smt.Var(0, smt.IntSort()),
        )


def test_create_inductives():
    def make(name, *fields):
        """`T` with these fields after an option of itself, which is created with it"""
        T, O = kd.Inductive(name), kd.Inductive(name + "Opt")
        O.declare("none")
        O.declare("some", ("val", T))
        T.declare("node", ("next", O), *fields)
        return kd.kernel.create_inductives([T, O])

    T, O = make("Group1")
    assert T.next.range() == O and O.val.range() == T
    # An array of booleans is a set, so this would be a set of sets of itself
    in_keys = smt.ArraySort(smt.DatatypeSort("Group2Opt"), smt.BoolSort())
    with pytest.raises(smt.Z3Exception, match="not co-variant"):
        make("Group2", ("keys", in_keys))
    with pytest.raises(ValueError, match="Duplicate"):
        kd.kernel.create_inductives([kd.Inductive("Group3"), kd.Inductive("Group3")])
