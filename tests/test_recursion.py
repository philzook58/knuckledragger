"""`kd.define` accepts a recursive definition only if some function satisfies it."""

import subprocess
import sys

import pytest
import z3

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.contrib.cert import deserialize_proof, serialize_proof
from kdrag.kernel import LemmaError

Z, B = smt.IntSort(), smt.BoolSort()
ZSeq = smt.SeqSort(Z)
n, m, k = smt.Ints("n m k")
xs = smt.Const("xs", ZSeq)
b = smt.BitVec("b", 8)
A = smt.Const("A", smt.ArraySort(Z, Z))
Tree = kd.Inductive("RecursionTestTree")
Tree.declare("Leaf")
Tree.declare("Node", ("left", Tree), ("val", Z), ("right", Tree))
Tree = Tree.create()
t = smt.Const("t", Tree)

ACCEPTED = {
    "fact": ([n], Z, lambda f: smt.If(n <= 0, 1, n * f(n - 1)), {}),
    # f(0) calls f(-1), whose absolute value is not smaller
    "sum": ([n], Z, lambda f: smt.If(n < 0, 0, n + f(n - 1)), {}),
    "two_sided": (
        [n],
        Z,
        lambda f: smt.If(n == 0, 0, 1 + f(smt.If(n > 0, n - 1, n + 1))),
        dict(decreases=smt.Abs(n)),
    ),
    "second_arg": ([m, n], Z, lambda f: smt.If(n <= 0, m, 1 + f(m + 1, n - 1)), dict(decreases=n)),
    "in_condition": ([n], Z, lambda f: smt.If(n <= 0, 0, smt.If(f(n - 1) == 0, 1, 0)), {}),
    "guard_in_and": ([n], B, lambda f: smt.And(n > 0, smt.Not(f(n - 1))), {}),
    "log2": ([n], Z, lambda f: smt.If(n <= 1, 0, 1 + f(n / 2)), {}),
    "seq": ([xs], Z, lambda f: smt.If(xs == smt.Empty(ZSeq), 0, xs[0] + f(kd.smt.SubSeq(xs, 1, smt.Length(xs) - 1))), {}),
    "bitvec": ([b], Z, lambda f: smt.If(b == 0, 0, 1 + f(b - 1)), {}),
    "tree": ([t], Z, lambda f: smt.If(t.is_Leaf, 0, f(t.left) + f(t.right)), {}),
    "lambda": ([A], A.sort(), lambda f: smt.Lambda([k], smt.If(k <= 0, A[0], f(A)[k - 1] + A[k])), dict(decreases=smt.Lambda([k], k))),
    "under_binder": ([n], B, lambda f: smt.ForAll([k], smt.Implies(smt.And(0 <= k, k < n), smt.Not(f(k)))), {}),
    "ackermann": (
        [m, n],
        Z,
        lambda f: smt.If(m <= 0, n + 1, smt.If(n <= 0, f(m - 1, 1), f(m - 1, f(m, n - 1)))),
        dict(decreases=[m, n]),
    ),
    "count_up": ([k, n], Z, lambda f: smt.If(k >= n, 0, k + f(k + 1, n)), dict(decreases=n - k)),
    # a tail call does not have to decrease anything
    "search": ([A, n], Z, lambda f: smt.If(A[n] == 0, n, f(A, n + 1)), {}),
    "loop": ([n], Z, lambda f: f(n), {}),
}  # fmt: skip


def define(name, args, sort, body, **kwargs):
    f = smt.Function(name, *[a.sort() for a in args], sort)
    return kd.define(name, args, body(f), **kwargs)


@pytest.mark.parametrize("name", ACCEPTED)
def test_accepted(name):
    args, sort, body, kwargs = ACCEPTED[name]
    f = define(f"rec_ok.{name}", args, sort, body, **kwargs)
    kd.prove(f(*args) == body(f), by=[f.defn])


REJECTED = {
    "negative": ([n], Z, lambda f: smt.If(n == 0, 1, n * f(n - 1)), {}),
    "no_base": ([n], Z, lambda f: f(n) + 1, {}),
    "not": ([n], B, lambda f: smt.Not(f(n)), {}),
    "skips_base": ([n], Z, lambda f: smt.If(n == 0, 0, 1 + f(n - 2)), {}),
    "accessor_of_leaf": ([t], Z, lambda f: 1 + f(t.left), {}),
    "bitvec_wraps": ([b], Z, lambda f: smt.If(b == 1, 0, 1 + f(b - 1)), {}),
    # n decreases in one call and m in the other, but f(1, 1) -> f(2, 0) -> f(1, 1)
    "alternating": (
        [m, n],
        Z,
        lambda f: smt.If(smt.Or(m <= 0, n <= 0), smt.If(m <= 0, 0, 1 + f(m - 1, n + 1)), 1 + f(m + 1, n - 1)),
        {},
    ),
    "under_lambda": ([A], A.sort(), lambda f: smt.Lambda([k], f(A)[k] + 1), dict(decreases=smt.Lambda([k], k))),
    "under_binder": ([n], B, lambda f: smt.ForAll([k], smt.Not(f(k))), {}),
    # below n, but not a field
    "grandchild": ([t], Z, lambda f: smt.If(smt.And(t.is_Node, t.left.is_Node), 1 + f(t.left.right), 0), {}),
    "nested": ([n], Z, lambda f: smt.If(n <= 0, 0, 1 + f(f(n - 1))), {}),
    "wrong_decreases": ([m, n], Z, lambda f: smt.If(n <= 0, 0, 1 + f(m, n - 1)), dict(decreases=m)),
}  # fmt: skip


@pytest.mark.parametrize("name", REJECTED)
def test_rejected(name):
    args, sort, body, kwargs = REJECTED[name]
    with pytest.raises(LemmaError, match="must decrease"):
        define(f"rec_bad.{name}", args, sort, body, **kwargs)


def test_hidden_calls():
    """Map(f, a) uses f without calling it (#162)"""
    with pytest.raises(ValueError, match="other than by calling"):
        define("rec_map", [n], B, lambda f: smt.Not(smt.Map(f, smt.K(Z, n))[0]))


def test_measure_uses_function():
    f = smt.Function("rec_measure", Z, Z)
    with pytest.raises(ValueError, match="cannot depend on"):
        kd.define("rec_measure", [n], f(n + 1) + 1, decreases=f(n))


def test_no_order():
    """The first argument has to have an order"""
    with pytest.raises(ValueError, match="Pass `decreases=`"):
        define("rec_no_order", [A, n], Z, lambda f: smt.If(n <= 0, 0, 1 + f(A, n - 1)))


def test_define_before_use():
    """A cycle through several definitions needs a symbol that is used before it is defined (#154)"""
    c = smt.Int("rec_c")
    f = kd.define("rec_uses_c", [n], c + 1)
    with pytest.raises(ValueError, match="already used by `rec_uses_c`"):
        kd.define_const("rec_c", f(0))


def test_admit(monkeypatch):
    args = [n], Z, lambda f: smt.If(n == 0, 1, n * f(n - 1))
    assert define("rec_admit", *args, admit=True).defn.admit
    monkeypatch.setattr(kd.config, "admit_enabled", False)
    with pytest.raises(ValueError, match="admit_enabled"):
        define("rec_admit_off", *args, admit=True)


def test_admit_then_check():
    """Admitting a cycle first does not help to define it"""
    f = smt.Function("rec_launder_f", Z, Z)
    g = kd.define("rec_launder_g", [n], f(n) + 1)
    kd.define("rec_launder_f", [n], g(n), admit=True)
    with pytest.raises(ValueError, match="already used"):
        kd.define("rec_launder_f", [n], g(n))


def test_overloaded_eq():
    """A user's `==` must not decide what is a field"""
    T = kd.Inductive("RecursionTestEq")
    T.declare("Leaf")
    T.declare("Node", ("child", T))
    T = T.create()
    kd.notation.eq.register(T, lambda x, y: smt.BoolVal(True))
    x = smt.Const("x", T)
    with pytest.raises(LemmaError):
        define("rec_eq", [x], Z, lambda f: smt.If(x.is_Node, 1 + f(x), 0))
    # nor a tie in a lexicographic order: here x grows
    with pytest.raises(LemmaError):
        define(
            "rec_eq_tie",
            [x, n],
            Z,
            lambda f: smt.If(n <= 0, 0, 1 + f(T.Node(x), n - 1)),
            decreases=[x, n],
        )
    # nor what equal arrays are
    ext = kd.kernel.ext([Z], T)
    with pytest.raises(LemmaError):
        kd.prove(smt.BoolVal(False), by=[ext(smt.K(Z, T.Leaf), smt.K(Z, T.Node(T.Leaf)))])


def clashes(prefix, sort):
    """Constants with the names that z3 will use next for its fresh constants"""
    start = int(smt.FreshConst(sort, prefix=prefix).decl().name().split("!")[1])
    return [smt.Const(f"{prefix}!{start + d}", sort) for d in range(1, 9)]


def test_fresh_names():
    """Fresh constants of z3 can be constants that the user already has"""
    x = smt.Int("capture")
    with pytest.raises(ValueError, match="fresh"):
        kd.define("rec_capture", [x], smt.Sum(clashes("capture", Z)))
    P = smt.Lambda([t], smt.Or([t.left == c for c in clashes("left", Tree)]))
    with pytest.raises(ValueError, match="fresh"):
        kd.kernel.induct_inductive(t, P)
    with pytest.raises(ValueError, match="fresh"):
        define("rec_fresh", [n], Z, lambda f: smt.If(n <= smt.Sum(clashes("c", Z)), 0, 1 + f(n - 1)))


def test_choose_fresh_function():
    """A skolem function must not be one of the theorem, or here y > g(x) would become g(x) > g(x)"""
    y = smt.Int("y")
    start = int(smt.FreshFunction(Z, Z).name().split("!")[1])
    gs = [smt.Function(f"f!{start + d}", Z, Z) for d in range(1, 30)]
    thm = smt.ForAll([n], smt.Exists([y], smt.And([y > g(n) for g in gs])))
    pf = kd.prove(thm, admit=True)
    with pytest.raises(ValueError, match="already in use"):
        kd.kernel.choose(pf)


def test_loose_variables():
    """A loose Var must not become an argument of the call: then "y != n" would be decreasing"""
    v = smt.Var(0, Z)
    with pytest.raises(ValueError, match="loose Var"):
        define("rec_loose", [n], Z, lambda f: smt.If(n == 0, f(1) + 1, f(0) + 1), decreases=smt.If(n == v, 0, 1))
    with pytest.raises(ValueError, match="loose Var"):
        kd.define("rec_loose_body", [n], n + v)


VARS = i, j, m, n = smt.Ints("i j m n")


@pytest.mark.parametrize("smaller", range(4))
@pytest.mark.parametrize("measure", range(4))
def test_argument_order(smaller, measure):
    """Only one of two arguments and two indices gets smaller, in a call under a binder"""
    ys = [k if v is VARS[smaller] else v + 1 for v in VARS]
    f = smt.Function(f"rec_order{smaller}{measure}", Z, Z, smt.ArraySort(Z, Z, B))
    body = smt.ForAll([k], smt.Implies(smt.And(0 <= k, k < VARS[smaller]), smt.Not(f(ys[2], ys[3])[ys[0], ys[1]])))
    args = f.name(), [m, n], smt.Lambda([i, j], body)
    decreases = smt.Lambda([i, j], VARS[measure])
    if smaller == measure:
        kd.define(*args, decreases=decreases)
    else:
        with pytest.raises(LemmaError, match="must decrease"):
            kd.define(*args, decreases=decreases)


@pytest.mark.parametrize("args", [[smt.IntVal(0)], [n + 1], [n, n]])
def test_arguments_are_variables(args):
    f = smt.Function("rec_args", *[Z for _ in args], Z)
    with pytest.raises(z3.Z3Exception):
        kd.define("rec_args", args, smt.If(args[0] <= 0, 0, 1 + f(*[a - 1 for a in args])))


def test_rejected_definition_uses_nothing(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    kd.define("rec_redefined", [n], n)
    g = smt.Function("rec_later", Z, Z)
    with pytest.raises(ValueError, match="Redefining"):
        kd.define("rec_redefined", [n], g(n))
    kd.define("rec_later", [n], n)


def test_redefinition_is_admitted(monkeypatch):
    # With strict_define off, both definitions stay true, so the second is an axiom
    monkeypatch.setattr(kd.config, "strict_define", False)
    first = kd.define("rec_twice", [n], n).defn
    f = kd.define("rec_twice", [n], n + 1)
    assert f.defn.admit
    # The first definition stays the kernel's
    assert kd.kernel._defined[f] is first


def test_identical_redefinition_after_registering(monkeypatch):
    # Defining it the same way again keeps the kernel's definition and registers it again
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = kd.define("rec_same", [n], n + 1)
    first = f.defn
    other = kd.prove(smt.ForAll([n], f(n) == 1 + n), by=[first])
    kd.kernel.register_definition(kd.kernel.make_unfolding(other))
    assert kd.define("rec_same", [n], n + 1).defn is first
    assert kd.kernel._defined[f] is first


def test_rejected_redefinition_changes_nothing(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = kd.define("rec_rejected", [n], n + 1)
    defined, registered = kd.kernel._defined[f], kd.kernel.defns[f]
    with pytest.raises(ValueError, match="Redefining"):
        kd.define("rec_rejected", [n], n + 2)
    assert kd.kernel._defined[f] is defined and kd.kernel.defns[f] is registered


def test_registered_unfolding_is_not_a_definition(monkeypatch):
    # register_definition does not tell define that a symbol is already defined
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = smt.Function("rec_registered", Z, Z)
    kd.kernel.register_definition(kd.kernel.make_unfolding(kd.axiom(smt.ForAll([n], f(n) == n))))
    assert f not in kd.kernel._defined
    assert not kd.define("rec_registered", [n], n + 1).defn.admit


def test_recfunction():
    g = z3.RecFunction("rec_g", Z, Z)
    f = smt.Function("rec_f", Z, Z)
    z3.RecAddDefinition(g, [n], f(n) + 1)
    with pytest.raises(ValueError, match="RecFunction"):
        kd.define("rec_f", [n], g(n))
    # nor in what decreases: z3 would find that g(n) == g(n) + 1, so everything decreases
    g = z3.RecFunction("rec_g2", Z, Z)
    z3.RecAddDefinition(g, [n], g(n) + 1)
    with pytest.raises(ValueError, match="RecFunction"):
        define("rec_f2", [n], Z, lambda f: 1 + f(-n), decreases=g(n))


def test_constant():
    c = smt.Int("rec_const")
    with pytest.raises(ValueError, match="its own definition"):
        kd.define_const("rec_const", c + 1)


def test_certificates():
    """They cannot record a measure or an admitted definition"""
    f = define("rec_cert", [n], Z, lambda f: smt.If(n <= 0, 0, 1 + f(n - 1)))
    pf = kd.prove(f(0) == 0, by=[f.defn])
    assert deserialize_proof(serialize_proof(pf)).thm.eq(pf.thm)
    f = define("rec_cert_measure", [n], Z, lambda f: smt.If(n <= 0, 0, 1 + f(n - 1)), decreases=n)
    with pytest.raises(ValueError, match="what decreases"):
        serialize_proof(kd.prove(f(0) == 0, by=[f.defn]))
    f = define("rec_cert_admit", [n], Z, lambda f: f(n) + 1, admit=True)
    with pytest.raises(ValueError, match="admitted"):
        serialize_proof(f.defn)


def test_certificate_capture():
    """The free n is not the argument n"""
    st = """
    (declare-fun kd_export (Bool) Bool)
    (declare-fun kd_define (Bool) Bool)
    (declare-fun rec_cert_capture (Int) Int)
    (declare-fun n () Int)
    (assert (kd_export (kd_define (let ((a n))
        (forall ((n Int)) (! (= (rec_cert_capture n) a) :pattern ((rec_cert_capture n))))))))
    """
    with pytest.raises(ValueError, match="different definition"):
        deserialize_proof(st)


def test_certificate_order():
    """In a new process nothing is defined yet, and g is listed before the f that it uses"""
    f = kd.define("rec_cert_f", [n], n + 1)
    g = kd.define("rec_cert_g", [n], f(n) + 1)
    st = serialize_proof(kd.prove(g(0) == 2, by=[g.defn, f.defn]))
    code = "import sys; from kdrag.contrib.cert import deserialize_proof; deserialize_proof(sys.argv[1])"
    subprocess.run([sys.executable, "-c", code, st], check=True)


def test_ackermann():
    """The definition computes, and is good for a nested induction"""
    ack = define("rec_ack", *ACCEPTED["ackermann"][:3], decreases=[m, n])
    assert kd.rewrite.full_simp(ack(2, 3)).eq(smt.IntVal(9))
    IH = smt.ForAll([n], n >= 0, ack(m, n) > n)

    @kd.Theorem(smt.ForAll([m], m >= 0, IH))
    def ack_gt(l):
        _m = l.fix()
        l.induct(_m, using=int_.induct_nat)
        l.auto(by=[ack.defn])
        _m = l.fix()
        l.intros()
        _n = l.fix()
        l.induct(_n, using=int_.induct_nat)
        l.auto(by=[ack.defn])
        l.auto(by=[ack.defn])


def _mutual(name, bodies, **kwargs):
    """Define functions of an Int by their bodies, which get all of them."""
    n = smt.Int("n")
    fs = [smt.Function(f"mut_{name}{i}", Z, Z) for i in range(len(bodies))]
    defs = [(f.name(), [n], body(n, *fs), n) for f, body in zip(fs, bodies)]
    return fs, lambda: kd.kernel.define_mutual(*defs)


def _tables():
    return dict(kd.kernel.defns), dict(kd.kernel._defined), dict(kd.kernel._used)


def test_mutual():
    (p, q, r), run = _mutual(
        "ok",
        [
            lambda n, p, q, r: smt.If(n <= 0, 0, q(n - 1) + r(n - 2)),
            lambda n, p, q, r: smt.If(n <= 0, 1, r(n - 1)),
            lambda n, p, q, r: smt.If(n <= 0, 2, p(n - 1) + r(n - 1)),
        ],
    )
    assert run() == [p, q, r]
    # p(3) = q(2) + r(1) = r(1) + r(1), and r(1) = p(0) + r(0)
    assert kd.rewrite.full_simp(p(3)).eq(smt.IntVal(4))
    pf = kd.prove(p(0) == 0, by=[p.defn])
    with pytest.raises(ValueError, match="call each other"):
        serialize_proof(pf)


@pytest.mark.parametrize("bad", range(3))
def test_mutual_cycle_of_three(bad):
    """Two calls go down by 1 and the third goes up by 2, so the cycle never ends."""
    step = [1, 1, 1]
    step[bad] = -2
    fs, run = _mutual(
        f"cycle{bad}_",
        [
            lambda n, p, q, r: smt.If(n <= 0, 0, 1 + q(n - step[0])),
            lambda n, p, q, r: smt.If(n <= 0, 0, 1 + r(n - step[1])),
            lambda n, p, q, r: smt.If(n <= 0, 0, 1 + p(n - step[2])),
        ],
    )
    before = _tables()
    with pytest.raises(kd.kernel.LemmaError, match="must decrease n"):
        run()
    assert _tables() == before
    assert not any(f in kd.kernel.defns for f in fs)


def test_mutual_failure_defines_nothing(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    n = smt.Int("n")
    good = ("mut_good", [n], n + 1, n)
    f, g = smt.Function("mut_fail", Z, Z), smt.Function("mut_good", Z, Z)
    x = smt.Function("mut_other", Z, Z)
    kd.define("mut_taken", [n], n)
    kd.define("mut_uses", [n], smt.Function("mut_late", Z, Z)(n))
    for bad, error in [
        (("mut_fail", [n], 1 + g(n) + f(n) + x(n), n), "must decrease"),
        (("mut_good", [n], n + 1, n), "defined twice"),
        (("mut_taken", [n], n + 1, n), "Redefining"),
        (("mut_late", [n], n + 1, n), "already used"),
        (("mut_fail!", [n], n + 1, n), "reserved"),
        (("mut_fail", [n], n + 1, n > 0), "same sorts"),
        (("mut_fail", [n], n + 1, [n, n]), "same sorts"),
        (("mut_fail", [n], n + 1, g(n)), "cannot depend"),
        (("mut_fail", [n], smt.Map(g, smt.K(Z, n))[0], n), "other than by calling"),
    ]:
        before = _tables()
        with pytest.raises((kd.kernel.LemmaError, ValueError), match=error):
            kd.kernel.define_mutual(good, bad)
        assert _tables() == before


def test_mutual_measure_with_the_name_of_an_argument():
    # `m` is 5 in the first and an argument in the second. No functions satisfy both: f(4) == 2 + f(4)
    n, m = smt.Ints("n mut_m")
    five = kd.define("mut_m", [], smt.IntVal(5))
    assert five().eq(m)
    f, g = smt.Function("mut_f5", Z, Z), smt.Function("mut_g5", Z, Z)
    with pytest.raises(ValueError, match="an argument of `mut_g5`"):
        kd.kernel.define_mutual(
            ("mut_f5", [n], smt.If(m <= 0, 0, 1 + g(m - 1)), [m, smt.IntVal(0)]),
            ("mut_g5", [m], 1 + f(m), [m, smt.IntVal(1)]),
        )


def test_mutual_redefinition_is_admitted(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", False)
    n = smt.Int("n")
    f, g = smt.Function("mut_re", Z, Z), smt.Function("mut_new", Z, Z)
    first = kd.define("mut_re", [n], n).defn
    kd.kernel.define_mutual(("mut_re", [n], n + 1, n), ("mut_new", [n], f(n), n))
    # `g` was checked with the new `f`
    assert f.defn.admit and g.defn.admit
    assert kd.kernel._defined[f] is first


def test_mutual_lambda_and_lexicographic():
    n, m = smt.Ints("n m")
    f = smt.Function("mut_row", Z, smt.ArraySort(Z, Z))
    g = smt.Function("mut_cell", Z, Z, Z)
    f, g = kd.kernel.define_mutual(
        (
            "mut_row",
            [n],
            smt.Lambda(m, smt.If(m <= 0, 1, g(n, m - 1) + f(n)[m - 1])),
            [n, smt.Lambda(m, m)],
        ),
        ("mut_cell", [n, m], smt.If(n <= 0, m, f(n - 1)[m + 5]), [n, m]),
    )
    kd.prove(f(0)[1] == 1, by=[f.defn, g.defn])
