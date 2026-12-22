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


def test_fresh_names():
    """Fresh symbols of z3 can be symbols that the body already uses"""
    for i in range(20):
        start = int(smt.FreshConst(Z).decl().name().split("!")[1])
        g, h = [smt.Function(f"f!{start + i + d}", Z, Z) for d in (0, 1)]
        with pytest.raises(LemmaError):
            define(f"rec_fresh{i}", [n], Z, lambda f: smt.If(g(n) == h(n), 1 + f(n), 0))


def test_rejected_definition_uses_nothing(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    kd.define("rec_redefined", [n], n)
    g = smt.Function("rec_later", Z, Z)
    with pytest.raises(ValueError, match="Redefining"):
        kd.define("rec_redefined", [n], g(n))
    kd.define("rec_later", [n], n)


def test_recfunction():
    g = z3.RecFunction("rec_g", Z, Z)
    f = smt.Function("rec_f", Z, Z)
    z3.RecAddDefinition(g, [n], f(n) + 1)
    with pytest.raises(ValueError, match="RecFunction"):
        kd.define("rec_f", [n], g(n))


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
