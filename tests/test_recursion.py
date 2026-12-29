"""`kd.define` accepts a recursive definition only if some function satisfies it."""

import subprocess
import sys
import tempfile
import time
from functools import partial

import pytest
import z3

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.contrib.cert import deserialize_proof, serialize_proof
from kdrag.diagnose import suggest_decreases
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


@pytest.mark.parametrize(
    "args, body, found",
    [
        ([A, n], lambda f: smt.If(n <= 0, 0, 1 + f(A, n - 1)), "n"),
        ([k, n], lambda f: smt.If(k >= n, 0, k + f(k + 1, n)), "n - k"),
        # The arguments are swapped, so neither decreases alone
        ([m, n], lambda f: smt.If(smt.Or(m <= 0, n <= 0), 0, 1 + f(n, m - 1)), "m + n"),
        # Two loops: k starts again when m steps
        (
            [m, k, n],
            lambda f: smt.If(m >= n, 0, 1 + smt.If(k >= n, f(m + 1, 0, n), f(m, k + 1, n))),
            "[n - m, n - k]",
        ),
        # Nothing to suggest: the base case is wrong
        ([n], lambda f: smt.If(n == 0, 1, n * f(n - 1)), None),
    ],
)
def test_suggest_decreases(args, body, found, monkeypatch):
    """The error says what to pass, and passing it works"""
    patient = partial(suggest_decreases, timeout=1000, budget=60)  # for busy machines
    monkeypatch.setattr("kdrag.diagnose.suggest_decreases", patient)
    with pytest.raises(kd.kernel.DecreaseError) as e:
        define("rec_suggest", args, Z, body)
    notes = getattr(e.value, "__notes__", [])
    assert notes == ([f"✅ passes with decreases={found}"] if found else [])
    if found:
        scope = {str(v): v for v in args}
        define("rec_suggest" + found, args, Z, body, decreases=eval(found, scope))
    monkeypatch.setattr(kd.config, "diagnose", False)
    with pytest.raises(kd.kernel.DecreaseError) as e:
        define("rec_suggest", args, Z, body)
    assert not hasattr(e.value, "__notes__")


@pytest.mark.parametrize(
    "args, res, body, decreases, call",
    [
        (*ACCEPTED["ackermann"][:3], m, "f(m, n - 1)"),
        # Only one branch is wrong
        ([n], Z, lambda f: smt.If(n <= 1, 0, 1 + smt.If(n % 2 == 0, f(n / 2), f(3 * n + 1))), n, "f(3*n + 1)"),
        ([A], A.sort(), lambda f: smt.Lambda([k], smt.If(k == 0, 0, f(A)[k - 1] + 1)), smt.Lambda([k], k), "f(A)[k - 1]"),
        # The call is under a binder, where the countermodel has no value for it
        ([n], Z, lambda f: smt.Lambda([k], f(k))[n] + 1, n, "those"),
    ],
)
def test_names_bad_call(args, res, body, decreases, call):
    with pytest.raises(kd.kernel.DecreaseError) as e:
        define("rec_bad_call", args, res, body, decreases=decreases)
    assert f", but {call.replace('f(', 'rec_bad_call(')} in rec_bad_call(" in str(e.value)


def test_suggest_decreases_lambda():
    """The index of a Lambda can be part of a lexicographic list"""
    f = smt.Function("rec_suggest_lambda", A.sort(), Z, A.sort())
    again = smt.If(n <= 0, f(A, k)[k - 1], f(A, n - 1)[k])
    body = smt.Lambda([k], smt.If(k <= 0, 0, 1 + again))
    found = suggest_decreases(f, [A, n], body, timeout=1000, budget=60)
    assert str(found) == "[Lambda(k, k), Lambda(k, n)]"
    assert isinstance(kd.kernel.check_recursion(f, [A, n], body, found), kd.Proof)


def test_suggest_decreases_many_args():
    """There are over 100000 sums, so they must not be built before trying the arguments"""
    xs = smt.Ints(" ".join(f"x{i}" for i in range(48)))
    f = smt.Function("rec_suggest_many", *[Z] * 49)
    start = time.perf_counter()
    assert suggest_decreases(f, xs, 1 + f(*xs), budget=0.1) is None
    assert time.perf_counter() - start < 1.5
    body = smt.If(xs[0] <= 0, 0, 1 + f(xs[0] - 1, *xs[1:]))
    assert suggest_decreases(f, xs, body, timeout=1000, budget=60).eq(xs[0])


def test_suggest_decreases_no_files(monkeypatch, tmp_path):
    """`kernel.prove` writes a file when z3 gives up, but the search must not"""
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    monkeypatch.setattr(kd.config, "rlimit_per_ms", 1)
    xs = smt.Ints("a b c d")
    a, b, c, d = xs
    f = smt.Function("rec_suggest_files", *[Z] * 5)
    body = smt.If(a * b * c > 7, 0, 1 + f(b, c * a, d, a - 1))
    assert suggest_decreases(f, xs, body) is None
    assert not list(tmp_path.iterdir())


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
    monkeypatch.setattr(kd.config, "strict_define", False)
    first = kd.define("rec_twice", [n], n).defn
    assert kd.define("rec_twice", [n], n + 1).defn.admit
    monkeypatch.setattr(kd.config, "admit_enabled", False)
    with pytest.raises(ValueError, match="admit_enabled"):
        kd.define("rec_twice", [n], n + 1)
    assert kd.define("rec_twice", [n], n).defn is first


def test_identical_redefinition_after_registering(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = kd.define("rec_same", [n], n + 1)
    first = f.defn
    other = kd.prove(smt.ForAll([n], f(n) == 1 + n), by=[first])
    kd.definitions.register_definition(kd.kernel.make_unfolding(other))
    assert f.defn is other
    assert kd.define("rec_same", [n], n + 1).defn is first


def test_rejected_redefinition_changes_nothing(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = kd.define("rec_rejected", [n], n + 1)
    first = f.defn
    with pytest.raises(ValueError, match="Redefining"):
        kd.define("rec_rejected", [n], n + 2)
    assert f.defn is first


def test_registered_unfolding_is_not_a_definition(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    f = smt.Function("rec_registered", Z, Z)
    registered = kd.axiom(smt.ForAll([n], f(n) == n))
    kd.definitions.register_definition(kd.kernel.make_unfolding(registered))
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


def test_lemmas():
    """`by` helps to prove that a call decreases, but cannot make a wrong one pass"""
    half = kd.define("rec_half", [n], n / 2)
    smaller = kd.prove(smt.ForAll([n], n > 0, half(n) < n), by=[half.defn])

    def body(base):
        return lambda f: smt.If(n <= base, 0, 1 + f(half(n)))

    with pytest.raises(LemmaError, match="by="):
        define("rec_log2", [n], Z, body(1))
    f = define("rec_log2", [n], Z, body(1), by=smaller)
    assert kd.prove(f(4) == 2, by=[f.defn(4), f.defn(2), f.defn(1), half.defn])
    define("rec_log2_measure", [m, n], Z, lambda f: smt.If(n <= 1, 0, 1 + f(m, half(n))), decreases=n, by=[smaller])
    # half(-1) is -1
    with pytest.raises(LemmaError, match="must decrease"):
        define("rec_log2_bad", [n], Z, body(-2), by=[smaller, half.defn])
    # A certificate would have to record the lemma
    with pytest.raises(ValueError, match="lemmas"):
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


def test_certificate_keeps_unfolding():
    f = kd.define("rec_cert_unfolding", [n], n + 1)
    first = f.defn
    st = serialize_proof(kd.prove(f(0) == 1, by=[first]))
    other = kd.prove(smt.ForAll([n], f(n) == 1 + n), by=[first])
    kd.definitions.register_definition(kd.kernel.make_unfolding(other))
    deserialize_proof(st)
    assert f.defn is other


def test_certificate_order():
    """In a new process nothing is defined yet, and g is listed before the f that it uses"""
    f = kd.define("rec_cert_f", [n], n + 1)
    g = kd.define("rec_cert_g", [n], f(n) + 1)
    st = serialize_proof(kd.prove(g(0) == 2, by=[g.defn, f.defn]))
    # The new symbols can be unfolded afterwards
    code = (
        "import sys; from kdrag.contrib.cert import deserialize_proof; "
        "pf = deserialize_proof(sys.argv[1]); pf.thm.arg(0).defn"
    )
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
