import pytest

import kdrag as kd
from kdrag import Tail, kernel, prove
from kdrag.contrib.recursion import funrec, funrec_axiom
from kdrag.smt import (
    Abs,
    ArraySort,
    BoolSort,
    Concat,
    Const,
    DeclareSort,
    Empty,
    ForAll,
    Function,
    If,
    Implies,
    Int,
    Ints,
    IntSort,
    IntVal,
    K,
    Length,
    Lambda,
    Map,
    Not,
    Or,
    RecAddDefinition,
    RecFunction,
    SeqRef,
    SeqSort,
    Unit,
    parse_smt2_string,
)

Z = IntSort()
n, a, b, x = Ints("n a b x")


class Impl:
    """One implementation, adding a suffix so that definitions do not clash"""

    def __init__(self, tag, define):
        self.tag, self.define = tag, define

    def __call__(self, name, *args):
        return self.define(f"{name}_{self.tag}", *args)


@pytest.fixture(params=["proved", "axiom"])
def define_rec(request):
    mod = funrec if request.param == "proved" else funrec_axiom
    return Impl(request.param, mod.define_rec)


def test_factorial_and_fibonacci(define_rec):
    fact = define_rec("fact", [n], Z, lambda f: If(n <= 0, 1, n * f(n - 1)), n)
    prove(fact(4) == 24, by=[fact.defn(i) for i in range(5)])
    fib = define_rec("fib", [n], Z, lambda f: If(n <= 1, 1, f(n - 1) + f(n - 2)), n)
    prove(fib(5) == 8, by=[fib.defn(i) for i in range(6)])


def test_upward_recursion_on_negative_integers(define_rec):
    f = define_rec("up", [n], Z, lambda f: If(n >= 0, 0, 1 + f(n + 1)), -n)
    prove(f(-2) == 2, by=[f.defn(i) for i in [-2, -1, 0]])


@pytest.mark.parametrize(
    "body",
    [
        lambda f: f(n),
        lambda f: f(n) + 1,
        lambda f: f(n - 1),
        lambda f: If(n <= 0, 0, f(n + 1)),
        lambda f: If(n >= 0, 1, n * f(n - 1)),
        lambda f: If(n <= 0, 0, f(f(n - 1))),  # nested: the outer call is unbounded
    ],
)
def test_calls_that_do_not_decrease_are_rejected(define_rec, body):
    name = f"bad{body.__code__.co_firstlineno}"
    with pytest.raises(ValueError, match="decrease|nested"):
        define_rec(name, [n], Z, body, Abs(n))
    assert Function(f"{name}_{define_rec.tag}", Z, Z) not in kernel.defns
    # nothing was defined or reserved, so the name can still be used
    define_rec(name, [n], Z, lambda f: If(n <= 0, 0, f(n - 1)), Abs(n))


def test_recursive_conditions(define_rec):
    # A semantic check accepts a call in a condition when it decreases.
    # The syntactic walk rejects every call in a condition.
    def body(f):
        return If(n <= 0, 0, If(f(n - 1) > 0, f(n - 1), 1))

    if define_rec.tag == "axiom":
        with pytest.raises(ValueError, match="Recursive conditions"):
            define_rec("rec_cond", [n], Z, body, n)
    else:
        f = define_rec("rec_cond", [n], Z, body, n)
        prove(f(2) == 1, by=[f.defn(i) for i in range(3)])


def test_undefined_helpers(define_rec):
    # The axiom version insists that other symbols are already defined, so a later
    # definition cannot hide a cycle through f. The proved version holds for any g.
    g = Function(f"undefined_helper_{define_rec.tag}", Z, Z)

    def body(f):
        return If(n <= 0, 0, g(f(n - 1)))

    if define_rec.tag == "axiom":
        with pytest.raises(ValueError, match="must be defined"):
            define_rec("uses_helper", [n], Z, body, n)
    else:
        f = define_rec("uses_helper", [n], Z, body, n)
        prove(f(1) == g(0), by=[f.defn(1), f.defn(0)])


def test_defined_helpers(define_rec):
    g = kd.define(f"helper_{define_rec.tag}", [n], n + 1)
    f = define_rec("with_helper", [n], Z, lambda f: If(n <= 0, 0, g(f(n - 1))), n)
    prove(f(2) == 2, by=[f.defn(i) for i in range(3)] + [g.defn])


def test_codomains(define_rec):
    even = define_rec(
        "even", [n], BoolSort(), lambda f: If(n <= 0, True, Not(f(n - 1))), n
    )
    prove(even(4), by=[even.defn(i) for i in range(5)])
    odd = define_rec("odd", [n], BoolSort(), lambda f: Implies(n > 0, Not(f(n - 1))), n)
    prove(Not(odd(3)), by=[odd.defn(i) for i in range(4)])
    S = SeqSort(Z)
    countdown = define_rec(
        "countdown", [n], S, lambda f: If(n <= 0, Empty(S), [n] + f(n - 1)), n
    )
    prove(countdown(2) == [2, 1] + Empty(S), by=[countdown.defn(i) for i in range(3)])
    shift = define_rec(
        "shift",
        [n],
        ArraySort(Z, Z),
        lambda f: If(n <= 0, Lambda([x], x), Lambda([x], f(n - 1)[x] + 1)),
        n,
    )
    prove(shift(1)[7] == 8, by=[shift.defn(0), shift.defn(1)])


def test_changing_parameters(define_rec):
    f = define_rec(
        "fib_acc", [n, a, b], Z, lambda f: If(n <= 0, a, f(n - 1, b, a + b)), n
    )
    prove(f(2, 1, 1) == 2, by=[f.defn(2, 1, 1), f.defn(1, 1, 2), f.defn(0, 2, 3)])


def test_ackermann(define_rec):
    # Two integer recursions instead of a lexicographic measure. row(n, g) is the
    # row after g, and A(m) is the function n ↦ ackermann(m, n).
    m = Int("m")
    g = Const("g", ArraySort(Z, Z))
    row = define_rec(
        "ack_row", [n, g], Z, lambda row: If(n <= 0, g[1], g[row(n - 1, g)]), n
    )
    A = define_rec(
        "ack",
        [m],
        ArraySort(Z, Z),
        lambda A: If(m <= 0, Lambda([n], n + 1), Lambda([n], row(n, A(m - 1)))),
        m,
    )
    prove(ForAll([n], A(0)[n] == n + 1), by=[A.defn(0)])
    l = kd.Lemma(ForAll([m], m >= 0, A(m + 1)[0] == A(m)[1]))
    m0 = l.fix()
    l.intros()
    l.auto(by=[A.defn(m0 + 1), row.defn(0, A(m0))])
    l.qed()
    l = kd.Lemma(ForAll([m, n], m >= 0, n >= 0, A(m + 1)[n + 1] == A(m)[A(m + 1)[n]]))
    m0, n0 = l.fixes()
    l.intros()
    l.auto(by=[A.defn(m0 + 1), row.defn(n0 + 1, A(m0))])
    l.qed()


def test_reverse_with_gas(define_rec):
    # Recursion on a gas argument, then the usual equation once gas covers the length
    tag = define_rec.tag
    S = SeqSort(DeclareSort("GasReverse.Element"))
    xs = Const("xs", S)
    gas, more = Ints("gas more")
    rev_aux = define_rec(
        "rev_aux",
        [gas, xs],
        S,
        lambda r: If(
            Or(gas <= 0, Length(xs) == 0), Empty(S), r(gas - 1, Tail(xs)) + [xs[0]]
        ),
        gas,
    )
    rev = kd.define(f"rev_{tag}", [xs], rev_aux(Length(xs), xs))
    # once both budgets cover the length, the results agree
    l = kd.Lemma(
        ForAll(
            [xs],
            ForAll(
                [gas, more],
                gas >= Length(xs),
                more >= Length(xs),
                rev_aux(gas, xs) == rev_aux(more, xs),
            ),
        )
    )
    xs0 = l.fix()
    l.induct(xs0)
    l.auto(by=[rev_aux.defn])
    y, ys = l.fixes()
    l.intros()
    gas0, more0 = l.fixes()
    l.intros()
    whole = Concat(Unit(y), ys)
    l.auto(by=[rev_aux.defn(gas0, whole), rev_aux.defn(more0, whole)])
    enough_gas = l.qed()
    l = kd.Lemma(
        ForAll([xs], rev(xs) == If(Length(xs) == 0, Empty(S), rev(Tail(xs)) + [xs[0]]))
    )
    xs0 = l.fix()
    assert isinstance(xs0, SeqRef)
    l.cases(Length(xs0) == 0)
    l.auto(by=[rev.defn(xs0), rev_aux.defn(Length(xs0), xs0)])
    l.auto(
        by=[
            rev.defn(xs0),
            rev_aux.defn(Length(xs0), xs0),
            rev.defn(Tail(xs0)),
            enough_gas(Tail(xs0), Length(xs0) - 1, Length(Tail(xs0))),
        ]
    )
    l.qed()


# The axiom version trusts its syntactic walk, which must not miss a recursive call
# or a cycle through a definition. The proved version needs no such checks.


@pytest.mark.parametrize(
    "body",
    [
        lambda f: If(n <= 0, 0, f(f(n - 1))),
        lambda f: If(ForAll([x], x >= n), 0, f(n - 1)),
    ],
)
def test_axiom_unsupported_syntax(body):
    with pytest.raises(ValueError, match="nested|quantifiers"):
        funrec_axiom.define_rec("ax_unsupported", [n], Z, body, Abs(n))


def test_axiom_hidden_dependency():
    f = Function("ax_hidden", Z, Z)
    kernel.define("ax_wrapper", [n], f(n))
    with pytest.raises(ValueError, match="registered definition"):
        funrec_axiom.define_rec(
            "ax_hidden", [n], Z, lambda f: If(n <= 0, 0, f(n - 1)), n
        )


def _mapped_call(f):
    return Map(f, K(Z, n))[0]


def _as_array_call(f):
    formula = parse_smt2_string(
        "(assert (= (select (_ as-array target) index) 0))",
        decls={"target": f, "index": n},
    )[0]
    return formula.arg(0)


@pytest.mark.parametrize("hidden_call", [_mapped_call, _as_array_call])
def test_axiom_function_in_operator_parameter(hidden_call):
    name = f"ax_param_{hidden_call.__name__}"
    with pytest.raises(ValueError, match="AST-valued operator parameters"):
        funrec_axiom.define_rec(name, [n], Z, lambda f: hidden_call(f) + 1, n)
    # nor through a registered wrapper
    f = Function(f"{name}_wrapped", Z, Z)
    wrapper = kernel.define(f"{name}_wrapper", [n], hidden_call(f))
    with pytest.raises(ValueError, match="registered definition"):
        funrec_axiom.define_rec(f"{name}_wrapped", [n], Z, lambda f: wrapper(n) + 1, n)


def test_axiom_solver_native_recursion():
    native = RecFunction("ax_native", Z, Z)
    RecAddDefinition(native, n, n)
    with pytest.raises(ValueError, match="solver-native recursive"):
        funrec_axiom.define_rec("ax_uses_native", [n], Z, lambda f: native(n) + 1, n)


def test_axiom_undefined_constants_and_parameters():
    c = Int("ax_external")
    with pytest.raises(ValueError, match="must be defined"):
        funrec_axiom.define_rec(
            "ax_const", [n], Z, lambda f: If(n <= 0, c, f(n - 1)), n
        )
    # a parameter may appear free, and so may a defined constant
    funrec_axiom.define_rec(
        "ax_param", [n, c], Z, lambda f: If(n <= 0, c, f(n - 1, c)), n
    )
    kd.define_const(c.decl().name(), IntVal(3))
    funrec_axiom.define_rec("ax_const", [n], Z, lambda f: If(n <= 0, c, f(n - 1)), n)


def test_axiom_measure_is_checked():
    # the measure may not call f or mention undefined symbols
    h = Function("ax_undefined_measure", Z, Z)
    with pytest.raises(ValueError, match="must be defined"):
        funrec_axiom.define_rec(
            "ax_measure", [n], Z, lambda f: If(n <= 0, 0, f(n - 1)), h(n)
        )
