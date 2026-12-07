import pytest

import kdrag as kd
from kdrag import Tail, kernel, prove
from kdrag.contrib.recursion.funrec import define_rec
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
    Length,
    Lambda,
    Not,
    Or,
    SeqRef,
    SeqSort,
    Unit,
)

Z = IntSort()
n, a, b, x = Ints("n a b x")


def test_factorial_and_fibonacci():
    fact = define_rec("fact", [n], Z, lambda f: If(n <= 0, 1, n * f(n - 1)), n)
    prove(fact(4) == 24, by=[fact.defn(i) for i in range(5)])
    fib = define_rec("fib", [n], Z, lambda f: If(n <= 1, 1, f(n - 1) + f(n - 2)), n)
    prove(fib(5) == 8, by=[fib.defn(i) for i in range(6)])


def test_upward_recursion_on_negative_integers():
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
def test_calls_that_do_not_decrease_are_rejected(body):
    name = f"bad{body.__code__.co_firstlineno}"
    with pytest.raises(ValueError, match="decrease"):
        define_rec(name, [n], Z, body, Abs(n))
    assert Function(name, Z, Z) not in kernel.defns
    # nothing was defined or reserved, so the name can still be used
    define_rec(name, [n], Z, lambda f: If(n <= 0, 0, f(n - 1)), Abs(n))


def test_recursive_conditions():
    # the check is semantic, so a call in a condition is fine when it decreases
    f = define_rec(
        "rec_cond", [n], Z, lambda f: If(n <= 0, 0, If(f(n - 1) > 0, f(n - 1), 1)), n
    )
    prove(f(2) == 1, by=[f.defn(i) for i in range(3)])


def test_defined_helpers():
    g = kd.define("helper", [n], n + 1)
    f = define_rec("with_helper", [n], Z, lambda f: If(n <= 0, 0, g(f(n - 1))), n)
    prove(f(2) == 2, by=[f.defn(i) for i in range(3)] + [g.defn])


def test_codomains():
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


def test_changing_parameters():
    f = define_rec(
        "fib_acc", [n, a, b], Z, lambda f: If(n <= 0, a, f(n - 1, b, a + b)), n
    )
    prove(f(2, 1, 1) == 2, by=[f.defn(2, 1, 1), f.defn(1, 1, 2), f.defn(0, 2, 3)])


def test_ackermann():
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


def test_reverse_with_gas():
    # Recursion on a gas argument, then the usual equation once gas covers the length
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
    rev = kd.define("rev", [xs], rev_aux(Length(xs), xs))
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
