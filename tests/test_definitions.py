import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.smt import And, ForAll, If


def thms(f):
    return [pf.thm for pf in f.eqns]


def test_eqns():
    n = smt.Int("n")
    L = kd.Inductive("EqnsList")
    L.declare("Nil")
    L.declare("Cons", ("head", smt.IntSort()), ("tail", L))
    L = L.create()
    xs, ys = smt.Consts("xs ys", L)
    head, tail = smt.Int("head"), smt.Const("tail", L)

    # The last constructor is what is left
    length = smt.Function("eqns_length", L, smt.IntSort())
    length = kd.define("eqns_length", [xs], If(L.is_Nil(xs), 0, 1 + length(xs.tail)))
    nil, cons = thms(length)
    assert nil.eq(length(L.Nil) == 0)
    assert cons.eq(ForAll([head, tail], length(L.Cons(head, tail)) == 1 + length(tail)))

    # Several values at once, with a condition that does not fix a variable
    both = And(L.is_Cons(xs), L.is_Cons(ys), xs.head > 0)
    f = kd.define("eqns_both", [xs, ys], If(both, ys.head, xs.head))
    head1, tail1 = smt.Int("head1"), smt.Const("tail1", L)
    x, y = L.Cons(head, tail), L.Cons(head1, tail1)
    assert thms(f)[0].eq(ForAll([head, tail, head1, tail1], head > 0, f(x, y) == head1))
    assert len(f.eqns) == 2

    # By the constructors on the left
    assert length.eqns["Cons"] is length.eqns[1]
    assert f.eqns["Cons"] is f.eqns[0]
    with pytest.raises(KeyError, match="0 equations have 'Nil'"):
        f.eqns["Nil"]

    # Without branches it is the definition
    h = kd.define("eqns_none", [n], n + 1)
    assert h.eqns == (h.defn,)
