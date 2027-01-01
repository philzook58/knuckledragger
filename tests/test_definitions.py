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

    # What is left has an equation for each constructor, not one for any `c`
    Color = kd.Enum("EqnsColor", "Red Green Blue")
    c = smt.Const("c", Color)
    k = kd.define("eqns_color", [c], If(c == Color.Red, 1, If(Color.is_Green(c), 2, 3)))
    k2 = kd.define("eqns_color2", [c], If(Color.is_Red(c), 1, 2))
    assert k2.eqns["Red"].thm.eq(k2(Color.Red) == 1)
    assert k2.eqns["Green"].thm.eq(k2(Color.Green) == 2)
    assert k2.eqns["Blue"].thm.eq(k2(Color.Blue) == 2)
    assert k.eqns["Red"].thm.eq(k(Color.Red) == 1)

    # Without branches it is the definition
    h = kd.define("eqns_none", [n], n + 1)
    assert h.eqns == (h.defn,)
