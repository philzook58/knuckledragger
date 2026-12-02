"""
The SIA order lemmas from https://www.philipzucker.com/kd_intu/ (proved there with
nanoCoP-i), replayed with `contrib.sia.iprove`. Axioms are Bell, "A Primer of
Infinitesimal Analysis", p. 19. They are local to this test, not library axioms.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.sia import iaxiom, iprove

R = smt.DeclareSort("R")
add = smt.Function("add", R, R, R)
mul = smt.Function("mul", R, R, R)
lt = smt.Function("lt", R, R, smt.BoolSort())
kd.notation.add.register(R, add)
kd.notation.mul.register(R, mul)
kd.notation.lt.register(R, lt)

zero, one = smt.Consts("zero one", R)
a, b, c = smt.Consts("a b c", R)
ForAll = smt.ForAll  # kdrag's ForAll curries extra arguments as premises

add_zero = iaxiom(ForAll([a], zero + a == a))
add_comm = iaxiom(ForAll([a, b], a + b == b + a))
lt_trans = iaxiom(ForAll([a, b, c], a < b, b < c, a < c))
lt_irrefl = iaxiom(ForAll([a], smt.Not(a < a)))
add_lt_mono = iaxiom(ForAll([a, b, c], a < b, a + c < b + c))
lt_dich = iaxiom(ForAll([a], smt.Or(zero < a, a < one)))
# Not usable by iprove: x ≠ 0 on the left of → fits no class (and with
# microcancellation these are what make SIA classically inconsistent).
#   mul_inv     = ForAll([a], a != zero, a * inv(a) == one)
#   distinct_lt = ForAll([a, b], a != b, Or(a < b, b < a))


def test_bell_order_lemmas():
    add_lt_mono_left = iprove(
        ForAll([a, b, c], a < b, c + a < c + b), by=[add_lt_mono, add_comm]
    )
    add_zero_right = iprove(ForAll([a], a + zero == a), by=[add_zero, add_comm])
    ne_of_lt = iprove(ForAll([a], zero < a, zero != a), by=[lt_irrefl])
    zero_ne_one = iprove(zero != one, by=[lt_dich, lt_irrefl])
    zero_lt_one = iprove(zero < one, by=[lt_dich, lt_irrefl])
    one_lt_two = iprove(one < one + one, by=[zero_lt_one, add_lt_mono, add_zero])
    zero_lt_two = iprove(zero < one + one, by=[zero_lt_one, one_lt_two, lt_trans])
    classes = {
        name: pf.reason[1]
        for name, pf in [
            ("add_lt_mono_left", add_lt_mono_left),
            ("add_zero_right", add_zero_right),
            ("ne_of_lt", ne_of_lt),
            ("zero_ne_one", zero_ne_one),
            ("zero_lt_one", zero_lt_one),
            ("one_lt_two", one_lt_two),
            ("zero_lt_two", zero_lt_two),
        ]
    }
    print(classes)
    assert classes == {
        "add_lt_mono_left": [5],
        "add_zero_right": [5],
        "ne_of_lt": [5],
        "zero_ne_one": [6],
        "zero_lt_one": [6],
        "one_lt_two": [5],
        "zero_lt_two": [5],
    }
