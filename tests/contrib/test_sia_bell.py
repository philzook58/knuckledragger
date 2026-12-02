"""
The SIA order lemmas from https://www.philipzucker.com/kd_intu/ (proved there with
nanoCoP-i), replayed with `contrib.sia.iprove`. Axioms are Bell, "A Primer of
Infinitesimal Analysis", p. 19. They are local to this test, not library axioms.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.sia import iaxiom, instan, iprove, isubst, modus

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


def imp_trans(ab, bc):
    """From A → B and B → C conclude A → C, via a propositional schema."""
    h, p, q = [kd.FreshVar(n, smt.BoolSort()) for n in "hpq"]
    schema = iprove(
        smt.Implies(
            smt.Implies(h, p), smt.Implies(smt.Implies(p, q), smt.Implies(h, q))
        )
    )
    a, b, c = ab.thm.arg(0), ab.thm.arg(1), bc.thm.arg(1)
    return modus(modus(isubst(schema, (h, a), (p, b), (q, c)), ab), bc)


def test_not_every_nilsquare_is_zero():
    """Bell's Theorem 1.1 (ii), as `(∀d. d·d = 0 → d = 0) → False`."""
    d = smt.Const("d", R)
    mul_zero = iaxiom(ForAll([a], a * zero == zero))
    microcancel = iaxiom(
        ForAll([a, b], ForAll([d], d * d == zero, a * d == b * d), a == b)
    )
    all_zero = ForAll([d], d * d == zero, d == zero)
    # If every nilsquare is 0, then 0·d = 1·d on nilsquares (both are 0).
    step1 = iprove(
        smt.Implies(all_zero, ForAll([d], d * d == zero, zero * d == one * d)),
        by=[mul_zero],
    )
    # Microcancellation turns that into 0 = 1 (by hand: it fits no class).
    step2 = instan(microcancel, zero, one)
    # And 0 = 1 contradicts 0 < 1.
    step3 = iprove(
        smt.Implies(zero == one, smt.BoolVal(False)), by=[lt_dich, lt_irrefl]
    )
    pf = imp_trans(imp_trans(step1, step2), step3)
    assert pf.thm.eq(smt.Implies(all_zero, smt.BoolVal(False)))
    assert pf.fvs == frozenset()
