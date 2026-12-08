"""
Axioms about functions declared in `kdrag.theories.real`, moved out of it.

None of these follow from a definition. `kdrag.contrib.analysis` should derive
what it needs instead.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag import QForAll, Theorem, axiom, prove
from kdrag.smt import And, ForAll, Lambda, Reals
from kdrag.theories.real import (
    X,
    abs,
    acos,
    asin,
    const,
    cont_at,
    cos,
    deriv,
    diff_cont,
    exp,
    f,
    g,
    is_cont,
    is_diff,
    ln,
    pi,
    sin,
)
import kdrag.theories.real.complex as complex

x, y, t, s, S = Reals("x y t s S")

exp_add = axiom(ForAll([x, y], exp(x + y) == exp(x) * exp(y)))
exp_lower = axiom(ForAll([x], exp(x) >= 1 + x))  # tight low approximation at x = 0.
exp_pos = axiom(ForAll([x], exp(x) > 0))  # maybe we can derive this one?
exp_range = exp_pos
# kd.contract(exp, [x], smt.BoolVal(True), exp(x) > 0, by=[exp_pos])
exp_pos_ge_one = prove(ForAll([x], x >= 0, exp(x) >= 1), by=[exp_lower])

exp_zero = prove(ForAll([x], exp(0) == 1), by=[exp_add, exp_pos])

exp_div = prove(ForAll([x, y], exp(x) * exp(-x) == 1), by=[exp_add, exp_zero])
exp_nzero = prove(ForAll([x], exp(x) != 0), by=[exp_div])
exp_inv = prove(ForAll([x], exp(-x) == 1 / exp(x)), by=[exp_div])


@Theorem(ForAll([x, y], x <= y, exp(x) <= exp(y)))
def exp_mono(l):
    # exp(x) <= exp(x) * exp(y-x) == exp(y)
    x, y = l.fixes()
    l.intro()
    l.have(exp(y) == exp(y - x) * exp(x), by=[exp_add(y - x, x)])
    l.have(exp(y - x) >= 1, by=[exp_pos_ge_one(y - x)])
    l.auto(by=[exp_pos])


exp_neg_le_1 = prove(ForAll([x], x <= 0, exp(x) <= 1), by=[exp_mono, exp_zero])

ln_exp = axiom(ForAll([x], ln(exp(x)) == x))
# TODO. some of these are redundant depending on the range of ln being R.
ln_mul = axiom(ForAll([x, y], x > 0, y > 0, ln(x * y) == ln(x) + ln(y)))
ln_one = prove(ForAll([x], ln(1) == 0), by=[ln_exp, exp_zero])

exp_ln = axiom(ForAll([x], x > 0, exp(ln(x)) == x))

# https://en.wikipedia.org/wiki/List_of_trigonometric_identities

pythag = axiom(ForAll([x], cos(x) ** 2 + sin(x) ** 2 == 1))
pythag_1 = prove(ForAll([x], 1 - sin(x) ** 2 == cos(x) ** 2), by=[pythag])
pythag_2 = prove(ForAll([x], 1 - cos(x) ** 2 == sin(x) ** 2), by=[pythag])

cos_range = prove(ForAll([x], And(cos(x) >= -1, cos(x) <= 1)), by=[pythag])
sin_range = prove(ForAll([x], And(sin(x) >= -1, sin(x) <= 1)), by=[pythag])
cos_abs_le = prove(ForAll([x], abs(cos(x)) <= 1), by=[cos_range, abs.defn])
sin_abs_le = prove(ForAll([x], abs(sin(x)) <= 1), by=[sin_range, abs.defn])

cos_0 = axiom(cos(0) == 1)
sin_0 = prove(sin(0) == 0, by=[pythag, cos_0])

pi_bnd = axiom(And(3.14159 < pi, pi < 3.14160))

cos_pi = axiom(cos(pi) == -1)
sin_pi = prove(sin(pi) == 0, by=[pythag, cos_pi])

cos_neg = axiom(ForAll([x], cos(-x) == cos(x)))
sin_neg = axiom(ForAll([x], sin(-x) == -sin(x)))

cos_add = axiom(ForAll([x, y], cos(x + y) == cos(x) * cos(y) - sin(x) * sin(y)))
sin_add = axiom(ForAll([x, y], sin(x + y) == sin(x) * cos(y) + cos(x) * sin(y)))


@Theorem(ForAll([x, y], cos(x - y) == cos(x) * cos(y) + sin(x) * sin(y)))
def cos_diff(l):
    x, y = l.fixes()
    assert isinstance(y, smt.ArithRef)  # make typechecker stop complaining
    l.have(
        cos(x - y) == cos(x) * cos(-y) - sin(x) * sin(-y),
        by=[cos_add(x, -y)],
    )
    l.auto(by=[cos_neg(y), sin_neg(y)])


acos_cos = axiom(ForAll([x], x >= -1, x <= 1, cos(acos(x)) == x))
acos_range = axiom(ForAll([x], x >= -1, x <= 1, And(acos(x) >= 0, acos(x) <= pi)))
asin_sin = axiom(ForAll([x], x >= -1, x <= 1, sin(asin(x)) == x))
asin_range = axiom(
    ForAll([x], x >= -1, x <= 1, And(asin(x) >= -pi / 2, asin(x) <= pi / 2))
)

sin_diff = axiom(is_diff(Lambda([x], sin(x))))
sin_cont = prove(is_cont(Lambda([x], sin(x))), by=[sin_diff, diff_cont])

# These `deriv` axioms are inconsistent. Leibniz's rule for every function fails
# for the indicator e of {0}: e * X is the zero function, so its derivative is 0,
# but deriv(e) * X + e * deriv(X) is 1 at 0.
deriv_const = axiom(ForAll([x], deriv(const(x)) == const(0)))
deriv_ident = axiom(deriv(X) == const(1))
deriv_add = axiom(ForAll([f, g], deriv(f + g) == deriv(f) + deriv(g)))
deriv_mul = axiom(ForAll([f, g], deriv(f * g) == deriv(f) * g + f * deriv(g)))
deriv_sin = axiom(deriv(Lambda([x], sin(x))) == Lambda([x], cos(x)))
deriv_cos = axiom(deriv(Lambda([x], cos(x))) == Lambda([x], -sin(x)))
deriv_exp = axiom(deriv(Lambda([x], exp(x))) == Lambda([x], exp(x)))

# The addition law for `complex.expi`.
C = complex.C
expi = complex.expi
c = kd.tactics.Calc([t, s], expi(t) * expi(s))
c.eq(C.C(cos(t), sin(t)) * C.C(cos(s), sin(s)), by=[expi.defn])
c.eq(
    C.C(
        cos(t) * cos(s) - sin(t) * sin(s),
        cos(t) * sin(s) + sin(t) * cos(s),
    ),
    by=[complex.mul.defn],
)
_1 = c.qed()
c = kd.tactics.Calc([t, s], C.C(cos(t + s), sin(t + s)))
c.eq(expi(t + s), by=[expi.defn])
_2 = c.qed()

_3 = prove(
    QForAll(
        [t, s],
        C.C(
            cos(t) * cos(s) - sin(t) * sin(s),
            cos(t) * sin(s) + sin(t) * cos(s),
        )
        == C.C(cos(t + s), sin(t + s)),
    ),
    by=[cos_add, sin_add],
)
expi_mul = prove(QForAll([t, s], expi(t) * expi(s) == expi(t + s)), by=[_1, _2, _3])


# Continuity of sine and cosine from the axioms above.
@Theorem(ForAll(x, cont_at(Lambda(S, sin(S)), x)))
def cont_at_sin(l):
    l.fix()
    f = Lambda(x, sin(x))
    l.auto(by=[sin_cont, is_cont.defn(f)])


@Theorem(ForAll(x, cos(x) == 1 - 2 * sin(x / 2) ** 2))
def cos_half_angle(l):
    x = l.fix()
    l.auto(by=[cos_add(x / 2, x / 2), pythag(x / 2)])


@Theorem(ForAll(x, cont_at(Lambda(S, cos(S)), x)))
def cont_at_cos(l):
    p = l.fix()
    l.unfold(cont_at)
    eps = l.fix()
    l.intro()
    f = Lambda(x, sin(x))
    h = l.have(cont_at(f, p / 2), by=[cont_at_sin(p / 2)])
    l.unfold(cont_at, at=h)
    h = l.ctx[-1]
    positive = l.have(eps / 4 > 0, by=[])
    delta, _ = l.obtain(l.specialize(h, eps / 4, positive))
    l.exists(2 * delta)
    l.split()
    l.auto()
    y = l.fix()
    l.intro()
    a, b = sin(p / 2), sin(y / 2)
    l.have(abs(p / 2 - y / 2) < delta, by=[abs.defn])
    l.have(abs(a - b) < eps / 4, by=[])
    l.auto(
        by=[
            cos_half_angle(p),
            cos_half_angle(y),
            sin_range(p / 2),
            sin_range(y / 2),
            abs.defn,
        ]
    )


@Theorem(is_cont(Lambda(x, cos(x))))
def is_cont_cos(l):
    l.unfold(is_cont)
    l.auto(by=[cont_at_cos])
