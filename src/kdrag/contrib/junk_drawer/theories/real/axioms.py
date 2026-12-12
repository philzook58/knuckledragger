"""Opt-in axioms about the symbols declared in kdrag.real and their consequences.

For results from the analytic definitions, see kdrag.contrib.analysis.
"""

from kdrag import Theorem, axiom, prove
import kdrag.smt as smt
from kdrag.smt import And, ForAll, K, Lambda, Real, RealSort, Reals
from kdrag.real import (
    X,
    abs,
    acos,
    asin,
    const,
    cos,
    deriv,
    exp,
    has_lim_at,
    is_cont,
    is_diff,
    lim,
    ln,
    pi,
    pow,
    sin,
    sqrt,
    sqrt_lower,
    sqrt_upper,
)

from .arithmetic import f, g, poly

x, y, z = Reals("x y z")

axiom(ForAll([x], poly(K(RealSort(), x))))

axiom(poly(Lambda([x], x)))

axiom(ForAll([f, g], poly(f), poly(g), poly(f + g)))

axiom(ForAll([f, g], poly(f), poly(g), poly(f * g)))

pow_add = axiom(ForAll([x, y, z], x >= 0, pow(x, y + z) == pow(x, y) * pow(x, z)))

exp_add = axiom(ForAll([x, y], exp(x + y) == exp(x) * exp(y)))

exp_lower = axiom(ForAll([x], exp(x) >= 1 + x))  # tight low approximation at x = 0.

exp_pos = axiom(ForAll([x], exp(x) > 0))  # maybe we can derive this one?

exp_range = exp_pos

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

ln_mul = axiom(ForAll([x, y], x > 0, y > 0, ln(x * y) == ln(x) + ln(y)))

ln_one = prove(ForAll([x], ln(1) == 0), by=[ln_exp, exp_zero])

exp_ln = axiom(ForAll([x], x > 0, exp(ln(x)) == x))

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

lim_def = axiom(ForAll([f, x, y], has_lim_at(f, x, y), lim(f, x) == y))

diff_cont = axiom(ForAll([f], is_diff(f), is_cont(f)))

sin_diff = axiom(is_diff(Lambda([x], sin(x))))

sin_cont = prove(is_cont(Lambda([x], sin(x))), by=[sin_diff, diff_cont])

deriv_const = axiom(ForAll([x], deriv(const(x)) == const(0)))

deriv_ident = axiom(deriv(X) == const(1))

deriv_sin = axiom(deriv(Lambda([x], sin(x))) == Lambda([x], cos(x)))

deriv_cos = axiom(deriv(Lambda([x], cos(x))) == Lambda([x], -sin(x)))

deriv_exp = axiom(deriv(Lambda([x], exp(x))) == Lambda([x], exp(x)))

deriv_add = axiom(ForAll([f, g], deriv(f + g) == deriv(f) + deriv(g)))

deriv_mul = axiom(ForAll([f, g], deriv(f * g) == deriv(f) * g + f * deriv(g)))


def sqrt_bnd(n):
    x = Real("x")
    return axiom(
        ForAll(
            [x],
            x >= 0,
            And(sqrt_lower(x, n) <= sqrt(x), sqrt(x) <= sqrt_upper(x, n)),
        )
    )


@Theorem(ForAll(x, cos(x) == 1 - 2 * sin(x / 2) ** 2))
def cos_half_angle(l):
    x = l.fix()
    l.auto(by=[cos_add(x / 2, x / 2), pythag(x / 2)])
