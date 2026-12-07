"""
Legacy real definitions, including axiomatic transcendental functions.
"""

import kdrag.smt as smt
from kdrag.smt import (
    And,
    BoolSort,
    Const,
    Exists,
    ForAll,
    Function,
    K,
    Lambda,
    Real,
    RealSort,
    is_app,
    is_var,
)
import kdrag as kd
from kdrag import NewType, Theorem, axiom, define, prove

from kdrag.contrib.analysis.real import (
    R,
    RFun,
    RSeq,
    X,
    abs,
    pow,
    add,
    const,
    f,
    g,
    has_lim_at,
    is_cont,
    mul,
    sqrt,
    sub,
    x,
    y,
    z,
)

real_db = []
real_simp = []


def rlemma(thm, by=[], **kwargs):
    return prove(thm, by + real_db + real_simp, **kwargs)


poly = Function("poly", RFun, BoolSort())
axiom(ForAll([x], poly(K(RealSort(), x))))
axiom(poly(Lambda([x], x)))
axiom(ForAll([f, g], poly(f), poly(g), poly(f + g)))
axiom(ForAll([f, g], poly(f), poly(g), poly(f * g)))


def abstract_arith(t: smt.ExprRef) -> smt.ExprRef:
    """
    Z3 has difficult ematching over arithmetic expressions.
    Abstracting them to uninterpreted functions can help.
    """
    if is_var(t):
        return t
    elif is_app(t):
        if t.decl() == (x + y).decl():
            return add(abstract_arith(t.arg(0)), abstract_arith(t.arg(1)))
        elif t.decl() == (x - y).decl():
            return sub(abstract_arith(t.arg(0)), abstract_arith(t.arg(1)))
        elif t.decl() == (x * y).decl():
            return mul(abstract_arith(t.arg(0)), abstract_arith(t.arg(1)))
        else:
            f = t.decl()
            return f(*[abstract_arith(c) for c in t.children()])
    else:
        raise Exception("unimplemented case in abstract_arith", t)


pow_add = axiom(ForAll([x, y, z], x >= 0, pow(x, y + z) == pow(x, y) * pow(x, z)))


exp = Function("Real.exp", R, R)  # smt.Const("exp", kd.R >> kd.R)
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

ln = Function("Real.ln", kd.R, kd.R)
ln_exp = axiom(ForAll([x], ln(exp(x)) == x))
# TODO. some of these are redundant depending on the range of ln being R.
ln_mul = axiom(ForAll([x, y], x > 0, y > 0, ln(x * y) == ln(x) + ln(y)))
ln_one = prove(ForAll([x], ln(1) == 0), by=[ln_exp, exp_zero])

exp_ln = axiom(ForAll([x], x > 0, exp(ln(x)) == x))


cos = Function("Real.cos", R, R)  # smt.Const("cos", kd.R >> kd.R)
sin = Function("Real.sin", R, R)  # smt.Const("sin", kd.R >> kd.R)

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

pi = Const("pi", kd.R)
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


tan = define("tan", [x], sin(x) / cos(x))
atan = Function("atan", R, R)  # smt.Const("atan", kd.R >> kd.R)

acos = Function("acos", R, R)
acos_cos = axiom(ForAll([x], x >= -1, x <= 1, cos(acos(x)) == x))
acos_range = axiom(ForAll([x], x >= -1, x <= 1, And(acos(x) >= 0, acos(x) <= pi)))
asin = Function("asin", R, R)
asin_sin = axiom(ForAll([x], x >= -1, x <= 1, sin(asin(x)) == x))
asin_range = axiom(
    ForAll([x], x >= -1, x <= 1, And(asin(x) >= -pi / 2, asin(x) <= pi / 2))
)

lim = Function("lim", RFun, R, R)
lim_def = axiom(ForAll([f, x, y], has_lim_at(f, x, y), lim(f, x) == y))


has_diff_at = Function("has_diff_at", RFun, R, R, BoolSort())
diff_at = define("diff_at", [f, x], Exists([y], has_diff_at(f, x, y)))
is_diff = define("is_diff", [f], ForAll([x], diff_at(f, x)))
diff_cont = axiom(ForAll([f], is_diff(f), is_cont(f)))

sin_diff = axiom(is_diff(Lambda([x], sin(x))))
sin_cont = prove(is_cont(Lambda([x], sin(x))), by=[sin_diff, diff_cont])


# Since not all functions are differentiable, the connection of deriv to the analytic definition of derivative is a proof obligation
deriv = Function("deriv", RFun, RFun)
deriv_const = axiom(ForAll([x], deriv(const(x)) == const(0)))
deriv_ident = axiom(deriv(X) == const(1))
deriv_sin = axiom(deriv(Lambda([x], sin(x))) == Lambda([x], cos(x)))
deriv_cos = axiom(deriv(Lambda([x], cos(x))) == Lambda([x], -sin(x)))
deriv_exp = axiom(deriv(Lambda([x], exp(x))) == Lambda([x], exp(x)))
deriv_add = axiom(ForAll([f, g], deriv(f + g) == deriv(f) + deriv(g)))
deriv_mul = axiom(ForAll([f, g], deriv(f * g) == deriv(f) * g + f * deriv(g)))

# Many notions of integrable.
is_integ = Function("is_integ", RFun, BoolSort())

integrate = Function("integrate", RFun, R, R, R)
summation = Function("summation", RFun, R, R, R)

Powser = NewType("Powser", RSeq)
# is_convergent_at

# Bounds
# https://arxiv.org/pdf/0708.3721
# Marc Daumas, David Lester, and César Munoz. 2008. Verified real number calculations:
# A library for interval arithmetic. IEEE Trans. Comput. 58, 2 (2008), 226–237.


def sqrt_upper(x, n):
    assert n >= 0
    if n == 0:
        return x + 1
    else:
        y = sqrt_upper(x, n - 1)
        return (y + x / y) / 2


def sqrt_lower(n, x):
    assert n >= 0
    return x / sqrt_upper(x, n)


def sqrt_bnd(n):
    x = Real("x")
    return axiom(
        ForAll(
            [x],
            x >= 0,
            And(sqrt_lower(x, n) <= sqrt(x), sqrt(x) <= sqrt_upper(x, n)),
        )
    )


def sin_lower(n, x):
    assert n >= 0
    sum(x**n)
