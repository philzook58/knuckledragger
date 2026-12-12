"""The natural logarithm and positive-base real powers."""

from kdrag import Theorem, define, prove
import kdrag.real as real
from kdrag.smt import Exists, ForAll, If, Lambda, Reals
from kdrag.tactics import choose_fun

from .cont import cont_on
from .deriv import cont_on_of_has_deriv_at
from .exp import (
    exp,
    exp_add,
    exp_inv,
    exp_lower,
    exp_pos,
    exp_strict_mono,
    exp_zero,
    has_deriv_at_exp,
)
from .ivt import intermediate_value_of_nested_intervals

x, y, z, t = Reals("x y z t")
_exponential = Lambda(t, exp(t))


@Theorem(ForAll(x, x > 0, Exists(y, exp(y) == x)))
def exp_surjective_positive(l):
    x = l.fix()
    l.intro()
    lo, hi = -1 / x, x
    l.have(lo < hi, by=[])
    l.have(exp(lo) < x, by=[exp_inv(1 / x), exp_lower(1 / x), exp_pos(1 / x)])
    l.have(x < exp(hi), by=[exp_lower(hi)])
    l.have(
        cont_on(_exponential, real.icc(lo, hi)),
        by=[
            cont_on_of_has_deriv_at(_exponential, _exponential, lo, hi),
            has_deriv_at_exp,
        ],
    )
    l.auto(by=[intermediate_value_of_nested_intervals(_exponential, lo, hi, x)])


(_ln,), _ln_spec = choose_fun([x], Exists(y, exp(y) == x))
ln = define("analysis.ln", x, If(x > 0, _ln(x), 0))


@Theorem(ForAll(x, x > 0, exp(ln(x)) == x))
def exp_ln(l):
    x = l.fix()
    l.intro()
    l.auto(by=[ln.defn(x), _ln_spec(x), exp_surjective_positive(x)])


@Theorem(ForAll(x, ln(exp(x)) == x))
def ln_exp(l):
    x = l.fix()
    l.have(exp(ln(exp(x))) == exp(x), by=[exp_ln(exp(x)), exp_pos(x)])
    l.auto(by=[exp_strict_mono(ln(exp(x)), x), exp_strict_mono(x, ln(exp(x)))])


ln_one = prove(ln(1) == 0, by=[ln_exp(0), exp_zero])


@Theorem(ForAll([x, y], x > 0, y > 0, ln(x * y) == ln(x) + ln(y)))
def ln_mul(l):
    x, y = l.fixes()
    l.intros()
    l.have(
        exp(ln(x) + ln(y)) == x * y,
        by=[exp_add(ln(x), ln(y)), exp_ln(x), exp_ln(y)],
    )
    l.auto(by=[ln_exp(ln(x) + ln(y))])


pow = define("analysis.pow", [x, y], exp(y * ln(x)))


@Theorem(ForAll([x, y, z], x > 0, pow(x, y + z) == pow(x, y) * pow(x, z)))
def pow_add(l):
    x, y, z = l.fixes()
    l.intro()
    l.auto(
        by=[
            pow.defn(x, y + z),
            pow.defn(x, y),
            pow.defn(x, z),
            exp_add(y * ln(x), z * ln(x)),
        ]
    )
