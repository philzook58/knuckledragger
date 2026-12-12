"""Global differentiability and the selected pointwise derivative."""

from kdrag import Theorem, define
import kdrag.real as real
from kdrag.smt import Consts, Exists, ForAll, Lambda, Reals
from kdrag.tactics import choose_fun

from .deriv import (
    cont_at_of_has_deriv_at,
    has_deriv_at,
    has_deriv_at_add,
    has_deriv_at_const,
    has_deriv_at_id,
    has_deriv_at_mul,
    has_deriv_at_unique,
)
from .exp import exp, has_deriv_at_exp
from .trig import cos, has_deriv_at_cos, has_deriv_at_sin, sin

f, g, df = Consts("f g df", real.RFun)
x, a, c = Reals("x a c")

is_diff = define("analysis.is_diff", f, ForAll(x, Exists(a, has_deriv_at(f, a, x))))
(_deriv_at,), _deriv_at_spec = choose_fun([f, x], Exists(a, has_deriv_at(f, a, x)))
deriv = define("analysis.deriv", f, Lambda(x, _deriv_at(f, x)))


@Theorem(ForAll([f, x, a], has_deriv_at(f, a, x), deriv(f)[x] == a))
def deriv_at_eq(l):
    f, x, a = l.fixes()
    l.intro()
    l.have(Exists(c, has_deriv_at(f, c, x)))
    l.exists(a)
    l.auto(by=[])
    l.auto(
        by=[
            _deriv_at_spec(f, x),
            deriv.defn(f),
            has_deriv_at_unique(f, x, a, _deriv_at(f, x)),
        ]
    )


@Theorem(ForAll([f, df], ForAll(x, has_deriv_at(f, df[x], x)), deriv(f) == df))
def deriv_eq(l):
    f, df = l.fixes()
    hf = l.intro()
    l.ext()
    x = l.fix()
    l.specialize(hf, x)
    l.auto(by=[deriv_at_eq(f, x, df[x])])


@Theorem(ForAll([f, x], is_diff(f), has_deriv_at(f, deriv(f)[x], x)))
def has_deriv_at_of_is_diff(l):
    f, x = l.fixes()
    l.unfold(is_diff)
    hf = l.intro()
    l.specialize(hf, x)
    l.auto(by=[_deriv_at_spec(f, x), deriv.defn(f)])


@Theorem(ForAll(f, is_diff(f), real.is_cont(f)))
def diff_cont(l):
    f = l.fix()
    l.intro()
    l.unfold(real.is_cont)
    x = l.fix()
    l.auto(
        by=[cont_at_of_has_deriv_at(f, x, deriv(f)[x]), has_deriv_at_of_is_diff(f, x)]
    )


@Theorem(is_diff(Lambda(x, sin(x))))
def sin_diff(l):
    l.unfold(is_diff)
    x = l.fix()
    l.exists(cos(x))
    l.auto(by=[has_deriv_at_sin(x)])


@Theorem(ForAll(c, deriv(Lambda(x, c)) == Lambda(x, real.RealVal(0))))
def deriv_const(l):
    c = l.fix()
    l.auto(by=[deriv_eq(Lambda(x, c), Lambda(x, real.RealVal(0))), has_deriv_at_const])


@Theorem(deriv(Lambda(x, x)) == Lambda(x, real.RealVal(1)))
def deriv_ident(l):
    l.auto(by=[deriv_eq(Lambda(x, x), Lambda(x, real.RealVal(1))), has_deriv_at_id])


@Theorem(deriv(Lambda(x, sin(x))) == Lambda(x, cos(x)))
def deriv_sin(l):
    l.auto(by=[deriv_eq(Lambda(x, sin(x)), Lambda(x, cos(x))), has_deriv_at_sin])


@Theorem(deriv(Lambda(x, cos(x))) == Lambda(x, -sin(x)))
def deriv_cos(l):
    l.auto(by=[deriv_eq(Lambda(x, cos(x)), Lambda(x, -sin(x))), has_deriv_at_cos])


@Theorem(deriv(Lambda(x, exp(x))) == Lambda(x, exp(x)))
def deriv_exp(l):
    l.auto(by=[deriv_eq(Lambda(x, exp(x)), Lambda(x, exp(x))), has_deriv_at_exp])


@Theorem(ForAll([f, g], is_diff(f), is_diff(g), deriv(f + g) == deriv(f) + deriv(g)))
def deriv_add(l):
    f, g = l.fixes()
    l.intros()
    l.ext()
    x = l.fix()
    a, b = deriv(f)[x], deriv(g)[x]
    l.auto(
        by=[
            has_deriv_at_of_is_diff(f, x),
            has_deriv_at_of_is_diff(g, x),
            has_deriv_at_add(f, g, x, a, b),
            deriv_at_eq(f + g, x, a + b),
        ]
    )


@Theorem(
    ForAll([f, g], is_diff(f), is_diff(g), deriv(f * g) == deriv(f) * g + f * deriv(g))
)
def deriv_mul(l):
    f, g = l.fixes()
    l.intros()
    l.ext()
    x = l.fix()
    a, b = deriv(f)[x], deriv(g)[x]
    l.auto(
        by=[
            has_deriv_at_of_is_diff(f, x),
            has_deriv_at_of_is_diff(g, x),
            has_deriv_at_mul(f, g, x, a, b),
            deriv_at_eq(f * g, x, a * g[x] + f[x] * b),
        ]
    )
