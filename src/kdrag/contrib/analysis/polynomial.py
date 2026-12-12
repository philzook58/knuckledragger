"""Real functions represented by a finite polynomial expression."""

from kdrag import Theorem, define
import kdrag.real as real
from kdrag.smt import Const, Consts, Exists, ForAll, Lambda, Reals

from .weierstrass import (
    Polynomial,
    eval_polynomial,
    eval_polynomial_add,
    eval_polynomial_constant,
    eval_polynomial_mul,
    eval_polynomial_variable,
)

f, g = Consts("f g", real.RFun)
p = Const("p", Polynomial)
c, x = Reals("c x")

poly = define("analysis.poly", f, Exists(p, ForAll(x, f[x] == eval_polynomial(p, x))))


@Theorem(ForAll(c, poly(Lambda(x, c))))
def poly_const(l):
    c = l.fix()
    l.unfold(poly)
    l.exists(Polynomial.constant(c))
    x = l.fix()
    l.auto(by=[eval_polynomial_constant(c, x)])


@Theorem(poly(Lambda(x, x)))
def poly_ident(l):
    l.unfold(poly)
    l.exists(Polynomial.variable)
    x = l.fix()
    l.auto(by=[eval_polynomial_variable(x)])


@Theorem(ForAll([f, g], poly(f), poly(g), poly(f + g)))
def poly_add(l):
    f, g = l.fixes()
    l.unfold(poly)
    hf, hg = l.intros()
    p, hp = l.obtain(hf)
    q, hq = l.obtain(hg)
    l.exists(Polynomial.add(p, q))
    x = l.fix()
    l.specialize(hp, x)
    l.specialize(hq, x)
    l.auto(by=[eval_polynomial_add(p, q, x)])


@Theorem(ForAll([f, g], poly(f), poly(g), poly(f * g)))
def poly_mul(l):
    f, g = l.fixes()
    l.unfold(poly)
    hf, hg = l.intros()
    p, hp = l.obtain(hf)
    q, hq = l.obtain(hg)
    l.exists(Polynomial.mul(p, q))
    x = l.fix()
    l.specialize(hp, x)
    l.specialize(hq, x)
    l.auto(by=[eval_polynomial_mul(p, q, x)])
