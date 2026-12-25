"""
Fractions behave like the reals they stand for.

`to_real_add` and so on say that the operators are those of the reals, and `to_real_inj` that reduced fractions are
equal if their `to_real` are. `facts(goal)` instantiates them at everything in the goal, which leaves real arithmetic.

>>> x, y, z = smt.Consts("x y z", Q)
>>> @Theorem(ForAll([x, y, z], reduced(x), reduced(y), reduced(z), x * (y + z) == x * y + x * z))
... def mul_add(l):
...     l.fixes()
...     l.auto(by=facts(l.goal))
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag import Theorem, prove
from kdrag.contrib.fraction import (
    Q,
    add,
    div,
    frac,
    gcd,
    le,
    lowest,
    lt,
    mul,
    neg,
    reduced,
    sub,
    to_real,
)
from kdrag.int import dvd, induct_nat_strong
from kdrag.smt import And, ForAll, If, Ints, ToReal

a, b, g, k, n, d, p, q, r = Ints("a b g k n d p q r")
x, y = smt.Consts("x y", Q)
_one = smt.IntVal(1)


# The greatest common divisor

# Used at exact terms, since products of variables next to `/` and `%` make z3 time out
_mul_ediv_cancel_left = prove(ForAll([g, p], g > 0, (g * p) / g == p))
_emod_unique = prove(
    ForAll([a, b, q, r], b > 0, r >= 0, r < b, a == q * b + r, a % b == r)
)
_dvd_zero = prove(ForAll(g, dvd(g, 0)), by=[dvd.defn])


@Theorem(ForAll(a, dvd(If(a >= 0, a, -a), a)))
def _abs_dvd(l):
    a = l.fix()
    l.unfold(dvd)
    l.exists(If(a >= 0, 1, -1))
    l.auto()


@Theorem(ForAll([g, a, b], b > 0, dvd(g, b), dvd(g, a % b), dvd(g, a)))
def _dvd_of_dvd_mod(l):
    g, a, b = l.fixes()
    l.unfold(dvd)
    l.intro()
    p, _ = l.obtain(l.intro())
    q, _ = l.obtain(l.intro())
    l.have(a == (a / b) * b + a % b, by=[])
    l.exists((a / b) * p + q)
    l.auto()


@Theorem(
    ForAll(
        b,
        b >= 0,
        ForAll(a, And(dvd(gcd(a, b), a), dvd(gcd(a, b), b), gcd(a, b) >= 0)),
    )
)
def gcd_dvd(l):
    b = l.fix()
    l.intro()
    l.induct(b, using=induct_nat_strong)
    b = l.fix()
    l.intros()
    a = l.fix()
    l.rw(gcd.defn(a, b))
    l.cases(b == 0)
    l.auto(by=[_abs_dvd(a), _dvd_zero])
    # The induction hypothesis is about `gcd(b, a % b)`
    l.auto(by=[_dvd_of_dvd_mod(gcd(b, a % b), a, b)])


@Theorem(ForAll([k, a, b], k > 0, b > 0, (k * a) % (k * b) == k * (a % b)))
def _mul_mod_mul(l):
    k, a, b = l.fixes()
    l.intros()
    r = a % b
    l.have(And(k * r >= 0, k * r < k * b), by=[])
    l.have(k * a == (a / b) * (k * b) + k * r, by=[])
    l.auto(by=[_emod_unique(k * a, k * b, a / b, k * r)])


@Theorem(ForAll([k, b], k > 0, b >= 0, ForAll(a, gcd(k * a, k * b) == k * gcd(a, b))))
def _gcd_mul_left(l):
    k, b = l.fixes()
    l.intros()
    l.induct(b, using=induct_nat_strong)
    b = l.fix()
    l.intros()
    a = l.fix()
    l.rw(gcd.defn(a, b))
    l.rw(gcd.defn(k * a, k * b))
    l.cases(b == 0)
    l.auto()
    l.auto(by=[_mul_mod_mul(k, a, b)])


# With all variables outside, so that it can be used at given terms
@Theorem(ForAll([k, a, b], k > 0, b >= 0, gcd(k * a, k * b) == k * gcd(a, b)))
def gcd_mul_left(l):
    k, a, b = l.fixes()
    h1, h2 = l.intros()
    l.specialize(_gcd_mul_left, k, b, h1, h2, a)
    l.auto()


# Lowest terms


@Theorem(ForAll([g, n], g > 0, dvd(g, n), n == g * (n / g)))
def _mul_ediv_of_dvd(l):
    g, n = l.fixes()
    l.unfold(dvd)
    l.intro()
    p, _ = l.obtain(l.intro())
    l.auto(by=[_mul_ediv_cancel_left(g, p)])


@Theorem(
    ForAll(
        [n, d],
        d > 0,
        And(
            n == gcd(n, d) * lowest(n, d).numerator,
            d == gcd(n, d) * lowest(n, d).denominator,
            lowest(n, d).denominator > 0,
            gcd(n, d) > 0,
        ),
    )
)
def lowest_spec(l):
    n, d = l.fixes()
    l.intro()
    g = gcd(n, d)
    l.have(And(dvd(g, n), dvd(g, d), g >= 0), by=[gcd_dvd(d)])
    l.have(g > 0, by=[dvd.defn(g, d)])
    l.have(And(n == g * (n / g), d == g * (d / g)), by=[_mul_ediv_of_dvd])
    l.have(d / g > 0, by=[])
    l.auto(by=[lowest.defn(n, d)])


@Theorem(ForAll([n, d], d > 0, reduced(lowest(n, d))))
def reduced_lowest(l):
    n, d = l.fixes()
    l.intro()
    g, x = gcd(n, d), lowest(n, d)
    p, q = x.numerator, x.denominator
    l.have(lowest_spec(n, d).thm.arg(1), by=[lowest_spec(n, d)])
    l.have(g == g * gcd(p, q), by=[gcd_mul_left(g, p, q)])
    l.have(gcd(p, q) == 1, by=[])
    l.auto(by=[reduced.defn(x)])


@Theorem(ForAll([k, n, d], k > 0, d > 0, lowest(k * n, k * d) == lowest(n, d)))
def lowest_mul_left(l):
    k, n, d = l.fixes()
    l.intros()
    g, x = k * gcd(n, d), lowest(n, d)
    p, q = x.numerator, x.denominator
    l.have(lowest_spec(n, d).thm.arg(1), by=[lowest_spec(n, d)])
    l.have(gcd(k * n, k * d) == g, by=[gcd_mul_left(k, n, d)])
    l.have(And(g > 0, k * n == g * p, k * d == g * q), by=[])
    cancel = [_mul_ediv_cancel_left(g, p), _mul_ediv_cancel_left(g, q)]
    l.have(And((k * n) / g == p, (k * d) / g == q), by=cancel)
    l.auto(by=[lowest.defn(k * n, k * d)])


@Theorem(ForAll([n, d], d > 0, to_real(lowest(n, d)) == ToReal(n) / ToReal(d)))
def to_real_lowest(l):
    n, d = l.fixes()
    l.intro()
    x = lowest(n, d)
    l.have(lowest_spec(n, d).thm.arg(1), by=[lowest_spec(n, d)])
    G, P, D = ToReal(gcd(n, d)), ToReal(x.numerator), ToReal(x.denominator)
    l.have(And(ToReal(n) == G * P, ToReal(d) == G * D, G > 0, D > 0), by=[])
    l.have(to_real(x) == P / D, by=[to_real.defn(x)])
    l.auto()


@Theorem(ForAll([x, y], reduced(x), reduced(y), to_real(x) == to_real(y), x == y))
def to_real_inj(l):
    x, y = l.fixes()
    _, _, h = l.intros()
    l.have(
        And(
            x.denominator > 0,
            y.denominator > 0,
            x == lowest(x.numerator, x.denominator),
            y == lowest(y.numerator, y.denominator),
        ),
        by=[reduced.defn(x), reduced.defn(y)]
        + [lowest.defn(z.numerator, z.denominator) for z in (x, y)],
    )
    # Over a common denominator the numerators are equal too
    l.unfold(to_real, at=h)
    l.have(
        ToReal(x.numerator) * ToReal(y.denominator)
        == ToReal(y.numerator) * ToReal(x.denominator),
        by=[],
    )
    l.have(x.numerator * y.denominator == y.numerator * x.denominator, by=[])
    l.have(x.denominator * y.denominator == y.denominator * x.denominator, by=[])
    l.auto(
        by=[
            lowest_mul_left(y.denominator, x.numerator, x.denominator),
            lowest_mul_left(x.denominator, y.numerator, y.denominator),
        ]
    )


# The operators

reduced_frac = prove(
    ForAll([n, d], d != 0, reduced(frac(n, d))), by=[frac.defn, reduced_lowest]
)


@Theorem(ForAll([n, d], d != 0, to_real(frac(n, d)) == ToReal(n) / ToReal(d)))
def to_real_frac(l):
    n, d = l.fixes()
    l.intro()
    l.auto(by=[frac.defn(n, d), to_real_lowest(n, d), to_real_lowest(-n, -d)])


@Theorem(ForAll(n, And(reduced(Q(n, 1)), to_real(Q(n, 1)) == ToReal(n))))
def to_real_int(l):
    n = l.fix()
    l.have(gcd(n, 1) == 1, by=[gcd.defn(n, 1), gcd.defn(1, n % 1)])
    l.auto(by=[reduced.defn(Q(n, 1)), to_real.defn(Q(n, 1))])


def _arith(f: smt.FuncDeclRef, value, *hyps) -> kd.Proof:
    """`f(x, y)` is the reduced fraction for `value`, if `x` and `y` are reduced."""
    vs = [x, y][: f.arity()]
    conc = And(reduced(f(*vs)), to_real(f(*vs)) == value(*map(to_real, vs)))

    @Theorem(ForAll(vs, *map(reduced, vs), *hyps, conc))
    def pf(l):
        vs = l.fixes()
        l.intros()
        positive = And(*[v.denominator > 0 for v in vs])
        l.have(positive, by=[reduced.defn(v) for v in vs])
        n, d = f.defn(*vs).thm.arg(1).children()
        l.rw(f.defn(*vs))
        l.unfold(to_real)
        l.have(d != 0, by=[to_real.defn(v) for v in vs])
        l.have(reduced(frac(n, d)), by=[reduced_frac(n, d)])
        l.auto(by=[to_real_frac(n, d), to_real.defn(frac(n, d))])

    return pf


to_real_add = _arith(add, lambda x, y: x + y)
to_real_sub = _arith(sub, lambda x, y: x - y)
to_real_mul = _arith(mul, lambda x, y: x * y)
to_real_div = _arith(div, lambda x, y: x / y, to_real(y) != 0)
to_real_neg = _arith(neg, lambda x: -x)


def _order(f: smt.FuncDeclRef, value) -> kd.Proof:
    """`f` compares fractions as `value` does the reals."""
    conc = smt.Eq(f(x, y), value(to_real(x), to_real(y)))

    @Theorem(ForAll([x, y], reduced(x), reduced(y), conc))
    def pf(l):
        x, y = l.fixes()
        l.intros()
        positive = And(x.denominator > 0, y.denominator > 0)
        l.have(positive, by=[reduced.defn(x), reduced.defn(y)])
        l.auto(by=[f.defn(x, y), to_real.defn(x), to_real.defn(y)])

    return pf


to_real_lt = _order(lt, lambda x, y: x < y)
to_real_le = _order(le, lambda x, y: x <= y)

_OPERATORS = {
    add: to_real_add,
    sub: to_real_sub,
    mul: to_real_mul,
    div: to_real_div,
    neg: to_real_neg,
    lt: to_real_lt,
    le: to_real_le,
}


def facts(*es: smt.ExprRef | kd.Proof) -> list[kd.Proof]:
    """
    The lemmas at the operators, ints and equations in `es`, which must not be under a binder. With these a
    goal about fractions is one about reals. z3 may time out if it has to find the instances itself.

    >>> x, y = smt.Consts("x y", Q)
    >>> facts(x + y)
    [|= Implies(Fraction.reduced(x), ...)]
    """
    out: dict[smt.BoolRef, kd.Proof] = {}
    for e in es:
        for t in kd.utils.subterms(e.thm if isinstance(e, kd.Proof) else e):
            pf = None
            is_equation = smt.is_eq(t) or smt.is_distinct(t)
            if is_equation and t.arg(0).sort() == Q:
                pf = to_real_inj(t.arg(0), t.arg(1))
            elif smt.is_app(t) and t.decl() in _OPERATORS:
                pf = _OPERATORS[t.decl()](*t.children())
            elif smt.is_app(t) and t.decl() == Q.constructor(0) and t.arg(1).eq(_one):
                pf = to_real_int(t.arg(0))
            if pf is not None:
                out[pf.thm] = pf
    return list(out.values())
