"""
Big integers as a datatype of limbs, to compute with in `kdrag.contrib.wasm`, whose `Int` is an `i64`.

`Top(n)` is `n`, and `Limb(lo, hi)` is `lo + 2**31 * hi`. The sign is that of the `Top`.
"""

import functools
from typing import Sequence

import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import native_decide
from kdrag.int import induct_strong

B = 2**31
Z = smt.IntSort()

Big = kd.Inductive("Big")
Big.declare("Top", ("top", Z))
Big.declare("Limb", ("lo", Z), ("hi", Big))
Big = Big.create()
Top, Limb = Big.Top, Big.Limb

a, c, n, v = smt.Ints("a c n v")
x, y, z = smt.Consts("x y z", Big)

value = smt.Function("big.value", Big, Z)
value = kd.define("big.value", [x], smt.If(x.is_Top, x.top, x.lo + B * value(x.hi)))

rep = smt.Function("big.rep", Z, Big)
rep = kd.define(
    "big.rep",
    [n],
    smt.If(smt.And(-B <= n, n < B), Top(n), Limb(n % B, rep(n / B))),
    decreases=smt.If(n < 0, -n, n),
)


@kd.Theorem(smt.ForAll([n], value(rep(n)) == n))
def value_rep(l):
    n = l.fix()
    l.induct(n, using=induct_strong)
    m = l.fix()
    l.auto(by=[rep.defn(m), value.defn(rep(m))])


# `Limb`, except that what fits in a `Top` is one
cons = kd.define(
    "big.cons",
    [c, x],
    smt.If(smt.And(x.is_Top, -1 <= x.top, x.top <= 0), Top(c + B * x.top), Limb(c, x)),
)


@kd.Theorem(smt.ForAll([n], rep(n) == cons(n % B, rep(n / B))))
def rep_cons(l):
    n = l.fix()
    l.auto(by=[rep.defn(n), rep.defn(n / B), cons.defn])


# The limb algorithms. Each has a carry `c`, and is specified by `rep`, for all limbs, even bad ones.


def step(s: smt.ArithRef, rest: smt.ExprRef) -> smt.ExprRef:
    """The low limb of `s`, before the `rest`, which should have the carry `s / B`."""
    return cons(s % B, rest)


@kd.Theorem(
    smt.ForAll(
        [n, a, c, v],
        a > 0,
        n == a * c + v,
        0 <= v,
        v < a,
        smt.And(n / a == c, n % a == v),
    )
)
def div_unique(l):
    n, a, c, v = l.fixes()
    l.intros()
    q, r = n / a, n % a
    l.have(smt.And(n == a * q + r, 0 <= r, r < a), by=[])
    l.have(a * (q - c) == v - r, by=[])
    l.have(q == c, by=[])
    l.auto()


inc = smt.Function("big.inc", Big, Z, Big)
inc = kd.define(
    "big.inc",
    [x, c],
    smt.If(x.is_Top, rep(x.top + c), step(x.lo + c, inc(x.hi, (x.lo + c) / B))),
)

addc = smt.Function("big.addc", Big, Big, Z, Big)
_s = x.lo + y.lo + c
addc = kd.define(
    "big.addc",
    [x, y, c],
    smt.If(
        x.is_Top,
        inc(y, x.top + c),
        smt.If(y.is_Top, inc(x, y.top + c), step(_s, addc(x.hi, y.hi, _s / B))),
    ),
)

scale = smt.Function("big.scale", Big, Z, Z, Big)
_s = a * x.lo + c
scale = kd.define(
    "big.scale",
    [x, a, c],
    smt.If(x.is_Top, rep(a * x.top + c), step(_s, scale(x.hi, a, _s / B))),
)

subc = smt.Function("big.subc", Big, Big, Z, Big)
_s = x.lo - y.lo + c
subc = kd.define(
    "big.subc",
    [x, y, c],
    smt.If(
        x.is_Top,
        scale(y, smt.IntVal(-1), x.top + c),
        smt.If(y.is_Top, inc(x, c - y.top), step(_s, subc(x.hi, y.hi, _s / B))),
    ),
)

mulc = smt.Function("big.mulc", Big, Big, Big)
mulc = kd.define(
    "big.mulc",
    [x, y],
    smt.If(
        x.is_Top,
        scale(y, x.top, smt.IntVal(0)),
        addc(scale(y, x.lo, smt.IntVal(0)), cons(0, mulc(x.hi, y)), smt.IntVal(0)),
    ),
)


@kd.Theorem(smt.ForAll([x, c], inc(x, c) == rep(value(x) + c)))
def inc_rep(l):
    x, c = l.fixes()
    l.generalize(c)
    l.induct(x)
    t = l.fix()
    c = l.fix()
    l.auto(by=[inc.defn(Top(t), c), value.defn(Top(t))])
    lo, hi = l.fixes()
    l.intro()
    c = l.fix()
    x, s = Limb(lo, hi), lo + c
    l.have(value(x) == lo + B * value(hi), by=[value.defn(x)])
    l.have(inc(x, c) == step(s, inc(hi, s / B)), by=[inc.defn(x, c)])
    l.auto(by=[rep_cons(value(x) + c)])


@kd.Theorem(smt.ForAll([x, y, c], addc(x, y, c) == rep(value(x) + value(y) + c)))
def addc_rep(l):
    x, y, c = l.fixes()
    l.generalize(y, c)
    l.induct(x)
    t = l.fix()
    y, c = l.fixes()
    l.auto(by=[addc.defn(Top(t), y, c), value.defn(Top(t)), inc_rep(y, t + c)])
    lo, hi = l.fixes()
    l.intro()
    y, c = l.fixes()
    x, s = Limb(lo, hi), lo + y.lo + c
    l.have(value(x) == lo + B * value(hi), by=[value.defn(x)])
    l.cases(y.is_Top, smt.Not(y.is_Top))
    with l.case(y.is_Top):
        l.auto(by=[addc.defn(x, y, c), value.defn(y), inc_rep(x, y.top + c)])
    l.have(value(y) == y.lo + B * value(y.hi), by=[value.defn(y)])
    l.have(addc(x, y, c) == step(s, addc(hi, y.hi, s / B)), by=[addc.defn(x, y, c)])
    l.auto(by=[rep_cons(value(x) + value(y) + c)])


@kd.Theorem(smt.ForAll([x, a, c], scale(x, a, c) == rep(a * value(x) + c)))
def scale_rep(l):
    x, a, c = l.fixes()
    l.generalize(a, c)
    l.induct(x)
    t = l.fix()
    a, c = l.fixes()
    l.auto(by=[scale.defn(Top(t), a, c), value.defn(Top(t))])
    lo, hi = l.fixes()
    l.intro()
    a, c = l.fixes()
    x, s = Limb(lo, hi), a * lo + c
    l.have(value(x) == lo + B * value(hi), by=[value.defn(x)])
    l.have(a * value(x) + c == s + B * (a * value(hi)), by=[])
    l.have(scale(x, a, c) == step(s, scale(hi, a, s / B)), by=[scale.defn(x, a, c)])
    l.auto(by=[rep_cons(a * value(x) + c)])


@kd.Theorem(smt.ForAll([x, y, c], subc(x, y, c) == rep(value(x) - value(y) + c)))
def subc_rep(l):
    x, y, c = l.fixes()
    l.generalize(y, c)
    l.induct(x)
    t = l.fix()
    y, c = l.fixes()
    l.auto(by=[subc.defn(Top(t), y, c), value.defn(Top(t)), scale_rep(y, -1, t + c)])
    lo, hi = l.fixes()
    l.intro()
    y, c = l.fixes()
    x, s = Limb(lo, hi), lo - y.lo + c
    l.have(value(x) == lo + B * value(hi), by=[value.defn(x)])
    l.cases(y.is_Top, smt.Not(y.is_Top))
    with l.case(y.is_Top):
        l.auto(by=[subc.defn(x, y, c), value.defn(y), inc_rep(x, c - y.top)])
    l.have(value(y) == y.lo + B * value(y.hi), by=[value.defn(y)])
    l.have(subc(x, y, c) == step(s, subc(hi, y.hi, s / B)), by=[subc.defn(x, y, c)])
    l.auto(by=[rep_cons(value(x) - value(y) + c)])


# Shifting by a limb, for `mulc`
shift = smt.ForAll([n], cons(0, rep(n)) == rep(B * n)).fun(
    lambda n, goal: goal.by(rep_cons(B * n))
)


@kd.Theorem(smt.ForAll([x, y], mulc(x, y) == rep(value(x) * value(y))))
def mulc_rep(l):
    x, y = l.fixes()
    l.generalize(y)
    l.induct(x)
    t = l.fix()
    y = l.fix()
    l.auto(by=[mulc.defn(Top(t), y), value.defn(Top(t)), scale_rep(y, t, 0)])
    lo, hi = l.fixes()
    l.intro()
    y = l.fix()
    x, w = Limb(lo, hi), value(hi) * value(y)
    l.have(value(x) * value(y) == lo * value(y) + B * w, by=[value.defn(x)])
    l.have(cons(0, mulc(hi, y)) == rep(B * w), by=[shift(w)])
    l.have(scale(y, lo, 0) == rep(lo * value(y)), by=[scale_rep(y, lo, 0)])
    p, q = rep(lo * value(y)), rep(B * w)
    l.have(mulc(x, y) == addc(p, q, 0), by=[mulc.defn(x, y)])
    l.auto(by=[addc_rep(p, q, 0), value_rep(lo * value(y)), value_rep(B * w)])


is_neg = smt.Function("big.is_neg", Big, smt.BoolSort())
is_neg = kd.define("big.is_neg", [x], smt.If(x.is_Top, x.top < 0, is_neg(x.hi)))


@kd.Theorem(smt.ForAll([n], is_neg(rep(n)) == (n < 0)))
def is_neg_rep(l):
    n = l.fix()
    l.induct(n, using=induct_strong)
    m = l.fix()
    l.auto(by=[rep.defn(m), is_neg.defn(rep(m))])


# The operations. Each is defined by what it means, and computed with the limb algorithm.

both = smt.And(x.is_Top, y.is_Top)
norm = kd.define("big.norm", [x], rep(value(x)))
add = kd.define("big.add", [x, y], rep(value(x) + value(y)))
sub = kd.define("big.sub", [x, y], rep(value(x) - value(y)))
neg = kd.define("big.neg", [x], rep(-value(x)))
mul = kd.define("big.mul", [x, y], rep(value(x) * value(y)))
lt = kd.define("big.lt", [x, y], value(x) < value(y))
eq = kd.define("big.eq", [x, y], value(x) == value(y))


def code(f, vs, body, by) -> kd.Proof:
    """Compute `f(*vs)` as `body`."""
    pf = kd.prove(smt.ForAll(vs, f(*vs) == body), by=[f.defn, *by])
    kd.definitions.register_code_definition(kd.kernel.make_unfolding(pf))
    return pf


code(norm, [x], inc(x, 0), [inc_rep])
code(add, [x, y], addc(x, y, 0), [addc_rep])
code(sub, [x, y], subc(x, y, 0), [subc_rep])
code(neg, [x], scale(x, -1, 0), [scale_rep])
code(mul, [x, y], mulc(x, y), [mulc_rep])
code(
    lt,
    [x, y],
    smt.If(both, x.top < y.top, is_neg(sub(x, y))),
    [value.defn, sub.defn, is_neg_rep],
)
code(
    eq,
    [x, y],
    smt.If(both, x.top == y.top, sub(x, y) == Top(0)),
    [value.defn, sub.defn, value_rep, rep.defn(0)],
)


# Division. `divs` is short division by one limb, from the top down. `qr` does the general case by
# doubling the divisor, one bit of the quotient at a time.

QR = kd.Struct("QR", ("q", Big), ("r", Big))
qr = kd.define("big.qr", [x, y], QR(rep(value(x) / value(y)), rep(value(x) % value(y))))
div = kd.define("big.div", [x, y], rep(value(x) / value(y)))
mod = kd.define("big.mod", [x, y], rep(value(x) % value(y)))

QS = kd.Struct("QS", ("q", Big), ("r", Z))
divs = smt.Function("big.divs", Big, Z, QS)
_hi = divs(x.hi, a)
_s = x.lo + B * _hi.r
divs = kd.define(
    "big.divs",
    [x, a],
    smt.If(
        x.is_Top,
        QS(rep(x.top / a), x.top % a),
        QS(addc(Limb(0, _hi.q), rep(_s / a), 0), _s % a),
    ),
)


@kd.Theorem(
    smt.ForAll([x, a], a > 0, divs(x, a) == QS(rep(value(x) / a), value(x) % a))
)
def divs_rep(l):
    x, a = l.fixes()
    l.generalize(a)
    l.induct(x)
    t = l.fix()
    a = l.fix()
    l.auto(by=[divs.defn(Top(t), a), value.defn(Top(t))])
    lo, hi = l.fixes()
    l.intro()
    a = l.fix()
    l.intro()
    x, h = Limb(lo, hi), value(hi)
    s = lo + B * (h % a)
    l.have(divs(hi, a) == QS(rep(h / a), h % a), by=[])
    l.have(value(x) == B * (a * (h / a)) + s, by=[value.defn(x)])
    l.have(s == a * (s / a) + s % a, by=[])
    l.have(value(x) == a * (B * (h / a) + s / a) + s % a, by=[])
    l.have(
        value(x) / a == B * (h / a) + s / a,
        by=[div_unique(value(x), a, B * (h / a) + s / a, s % a)],
    )
    l.have(
        value(x) % a == s % a, by=[div_unique(value(x), a, B * (h / a) + s / a, s % a)]
    )
    shifted, low = Limb(0, rep(h / a)), rep(s / a)
    l.have(value(shifted) == B * (h / a), by=[value.defn(shifted), value_rep(h / a)])
    l.have(divs(x, a) == QS(addc(shifted, low, 0), s % a), by=[divs.defn(x, a)])
    l.auto(by=[addc_rep(shifted, low, 0), value_rep(s / a)])


# The integer facts behind each case of `qr`


@kd.Theorem(smt.ForAll([n, a], a < 0, smt.And(n / a == -(n / -a), n % a == n % -a)))
def div_neg(l):
    n, a = l.fixes()
    l.intro()
    l.auto()


@kd.Theorem(
    smt.ForAll(
        [n, a],
        a > 0,
        smt.And(n / a == -1 - (-n - 1) / a, n % a == a - 1 - (-n - 1) % a),
    )
)
def neg_div(l):
    n, a = l.fixes()
    l.intro()
    q, r = (-n - 1) / a, (-n - 1) % a
    l.have(smt.And(-n - 1 == a * q + r, 0 <= r, r < a), by=[])
    l.have(n == a * (-1 - q) + (a - 1 - r), by=[])
    l.auto(by=[div_unique(n, a, -1 - q, a - 1 - r)])


_q, _r = n / (a + a), n % (a + a)


@kd.Theorem(
    smt.ForAll(
        [n, a],
        a > 0,
        smt.And(
            n / a == smt.If(_r < a, _q + _q, _q + _q + 1),
            n % a == smt.If(_r < a, _r, _r - a),
        ),
    )
)
def div_double(l):
    n, a = l.fixes()
    l.intro()
    q, r = n / (a + a), n % (a + a)
    l.have(smt.And(n == (a + a) * q + r, 0 <= r, r < a + a), by=[])
    l.have(n == a * (q + q) + r, by=[])
    l.have(n == a * (q + q + 1) + (r - a), by=[])
    l.auto(by=[div_unique(n, a, q + q, r), div_unique(n, a, q + q + 1, r - a)])


_two = qr(x, add(y, y))
_flip = qr(sub(neg(x), Top(1)), y)  # -x - 1
_qr_body = smt.If(
    eq(y, Top(0)),
    QR(rep(value(x) / 0), rep(value(x) % 0)),  # traps
    smt.If(
        is_neg(norm(y)),
        QR(neg(qr(x, neg(y)).q), qr(x, neg(y)).r),
        smt.If(
            is_neg(norm(x)),
            QR(sub(Top(-1), _flip.q), sub(sub(y, Top(1)), _flip.r)),
            smt.If(
                y.is_Top,
                QR(divs(x, y.top).q, rep(divs(x, y.top).r)),
                smt.If(
                    lt(x, y),
                    QR(Top(0), norm(x)),
                    smt.If(
                        lt(_two.r, y),
                        QR(add(_two.q, _two.q), norm(_two.r)),
                        QR(add(add(_two.q, _two.q), Top(1)), sub(_two.r, y)),
                    ),
                ),
            ),
        ),
    ),
)


@kd.Theorem(smt.ForAll([x, y], qr(x, y) == _qr_body))
def qr_code(l):
    x, y = l.fixes()
    l.unfold(qr, add, sub, neg, lt, eq, norm)
    l.simp()
    m, n = value(x), value(y)
    l.have(
        smt.And(value(Top(0)) == 0, value(Top(1)) == 1, value(Top(-1)) == -1),
        by=[value.defn],
    )
    l.have(rep(0) == Top(0), by=[rep.defn(0)])
    l.have(smt.Implies(y.is_Top, n == y.top), by=[value.defn(y)])
    l.auto(
        by=[value_rep, is_neg_rep, divs_rep(x, y.top)]
        + [div_neg(m, n), neg_div(m, n), div_double(m, n)]
    )


kd.definitions.register_code_definition(kd.kernel.make_unfolding(qr_code))
code(div, [x, y], qr(x, y).q, [qr.defn])
code(mod, [x, y], qr(x, y).r, [qr.defn])


# Lifting functions on `Int`


def literal(n: int) -> smt.DatatypeRef:
    """
    `rep(n)`, computed. The compiler recurses into it, so a literal with a few hundred limbs is too
    deep for Python. Computed values can be larger.

    >>> literal(2**40)
    Limb(0, Top(512))
    """
    return Top(n) if -B <= n < B else Limb(n % B, literal(n // B))


def literal_eq(n: int) -> kd.Proof:
    """
    >>> literal_eq(2**40)
    |= big.value(Limb(0, Top(512))) == 1099511627776
    """
    if -B <= n < B:
        return value.defn(Top(n))
    t = literal(n)
    return kd.prove(value(t) == n, by=[value.defn(t), literal_eq(n // B)])


_lifted: dict[smt.FuncDeclRef, smt.FuncDeclRef] = {}
_BINARY = {z3.Z3_OP_ADD: add, z3.Z3_OP_SUB: sub, z3.Z3_OP_MUL: mul}
_BINARY |= {z3.Z3_OP_IDIV: div, z3.Z3_OP_MOD: mod}


class _Lift:
    """Translate terms, collecting ground facts that say that the translation has the same value."""

    def __init__(self, vs: Sequence[smt.ExprRef], ws: Sequence[smt.ExprRef]):
        self.subst = list(zip(vs, ws))
        self.facts: list[kd.Proof] = []
        self.memo: dict[smt.ExprRef, smt.ExprRef] = {}

    def apply(self, f: smt.FuncDeclRef, *args: smt.ExprRef) -> smt.ExprRef:
        """`f(*args)` with its definition. If that is `rep(e)`, also that its value is `e`."""
        self.facts.append(f.defn(*args))
        rhs = self.facts[-1].thm.arg(1)
        if smt.is_app(rhs) and rhs.decl() == rep:
            self.facts.append(value_rep(rhs.arg(0)))
        return f(*args)

    def __call__(self, t: smt.ExprRef) -> smt.ExprRef:
        if t not in self.memo:
            self.memo[t] = self.term(t)
        return self.memo[t]

    def term(self, t: smt.ExprRef) -> smt.ExprRef:
        for v, w in self.subst:
            if t.eq(v):
                return w
        if isinstance(t, smt.IntNumRef):
            self.facts.append(literal_eq(t.as_long()))
            return literal(t.as_long())
        assert smt.is_app(t), t
        kind, args = t.decl().kind(), [self(arg) for arg in t.children()]
        if kind in _BINARY:
            return functools.reduce(lambda a, b: self.apply(_BINARY[kind], a, b), args)
        if kind == z3.Z3_OP_UMINUS:
            return self.apply(neg, *args)
        if args and t.arg(0).sort() == Z:
            if kind == z3.Z3_OP_EQ:
                return self.apply(eq, *args)
            if kind in (z3.Z3_OP_LT, z3.Z3_OP_GT):
                return self.apply(lt, *(args if kind == z3.Z3_OP_LT else args[::-1]))
            if kind in (z3.Z3_OP_LE, z3.Z3_OP_GE):
                return smt.Not(
                    self.apply(lt, *(args if kind == z3.Z3_OP_GE else args[::-1]))
                )
        if kind == z3.Z3_OP_UNINTERPRETED:
            return self.apply(lift(t.decl()), *args)
        if kind == z3.Z3_OP_ITE:
            return smt.If(*args)
        if any(u.sort() == Z for u in [t, *t.children()]):
            raise NotImplementedError(f"cannot lift {t}")
        return t.decl()(*args)

    def result(self, t: smt.ExprRef) -> smt.ExprRef:
        """Like calling, but the result is `rep` of the value, even if a variable is not."""
        if t.sort() != Z:
            return self(t)
        if t.decl().kind() == z3.Z3_OP_ITE:
            return smt.If(self(t.arg(0)), self.result(t.arg(1)), self.result(t.arg(2)))
        if any(t.eq(v) for v, _ in self.subst):
            return self.apply(norm, self(t))
        if isinstance(t, smt.IntNumRef):
            self.facts.append(rep_literal(t.as_long()))
        return self(t)


def rep_literal(n: int) -> kd.Proof:
    """
    >>> rep_literal(2**40)
    |= big.rep(1099511627776) == Limb(0, Top(512))
    """
    by = [] if -B <= n < B else [rep_literal(n // B)]
    return kd.prove(rep(n) == literal(n), by=[rep.defn(n), *by])


def lift(f: smt.FuncDeclRef) -> smt.FuncDeclRef:
    """
    `f` with `Big` in place of `Int`. It is defined with `f`, and computed by the code of `f`, lifted.

    That code is proved with one unfolding of `f`, also if `f` is recursive: the calls in it are to
    `lift(f)`, which means `f`. So it takes no induction, and nothing about termination.

    >>> n, acc = smt.Ints("n acc")
    >>> fact = smt.Function("big_fact", Z, Z, Z)
    >>> fact = kd.define("big_fact", [n, acc], smt.If(n <= 0, acc, fact(n - 1, n * acc)))
    >>> lift(fact).defn
    |= ForAll([n, acc],
           big.big_fact(n, acc) ==
           big.rep(big_fact(big.value(n), big.value(acc))))
    """
    if f in _lifted:
        return _lifted[f]
    source = kd.definitions.code_definition(f)
    if source is None:
        raise ValueError(f"{f} has no definition")
    ws = [
        smt.Const(v.decl().name().split("!")[0], Big if v.sort() == Z else v.sort())
        for v in source.args
    ]
    meaning = f(*[value(w) if v.sort() == Z else w for v, w in zip(source.args, ws)])
    big = kd.define("big." + f.name(), ws, rep(meaning) if f.range() == Z else meaning)
    _lifted[f] = big
    body = _Lift(source.args, ws).result(source.body)

    l = kd.Lemma(smt.ForAll(ws, big(*ws) == body))
    vs = l.fixes()
    lifter = _Lift(source.args, vs)
    lifter.result(source.body)
    old = [value(v) if v.sort() == Big else v for v in vs]
    l.auto(by=[big.defn(*vs), source.ax(*old), *lifter.facts])
    kd.definitions.register_code_definition(kd.kernel.make_unfolding(l.qed()))
    return big


def bigint_decide(goal: smt.BoolRef) -> kd.Proof:
    """
    `native_decide`, with big integers.

    >>> bigint_decide(smt.IntVal(2**70) * 2**70 == 2**140).thm
    1180591620717411303424*1180591620717411303424 ==
    1393796574908163946345982392040522594123776
    """
    lifter = _Lift([], [])
    big = lifter(goal)
    assert isinstance(big, smt.BoolRef)
    return kd.prove(goal, by=[native_decide(big), *lifter.facts])
