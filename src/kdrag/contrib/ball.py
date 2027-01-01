"""
Ball arithmetic, to compute with real numbers in `kdrag.contrib.wasm`.

`Ball(mid, rad, exp)` holds the reals within `rad` of `mid`, in units of `2**(31 * exp)`. After Arb,
`mid` is a big integer and `rad` a machine integer: https://arxiv.org/abs/1611.02831. When `rad`
outgrows a limb, `mid` drops one, so the precision of a ball follows from its error.
Exact balls, with `rad == 0`, are never rounded: their products get longer and longer.

>>> third = rat(1, 3, 2)
>>> native_decide(lt(mul(third, third), rat(1, 8, 2))).reason[0]
'native_decide'

`lt` is true only if it is certain. `lt_of_mem` turns that into a fact about reals.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib import bigint as big
from kdrag.contrib.bigint import B, Big, Top, value
from kdrag.contrib.wasm import native_decide  # noqa: F401 for the doctest
from kdrag.int import induct_nat

Z = smt.IntSort()
Ball = kd.Struct("Ball", ("mid", Big), ("rad", Z), ("exp", Z))
Mag = kd.Struct("ball.Mag", ("top", Z), ("limbs", Z))

b, c = smt.Consts("b c", Ball)
m, m1 = smt.Consts("m m1", Big)
d, e, j, n, p, q, t = smt.Ints("d e j n p q t")
x, y, u, v, w = smt.Reals("x y u v w")
r = smt.ToReal


def abs_le(x: smt.ArithRef, y: smt.ArithRef | int) -> smt.BoolRef:
    return smt.And(-y <= x, x <= y)


# Powers of the base

pw = smt.Function("ball.pw", Z, smt.RealSort())
pw = kd.define(
    "ball.pw",
    [e],
    smt.If(e == 0, 1, smt.If(e > 0, B * pw(e - 1), pw(e + 1) / B)),
    decreases=smt.If(e < 0, -e, e),
)

pw_succ = smt.ForAll(e, pw(e + 1) == B * pw(e)).fun(
    lambda e, goal: goal.by(pw.defn(e), pw.defn(e + 1))
)


@kd.Theorem(smt.ForAll(n, n >= 0, smt.And(pw(n) >= 1, pw(-n) > 0)))
def pw_nat(l):
    n = l.fix()
    l.intro()
    l.induct(n, using=induct_nat)
    l.auto(by=[pw.defn(0)])
    n = l.fix()
    l.auto(by=[pw_succ(n), pw_succ(-n - 1)])


pw_pos = smt.ForAll(e, pw(e) > 0).fun(lambda e, goal: goal.by(pw_nat(e), pw_nat(-e)))


@kd.Theorem(smt.ForAll([n, e], n >= 0, pw(e + n) == pw(e) * pw(n)))
def pw_add_nat(l):
    n, e = l.fixes()
    l.intro()
    l.induct(n, using=induct_nat)
    l.auto(by=[pw.defn(0)])
    n = l.fix()
    l.auto(by=[pw_succ(n), pw_succ(e + n)])


@kd.Theorem(smt.ForAll([d, e], pw(d + e) == pw(d) * pw(e)))
def pw_add(l):
    d, e = l.fixes()
    l.cases(e >= 0)
    l.auto(by=[pw_add_nat(e, d)])
    # pw(-e) is the inverse of pw(e)
    l.have(1 == pw(e) * pw(-e), by=[pw_add_nat(-e, e), pw.defn(0)])
    l.have(pw(d) == pw(d + e) * pw(-e), by=[pw_add_nat(-e, d + e)])
    l.auto()


# Limbs of the midpoint. Limbs may be out of range: that is slower, not wrong.


def good(m: smt.DatatypeRef) -> smt.BoolRef:
    """The lowest limb is in range."""
    return smt.And(0 <= m.lo, m.lo < B)


drop = smt.Function("ball.drop", Big, Z, Big)  # m / B**d, rounded down
drop = kd.define(
    "ball.drop",
    [m, d],
    smt.If(
        smt.Or(d <= 0, m == Top(0), m == Top(-1)),
        m,
        smt.If(
            m.is_Top,
            drop(Top(m.top / B), d - 1),
            smt.If(good(m), drop(m.hi, d - 1), drop(big.rep(value(m) / B), d - 1)),
        ),
    ),
    decreases=d,
)
raised = smt.Function("ball.raised", Big, Z, Big)  # m * B**d
raised = kd.define(
    "ball.raised",
    [m, d],
    smt.If(d <= 0, m, raised(big.cons(0, m), d - 1)),
    decreases=d,
)
mag = smt.Function("ball.mag", Big, Mag)  # abs(m) <= top * B**limbs
_hi = mag(m.hi)
# A nonnegative top is rounded up, if there are limbs below it
_round = smt.If(smt.And(m.hi.is_Top, m.hi.top >= 0), 1, 0)
mag = kd.define(
    "ball.mag",
    [m],
    smt.If(
        m.is_Top,
        Mag(smt.Abs(m.top), 0),
        # _hi comes first, outside of an If, or it would be computed twice
        Mag(_hi.top + _round + smt.If(good(m), 0, smt.Abs(m.lo)), _hi.limbs + 1),
    ),
)


@kd.Theorem(
    smt.ForAll(
        d,
        d >= 0,
        smt.ForAll(
            m,
            smt.And(
                r(value(drop(m, d))) * pw(d) <= r(value(m)),
                r(value(m)) <= (r(value(drop(m, d))) + 1) * pw(d) - 1,
            ),
        ),
    )
)
def drop_spec(l):
    d = l.fix()
    l.intro()
    l.induct(d, using=induct_nat)
    m = l.fix()
    l.auto(by=[drop.defn(m, 0), pw.defn(0)])
    d = l.fix()
    l.intros()
    m = l.fix()
    # one limb is dropped first, then d of them
    m1 = smt.If(m.is_Top, Top(m.top / B), smt.If(good(m), m.hi, big.rep(value(m) / B)))
    l.have(
        value(m1) == value(m) / B,
        by=[value.defn(m), value.defn(Top(m.top / B)), big.value_rep(value(m) / B)],
    )
    small = smt.Or(m == Top(0), m == Top(-1))
    l.cases(small, smt.Not(small))
    l.auto(by=[drop.defn(m, d + 1), value.defn(m), pw_nat(d + 1)])
    l.have(drop(m, d + 1) == drop(m1, d), by=[drop.defn(m, d + 1)])
    l.auto(by=[pw_succ(d)])


@kd.Theorem(
    smt.ForAll(
        [m, d],
        d >= 0,
        smt.And(
            r(value(drop(m, d))) * pw(d) <= r(value(m)),
            r(value(m))
            <= r(value(drop(m, d))) * pw(d) + r(smt.If(d == 0, 0, 1)) * pw(d),
        ),
    )
)
def drop_error(l):
    """Dropping no limbs is exact."""
    m, d = l.fixes()
    l.intro()
    l.cases(d == 0, d > 0)
    l.auto(by=[drop.defn(m, 0), pw.defn(0)])
    l.auto(by=[drop_spec(d)])


@kd.Theorem(
    smt.ForAll(d, d >= 0, smt.ForAll(m, r(value(raised(m, d))) == r(value(m)) * pw(d)))
)
def raised_spec(l):
    d = l.fix()
    l.intro()
    l.induct(d, using=induct_nat)
    m = l.fix()
    l.auto(by=[raised.defn(m, 0), pw.defn(0)])
    d = l.fix()
    l.intros()
    m = l.fix()
    l.have(
        value(big.cons(0, m)) == B * value(m),
        by=[big.cons.defn(0, m), value.defn(m)]
        + [value.defn(t) for t in (Top(B * m.top), big.Limb(0, m))],
    )
    l.auto(by=[raised.defn(m, d + 1), pw_succ(d)])


@kd.Theorem(
    smt.ForAll(
        m,
        smt.And(
            mag(m).top >= 0,
            mag(m).limbs >= 0,
            -r(mag(m).top) * pw(mag(m).limbs) <= r(value(m)),
            r(value(m))
            <= r(mag(m).top) * pw(mag(m).limbs) - smt.If(m.is_Top, smt.RealVal(0), 1),
        ),
    )
)
def mag_spec(l):
    m = l.fix()
    l.induct(m)
    n = l.fix()
    l.auto(by=[mag.defn(Top(n)), value.defn(Top(n)), pw.defn(0)])
    lo, hi = l.fixes()
    l.intro()
    m, s = big.Limb(lo, hi), mag(hi)
    l.have(value(m) == lo + B * value(hi), by=[value.defn(m)])
    l.have(pw(s.limbs + 1) == B * pw(s.limbs), by=[pw_succ(s.limbs)])
    l.have(pw(s.limbs) >= 1, by=[pw_nat(s.limbs)])
    l.auto(by=[mag.defn(m), mag.defn(hi), value.defn(hi), pw.defn(0)])


# Membership

mem = kd.define(
    "ball.mem",
    [x, b],
    abs_le(x - r(value(b.mid)) * pw(b.exp), r(b.rad) * pw(b.exp)),
)

_unit = kd.prove(
    smt.ForAll([x, u, v, w], u > 0, abs_le(x - v * u, w * u) == abs_le(x / u - v, w))
)


@kd.Theorem(
    smt.ForAll(
        [x, m, n, e, d],
        mem(x, Ball(m, n, e + d))
        == abs_le(x / pw(e) - r(value(m)) * pw(d), r(n) * pw(d)),
    )
)
def mem_add_exp(l):
    """In units of `pw(e)`, whatever the exponent of the ball is."""
    x, m, n, e, d = l.fixes()
    v, w = r(value(m)), r(n)
    l.have(pw(e + d) == pw(e) * pw(d), by=[pw_add(e, d)])
    l.have(
        mem(x, Ball(m, n, e + d))
        == abs_le(x - (v * pw(d)) * pw(e), (w * pw(d)) * pw(e)),
        by=[mem.defn(x, Ball(m, n, e + d))],
    )
    l.auto(by=[_unit(x, pw(e), v * pw(d), w * pw(d)), pw_pos(e)])


mem_unit = smt.ForAll(
    [x, b], mem(x, b) == abs_le(x / pw(b.exp) - r(value(b.mid)), r(b.rad))
).fun(
    lambda x, b, goal: goal.by(
        mem.defn(x, b),
        _unit(x, pw(b.exp), r(value(b.mid)), r(b.rad)),
        pw_pos(b.exp),
    )
)


# Arithmetic, for exact terms: z3 is slow to find these inside larger goals

_le_mul = kd.prove(smt.ForAll([x, y, w], x <= y, w >= 0, x * w <= y * w))
_cast_mul = kd.prove(smt.ForAll([p, q, w], r(p * q) * w == r(p) * w * r(q)))
_div_mul = kd.prove(
    smt.ForAll([x, y, u, v], u > 0, v > 0, x * y / (u * v) == (x / u) * (y / v))
)
_sign = kd.prove(
    smt.ForAll([x, w], w > 0, smt.And((x / w > 0) == (x > 0), (x / w >= 0) == (x >= 0)))
)
_floor = kd.prove(smt.ForAll([p, q], q > 0, abs_le(r(p) / r(q) - r(p / q), 1)))
_rescale = kd.prove(
    smt.ForAll([x, y, u, v], y > 0, 1 == v * u, x / y == (x * u / y) * v)
)


# Changing the exponent

RAD = 2**30  # radii stay below this, so that sums of products of them fit in an i64

at = kd.define(  # b with exponent e. If e is lower, the radius has to be 0
    "ball.at",
    [b, e],
    smt.If(
        e == b.exp,
        b,
        smt.If(
            e > b.exp,
            Ball(drop(b.mid, e - b.exp), b.rad / B + 2, e),
            Ball(raised(b.mid, b.exp - e), 0, e),
        ),
    ),
)
_at1 = at(b, b.exp + 1)
fit = kd.define(  # drop limbs until the radius is small: two are enough for an i64
    "ball.fit",
    [b],
    smt.If(b.rad < RAD, b, smt.If(_at1.rad < RAD, _at1, at(_at1, _at1.exp + 1))),
)

_drop_error = kd.prove(  # v is the old midpoint, q the new one, w is B**d
    smt.ForAll(
        [x, v, w, n, q],
        w >= B,
        abs_le(x - v, r(n)),
        r(q) * w <= v,
        v <= (r(q) + 1) * w - 1,
        r(n) <= r(n / B + 1) * w,
        abs_le(x - r(q) * w, r(n / B + 2) * w),
    )
)
_round_up = kd.prove(smt.ForAll([w, n], w >= B, n >= 0, r(n) <= r(n / B + 1) * w))


@kd.Theorem(
    smt.ForAll([x, b, e], mem(x, b), smt.Or(e >= b.exp, b.rad == 0), mem(x, at(b, e)))
)
def mem_at(l):
    x, b, e = l.fixes()
    l.intros()
    d, v = e - b.exp, value(b.mid)
    l.cases(e == b.exp, e > b.exp, e < b.exp)
    with l.case(e == b.exp):
        l.auto(by=[at.defn(b, e)])
    with l.case(e > b.exp):
        q, z = drop(b.mid, d), x / pw(b.exp)
        l.have(abs_le(z - r(v), r(b.rad)), by=[mem_unit(x, b)])
        l.have(pw(d) >= B, by=[pw_succ(d - 1), pw_nat(d - 1)])
        l.have(
            abs_le(z - r(value(q)) * pw(d), r(b.rad / B + 2) * pw(d)),
            by=[
                _drop_error(z, r(v), pw(d), b.rad, value(q)),
                _round_up(pw(d), b.rad),
                drop_spec(d),
            ],
        )
        l.auto(by=[at.defn(b, e), mem_add_exp(x, q, b.rad / B + 2, b.exp, d)])
    with l.case(e < b.exp):
        # x is v * pw(b.exp), which is (v * pw(-d)) * pw(e)
        q = raised(b.mid, -d)
        l.have(x == r(v) * pw(b.exp), by=[mem.defn(x, b)])
        l.have(pw(b.exp) == pw(e) * pw(-d), by=[pw_add(e, -d)])
        l.have(r(value(q)) == r(v) * pw(-d), by=[raised_spec(-d)])
        l.auto(by=[at.defn(b, e), mem.defn(x, Ball(q, 0, e))])


mem_fit = smt.ForAll([x, b], mem(x, b), mem(x, fit(b))).fun(
    lambda x, b, goal: goal.by(
        fit.defn(b),
        at.defn(b, b.exp + 1),
        mem_at(x, b, b.exp + 1),
        mem_at(x, at(b, b.exp + 1), at(b, b.exp + 1).exp + 1),
    )
)


# Operations

neg = kd.define("ball.neg", [b], Ball(big.neg(b.mid), b.rad, b.exp))

# The exponent of a sum: the higher one, unless that ball is exact
_exp = smt.If(
    smt.If(b.exp <= c.exp, c.rad == 0, b.rad != 0),
    b.exp,
    c.exp,
)
_b, _c = at(b, _exp), at(c, _exp)
add = kd.define(
    "ball.add", [b, c], fit(Ball(big.add(_b.mid, _c.mid), _b.rad + _c.rad, _exp))
)
sub = kd.define("ball.sub", [b, c], add(b, neg(c)))

units = kd.define(  # t * B**j is at most this many times B**d
    "ball.units", [t, j, d], smt.If(t == 0, 0, smt.If(j == d, t, t / B + 1))
)
_f, _g = mag(b.mid), mag(c.mid)
_e1, _e2 = smt.If(c.rad == 0, 0, _f.limbs), smt.If(b.rad == 0, 0, _g.limbs)
_d = smt.If(_e1 <= _e2, _e2, _e1)  # the error is about B**_d
mul = kd.define(
    "ball.mul",
    [b, c],
    fit(
        Ball(
            drop(big.mul(b.mid, c.mid), _d),
            units(_f.top * c.rad, _f.limbs, _d)
            + units(_g.top * b.rad, _g.limbs, _d)
            + units(b.rad * c.rad, 0, _d)
            + smt.If(_d == 0, 0, 1),
            b.exp + c.exp + _d,
        )
    ),
)


@kd.Theorem(smt.ForAll([x, b], mem(x, b), mem(-x, neg(b))))
def mem_neg(l):
    x, b = l.fixes()
    l.intros()
    v = value(b.mid)
    l.have(value(big.neg(b.mid)) == -v, by=[big.neg.defn(b.mid), big.value_rep(-v)])
    l.auto(by=[neg.defn(b), mem.defn(x, b), mem.defn(-x, neg(b))])


@kd.Theorem(smt.ForAll([x, y, b, c], mem(x, b), mem(y, c), mem(x + y, add(b, c))))
def mem_add(l):
    x, y, b, c = l.fixes()
    l.intros()
    e = smt.If(smt.If(b.exp <= c.exp, c.rad == 0, b.rad != 0), b.exp, c.exp)
    b1, c1 = at(b, e), at(c, e)
    l.have(smt.And(b1.exp == e, c1.exp == e), by=[at.defn(b, e), at.defn(c, e)])
    l.have(smt.And(mem(x, b1), mem(y, c1)), by=[mem_at(x, b, e), mem_at(y, c, e)])
    s = Ball(big.add(b1.mid, c1.mid), b1.rad + c1.rad, e)
    v = value(b1.mid) + value(c1.mid)
    l.have(value(s.mid) == v, by=[big.add.defn(b1.mid, c1.mid), big.value_rep(v)])
    l.have(mem(x + y, s), by=[mem.defn(x, b1), mem.defn(y, c1), mem.defn(x + y, s)])
    l.auto(by=[add.defn(b, c), mem_fit(x + y, s)])


mem_sub = smt.ForAll([x, y, b, c], mem(x, b), mem(y, c), mem(x - y, sub(b, c))).fun(
    lambda x, y, b, c, goal: goal.by(
        sub.defn(b, c), mem_neg(y, c), mem_add(x, -y, b, neg(c))
    )
)


@kd.Theorem(
    smt.ForAll(
        [t, j, d],
        t >= 0,
        j >= 0,
        smt.Or(t == 0, j <= d),
        r(t) * pw(j) <= r(units(t, j, d)) * pw(d),
    )
)
def units_spec(l):
    t, j, d = l.fixes()
    l.intros()
    l.unfold(units)
    l.cases(t == 0, j == d, smt.And(t > 0, j < d))
    l.auto()
    l.auto()
    P, Q, k = pw(j), pw(d - j), t / B + 1
    l.have(smt.And(t > 0, j < d), by=[])
    l.have(pw(d) == P * Q, by=[pw_add(j, d - j)])
    l.have(Q >= B, by=[pw_succ(d - j - 1), pw_nat(d - j - 1)])
    l.have(r(t) <= r(k) * Q, by=[_round_up(Q, t)])
    l.have(r(t) * P <= (r(k) * Q) * P, by=[_le_mul(r(t), r(k) * Q, P), pw_nat(j)])
    l.auto()


# The error of a product: x and y are within r1 and r2 of v1 and v2, which are at most a1 and a2
_v1, _v2, _a1, _a2, _r1, _r2 = smt.Reals("v1 v2 a1 a2 r1 r2")
_abs_mul = kd.prove(
    smt.ForAll([x, y, u, v], abs_le(x, u), abs_le(y, v), abs_le(x * y, u * v))
)


@kd.Theorem(
    smt.ForAll(
        [x, y, _v1, _v2, _a1, _a2, _r1, _r2],
        abs_le(x - _v1, _r1),
        abs_le(y - _v2, _r2),
        abs_le(_v1, _a1),
        abs_le(_v2, _a2),
        abs_le(x * y - _v1 * _v2, _a1 * _r2 + _a2 * _r1 + _r1 * _r2),
    )
)
def _mul_error(l):
    x, y, v1, v2, a1, a2, r1, r2 = l.fixes()
    l.intros()
    e1, e2 = x - v1, y - v2
    l.have(x * y - v1 * v2 == v1 * e2 + v2 * e1 + e1 * e2, by=[])
    l.have(abs_le(v1 * e2, a1 * r2), by=[_abs_mul(v1, e2, a1, r2)])
    l.have(abs_le(v2 * e1, a2 * r1), by=[_abs_mul(v2, e1, a2, r1)])
    l.have(abs_le(e1 * e2, r1 * r2), by=[_abs_mul(e1, e2, r1, r2)])
    l.auto()


@kd.Theorem(smt.ForAll([x, y, b, c], mem(x, b), mem(y, c), mem(x * y, mul(b, c))))
def mem_mul(l):
    x, y, b, c = l.fixes()
    l.intros()
    f, g = mag(b.mid), mag(c.mid)
    e1, e2 = smt.If(c.rad == 0, 0, f.limbs), smt.If(b.rad == 0, 0, g.limbs)
    d = smt.If(e1 <= e2, e2, e1)
    v1, v2, D = value(b.mid), value(c.mid), pw(d)
    X, Y = x / pw(b.exp), y / pw(c.exp)
    # work in units of pw(b.exp) and pw(c.exp)
    l.have(abs_le(X - r(v1), r(b.rad)), by=[mem_unit(x, b)])
    l.have(abs_le(Y - r(v2), r(c.rad)), by=[mem_unit(y, c)])
    l.have(smt.And(b.rad >= 0, c.rad >= 0), by=[])
    a1, a2 = r(f.top) * pw(f.limbs), r(g.top) * pw(g.limbs)
    l.have(smt.And(abs_le(r(v1), a1), f.top >= 0, f.limbs >= 0), by=[mag_spec(b.mid)])
    l.have(smt.And(abs_le(r(v2), a2), g.top >= 0, g.limbs >= 0), by=[mag_spec(c.mid)])
    l.have(d >= 0, by=[])
    r1, r2 = r(b.rad), r(c.rad)
    l.have(
        abs_le(X * Y - r(v1) * r(v2), a1 * r2 + a2 * r1 + r1 * r2),
        by=[_mul_error(X, Y, r(v1), r(v2), a1, a2, r1, r2)],
    )
    # each part of the error, in units of D
    t1, t2, t3 = f.top * c.rad, g.top * b.rad, b.rad * c.rad
    u1, u2, u3 = units(t1, f.limbs, d), units(t2, g.limbs, d), units(t3, 0, d)
    l.have(
        a1 * r2 <= r(u1) * D,
        by=[units_spec(t1, f.limbs, d), _cast_mul(f.top, c.rad, pw(f.limbs))],
    )
    l.have(
        a2 * r1 <= r(u2) * D,
        by=[units_spec(t2, g.limbs, d), _cast_mul(g.top, b.rad, pw(g.limbs))],
    )
    l.have(
        r1 * r2 <= r(u3) * D,
        by=[units_spec(t3, 0, d), _cast_mul(b.rad, c.rad, pw(0)), pw.defn(0)],
    )
    # dropping limbs of the product
    V = big.mul(b.mid, c.mid)
    q, k = drop(V, d), smt.If(d == 0, smt.IntVal(0), smt.IntVal(1))
    l.have(value(V) == v1 * v2, by=[big.mul.defn(b.mid, c.mid), big.value_rep(v1 * v2)])
    l.have(r(value(V)) == r(v1) * r(v2), by=[])
    l.have(
        smt.And(
            r(value(q)) * D <= r(value(V)),
            r(value(V)) <= r(value(q)) * D + r(k) * D,
        ),
        by=[drop_error(V, d)],
    )
    n = u1 + u2 + u3 + k
    l.have(r(n) * D == r(u1) * D + r(u2) * D + r(u3) * D + r(k) * D, by=[])
    l.have(abs_le(X * Y - r(value(q)) * D, r(n) * D), by=[])
    p = Ball(q, n, b.exp + c.exp + d)
    l.have(
        (x * y) / pw(b.exp + c.exp) == X * Y,
        by=[
            pw_add(b.exp, c.exp),
            _div_mul(x, y, pw(b.exp), pw(c.exp)),
            pw_pos(b.exp),
            pw_pos(c.exp),
        ],
    )
    l.have(mem(x * y, p), by=[mem_add_exp(x * y, q, n, b.exp + c.exp, d)])
    l.auto(by=[mul.defn(b, c), mem_fit(x * y, p)])


# Order. These are true only if they hold for all reals in the balls.

lt = kd.define("ball.lt", [b, c], big.lt(Top(sub(c, b).rad), sub(c, b).mid))
le = kd.define("ball.le", [b, c], smt.Not(big.lt(sub(c, b).mid, Top(sub(c, b).rad))))


def _of_mem(l):
    x, y, b, c = l.fixes()
    l.intros()
    s = sub(c, b)
    n = Top(s.rad)
    l.have(mem(y - x, s), by=[mem_sub(y, x, c, b)])
    l.have(
        abs_le((y - x) / pw(s.exp) - r(value(s.mid)), r(s.rad)), by=[mem_unit(y - x, s)]
    )
    l.auto(
        by=[lt.defn(b, c), le.defn(b, c), big.lt.defn(n, s.mid), big.lt.defn(s.mid, n)]
        + [value.defn(n), _sign(y - x, pw(s.exp)), pw_pos(s.exp)]
    )


lt_of_mem = kd.Theorem(smt.ForAll([x, y, b, c], mem(x, b), mem(y, c), lt(b, c), x < y))(
    _of_mem
)
le_of_mem = kd.Theorem(
    smt.ForAll([x, y, b, c], mem(x, b), mem(y, c), le(b, c), x <= y)
)(_of_mem)


# Making balls

of_int = kd.define("ball.of_int", [n], Ball(big.rep(n), 0, 0))
quot = kd.define(  # m / m1 with n limbs after the point
    "ball.quot", [m, m1, n], Ball(big.div(raised(m, n), m1), 1, -n)
)
rat = kd.define("ball.rat", [p, q, n], quot(big.rep(p), big.rep(q), n))

mem_of_int = smt.ForAll(n, mem(r(n), of_int(n))).fun(
    lambda n, goal: goal.by(
        of_int.defn(n), mem.defn(r(n), of_int(n)), big.value_rep(n), pw.defn(0)
    )
)


@kd.Theorem(
    smt.ForAll(
        [m, m1, n],
        value(m1) > 0,
        n >= 0,
        mem(r(value(m)) / r(value(m1)), quot(m, m1, n)),
    )
)
def mem_quot(l):
    m, m1, n = l.fixes()
    l.intros()
    s = raised(m, n)
    p, q, v = value(m), value(m1), value(s)
    x = r(p) / r(q)
    l.have(r(v) == r(p) * pw(n), by=[raised_spec(n)])
    l.have(
        value(big.div(s, m1)) == v / q,
        by=[big.div.defn(s, m1), big.value_rep(v / q)],
    )
    l.have(1 == pw(-n) * pw(n), by=[pw_add(-n, n), pw.defn(0)])
    l.have(x == (r(v) / r(q)) * pw(-n), by=[_rescale(r(p), r(q), pw(n), pw(-n))])
    l.have(abs_le(r(v) / r(q) - r(v / q), 1), by=[_floor(v, q)])
    l.auto(
        by=[quot.defn(m, m1, n), mem.defn(x, quot(m, m1, n)), pw_pos(-n)]
        + [_unit(x, pw(-n), r(v / q), smt.RealVal(1))]
    )


mem_rat = smt.ForAll([p, q, n], q > 0, n >= 0, mem(r(p) / r(q), rat(p, q, n))).fun(
    lambda p, q, n, goal: goal.by(
        rat.defn(p, q, n),
        mem_quot(big.rep(p), big.rep(q), n),
        big.value_rep(p),
        big.value_rep(q),
    )
)
