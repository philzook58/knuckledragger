"""
Hyperreals great and small (Goldblatt ch. 5).

These notions quantify over standard reals r, so they are *external*: no
single star predicate defines them, and transfer does not apply to them
directly. Proofs handle the standard quantifier by hand and transfer the
internal statement that remains, as Goldblatt does.
"""

import kdrag as kd
from kdrag import Theorem, define, prove
from kdrag.smt import (
    And,
    BoolVal,
    Exists,
    ForAll,
    If,
    Implies,
    Lambda,
    Not,
    Real,
    RealVal,
)
from kdrag.theories.real import rset
from kdrag.theories.real.rseq import add, const, mul, neg, sub

from .hyperreal import (
    X,
    Y,
    W,
    epsilon,
    epsilon_pos_lt,
    heq,
    hle,
    hlt,
    lt_omega,
    omega,
    r,
    s,
    star_of,
)
from .transfer import by_transfer, transfer


def within(X, r):
    """-r < X < r, for a standard bound r (Mathlib's `infinitesimal_def` form)."""
    return And(hlt(star_of(-r), X), hlt(X, star_of(r)))


# §5.1: infinitesimal and limited (Isabelle `Infinitesimal`, `HFinite`).
infinitesimal = define("infinitesimal", [X], ForAll(r, r > 0, within(X, r)))
limited = define("limited", [X], Exists(r, within(X, r)))
# §5.4: infinitely close (Isabelle `approx`, ≈).
approx = define("approx", [X, Y], infinitesimal(X - Y))

d = Real("d")


@Theorem(ForAll([X, r], infinitesimal(X), r > 0, within(X, r)))
def within_of_infinitesimal(l):
    l.fixes()
    l.unfold(infinitesimal)
    l.auto()


@Theorem(ForAll([X, Y], infinitesimal(X), infinitesimal(Y), infinitesimal(X + Y)))
def infinitesimal_add(l):
    """§5.2: a sum of infinitesimals is infinitesimal."""
    X, Y = l.fixes()
    l.intros()
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    # Each summand is within r/2; transfer adds the bounds.
    sum_within = ForAll(
        [X, Y], Implies(And(within(X, r / 2), within(Y, r / 2)), within(X + Y, r))
    )
    l.auto(
        by=[
            within_of_infinitesimal(X, r / 2),
            within_of_infinitesimal(Y, r / 2),
            by_transfer(sum_within),
        ]
    )


@Theorem(ForAll(X, infinitesimal(X), infinitesimal(-X)))
def infinitesimal_neg(l):
    X = l.fix()
    l.intro()
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    neg_within = ForAll(X, Implies(within(X, r), within(-X, r)))
    l.auto(by=[within_of_infinitesimal(X, r), by_transfer(neg_within)])


_ring = [add.defn, sub.defn, mul.defn, neg.defn, const.defn]


@Theorem(ForAll(X, approx(X, X)))
def approx_refl(l):
    """Exercise 5.5(1)."""
    X = l.fix()
    l.unfold(approx)
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    l.auto(by=[by_transfer(Implies(r > 0, ForAll(X, within(X - X, r))))])


@Theorem(ForAll([X, Y], approx(X, Y), approx(Y, X)))
def approx_symm(l):
    X, Y = l.fixes()
    l.intro()
    l.unfold(approx)
    l.have((Y - X) == -(X - Y), by=_ring)
    l.auto(by=[approx.defn(X, Y), infinitesimal_neg(X - Y)])


@Theorem(ForAll([X, Y, W], approx(X, Y), approx(Y, W), approx(X, W)))
def approx_trans(l):
    X, Y, W = l.fixes()
    l.intros()
    l.unfold(approx)
    l.have((X - W) == (X - Y) + (Y - W), by=_ring)
    l.auto(by=[approx.defn(X, Y), approx.defn(Y, W), infinitesimal_add(X - Y, Y - W)])


@Theorem(ForAll(X, infinitesimal(X), limited(X)))
def limited_of_infinitesimal(l):
    X = l.fix()
    l.intro()
    l.unfold(limited)
    l.exists(RealVal(1))
    l.auto(by=[within_of_infinitesimal(X, RealVal(1))])


@Theorem(ForAll(r, limited(star_of(r))))
def limited_star_of(l):
    r = l.fix()
    l.unfold(limited)
    l.exists(If(r >= 0, r, -r) + 1)
    l.auto(by=[transfer(within(star_of(r), If(r >= 0, r, -r) + 1))])


@Theorem(ForAll([X, Y], limited(X), limited(Y), limited(X + Y)))
def limited_add(l):
    X, Y = l.fixes()
    l.intros()
    a, _ = l.obtain(Exists(r, within(X, r)), by=[limited.defn(X)])
    b, _ = l.obtain(Exists(r, within(Y, r)), by=[limited.defn(Y)])
    l.unfold(limited)
    l.exists(a + b)
    add_within = ForAll(
        [X, Y], Implies(And(within(X, a), within(Y, b)), within(X + Y, a + b))
    )
    l.auto(by=[by_transfer(add_within)])


@Theorem(ForAll([X, Y], limited(X), limited(Y), limited(X * Y)))
def limited_mul(l):
    X, Y = l.fixes()
    l.intros()
    a, _ = l.obtain(Exists(r, within(X, r)), by=[limited.defn(X)])
    b, _ = l.obtain(Exists(r, within(Y, r)), by=[limited.defn(Y)])
    l.unfold(limited)
    l.exists(a * b)
    mul_within = ForAll(
        [X, Y], Implies(And(within(X, a), within(Y, b)), within(X * Y, a * b))
    )
    l.auto(by=[by_transfer(mul_within)])


@Theorem(ForAll([r, s], r > 0, s > 0, Exists(d, And(d > 0, d * s == r))))
def _exists_quotient(l):
    """The quotient r/s as a named positive real."""
    r, s = l.fixes()
    l.intros()
    l.exists(r / s)
    l.auto()


@Theorem(ForAll([X, Y], infinitesimal(X), limited(Y), infinitesimal(X * Y)))
def infinitesimal_mul_limited(l):
    """§5.2: infinitesimal times limited is infinitesimal."""
    X, Y = l.fixes()
    l.intros()
    b, _ = l.obtain(Exists(d, within(Y, d)), by=[limited.defn(Y)])
    l.have(b > 0, by=[by_transfer(ForAll(Y, Implies(within(Y, b), b > 0)))])
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    # X is within t = r/b; name t to keep division out of the transfer.
    t, _ = l.obtain(Exists(d, And(d > 0, d * b == r)), by=[_exists_quotient(r, b)])
    mul_within = Implies(
        And(t > 0, t * b == r),
        ForAll([X, Y], Implies(And(within(X, t), within(Y, b)), within(X * Y, r))),
    )
    l.auto(by=[within_of_infinitesimal(X, t), by_transfer(mul_within)])


# §5.2 meets §3.8: ε is infinitesimal and ω is not limited.
@Theorem(infinitesimal(epsilon))
def infinitesimal_epsilon(l):
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    l.have(hlt(star_of(RealVal(0)), epsilon), by=[epsilon_pos_lt(r)])
    neg_below = ForAll(
        X, Implies(And(r > 0, hlt(star_of(RealVal(0)), X)), hlt(star_of(-r), X))
    )
    l.auto(by=[epsilon_pos_lt(r), by_transfer(neg_below)])


_lt_asymm = by_transfer(ForAll([X, Y], Implies(hlt(X, Y), Not(hlt(Y, X)))))

# ω exceeds every bound (Mathlib `infinite_omega`, Isabelle `HInfinite_omega`).
not_limited_omega = prove(
    Not(limited(omega)), by=[limited.defn(omega), lt_omega, _lt_asymm]
)

# §5.6: r is the shadow (standard part) of X (Mathlib `IsSt`).
is_st = define("is_st", [X, r], approx(X, star_of(r)))


@Theorem(ForAll(X, limited(X), Exists(r, is_st(X, r))))
def exists_is_st(l):
    """Theorem 5.6.1: a limited hyperreal has a shadow, the sup of the reals below it."""
    X = l.fix()
    l.intro()
    b, _ = l.obtain(Exists(d, within(X, d)), by=[limited.defn(X)])
    below = Lambda(s, hlt(star_of(s), X))
    # The reals below X: -b is one, and b bounds them all.
    l.have(below[-b], by=[])
    l.have(rset.is_ub(below, b))
    with l:
        l.unfold(rset.is_ub)
        s0 = l.fix()
        l.intro()
        lt_b = ForAll(X, Implies(And(hlt(star_of(s0), X), hlt(X, star_of(b))), s0 <= b))
        l.auto(by=[by_transfer(lt_b)])
    # Completeness gives the sup c.
    c, _ = l.obtain(
        Exists(r, rset.is_lub(below, r)),
        by=[rset.exists_is_lub_of_bdd_above(below), rset.bdd_above.defn(below)],
    )
    l.exists(c)
    l.unfold(is_st)
    l.unfold(approx)
    l.unfold(infinitesimal)
    e = l.fix()
    l.intro()
    # c + e/2 is not below X, since it exceeds the sup ...
    l.have(
        Not(below[c + e / 2]),
        by=[rset.is_ub_of_is_lub(below, c), rset.is_ub.defn(below, c)],
    )
    # ... and c - e is not an upper bound, so some s > c - e is below X.
    l.have(
        Not(rset.is_ub(below, c - e)), by=[rset.le_of_is_lub_of_is_ub(below, c, c - e)]
    )
    s1, _ = l.obtain(
        Exists(s, And(below[s], s > c - e)), by=[rset.is_ub.defn(below, c - e)]
    )
    close = Implies(
        And(e > 0, s1 > c - e),
        ForAll(
            X,
            Implies(
                And(hlt(star_of(s1), X), Not(hlt(star_of(c + e / 2), X))),
                within(X - star_of(c), e),
            ),
        ),
    )
    l.auto(by=[by_transfer(close)])


@Theorem(ForAll([X, r, s], is_st(X, r), is_st(X, s), r == s))
def is_st_unique(l):
    """§5.6: the shadow is unique (Mathlib `IsSt.unique`)."""
    X, r, s = l.fixes()
    l.intros()
    rs = star_of(r) - star_of(s)
    l.have(
        approx(star_of(r), star_of(s)),
        by=[
            is_st.defn(X, r),
            is_st.defn(X, s),
            approx_symm(X, star_of(r)),
            approx_trans(star_of(r), X, star_of(s)),
        ],
    )
    # Two reals infinitely close are within |r - s| of each other only if equal.
    gap = If(r >= s, r - s, s - r)
    l.auto(
        by=[
            approx.defn(star_of(r), star_of(s)),
            within_of_infinitesimal(rs, gap),
            transfer(within(rs, gap)),
        ]
    )


# st chooses the shadow, as Isabelle's `st` and Mathlib's `st` do.
_exists_st = prove(
    ForAll(X, Exists(r, Implies(limited(X), is_st(X, r)))), by=[exists_is_st]
)
(_st,), _st_spec = kd.kernel.choose(_exists_st)
st = define("st", [X], _st(X))
is_st_st = prove(ForAll(X, limited(X), is_st(X, st(X))), by=[_st_spec, st.defn])


@Theorem(ForAll([X, Y, r, s], is_st(X, r), is_st(Y, s), is_st(X + Y, r + s)))
def is_st_add(l):
    X, Y, r, s = l.fixes()
    l.intros()
    l.unfold(is_st)
    l.unfold(approx)
    l.have(X + Y - star_of(r + s) == (X - star_of(r)) + (Y - star_of(s)), by=_ring)
    l.auto(
        by=[
            is_st.defn(X, r),
            is_st.defn(Y, s),
            approx.defn(X, star_of(r)),
            approx.defn(Y, star_of(s)),
            infinitesimal_add(X - star_of(r), Y - star_of(s)),
        ]
    )


@Theorem(ForAll([X, r], is_st(X, r), limited(X)))
def limited_of_is_st(l):
    X, r = l.fixes()
    l.intro()
    l.have(X == (X - star_of(r)) + star_of(r), by=_ring)
    l.auto(
        by=[
            is_st.defn(X, r),
            approx.defn(X, star_of(r)),
            limited_of_infinitesimal(X - star_of(r)),
            limited_star_of(r),
            limited_add(X - star_of(r), star_of(r)),
        ]
    )


@Theorem(ForAll([X, Y, r, s], is_st(X, r), is_st(Y, s), is_st(X * Y, r * s)))
def is_st_mul(l):
    X, Y, r, s = l.fixes()
    l.intros()
    dX, dY = X - star_of(r), Y - star_of(s)
    # XY - rs = (X - r)Y + (Y - s)r: infinitesimal times limited, twice.
    l.have(X * Y - star_of(r * s) == dX * Y + dY * star_of(r), by=_ring)
    l.have(infinitesimal(dX), by=[is_st.defn(X, r), approx.defn(X, star_of(r))])
    l.have(infinitesimal(dY), by=[is_st.defn(Y, s), approx.defn(Y, star_of(s))])
    l.unfold(is_st)
    l.unfold(approx)
    l.auto(
        by=[
            limited_of_is_st(Y, s),
            limited_star_of(r),
            infinitesimal_mul_limited(dX, Y),
            infinitesimal_mul_limited(dY, star_of(r)),
            infinitesimal_add(dX * Y, dY * star_of(r)),
        ]
    )


# Theorem 5.6.2 (1), (2): st is additive and multiplicative on limited numbers.
@Theorem(
    ForAll(
        [X, Y],
        limited(X),
        limited(Y),
        And(st(X + Y) == st(X) + st(Y), st(X * Y) == st(X) * st(Y)),
    )
)
def st_add_mul(l):
    X, Y = l.fixes()
    l.intros()
    rX, rY = st(X), st(Y)
    l.auto(
        by=[
            is_st_st(X),
            is_st_st(Y),
            is_st_add(X, Y, rX, rY),
            is_st_mul(X, Y, rX, rY),
            limited_add(X, Y),
            limited_mul(X, Y),
            is_st_st(X + Y),
            is_st_st(X * Y),
            is_st_unique(X + Y, st(X + Y), rX + rY),
            is_st_unique(X * Y, st(X * Y), rX * rY),
        ]
    )


def within_star(X, D):
    """-D < X < D, for a hyperreal bound D."""
    return And(hlt(-D, X), hlt(X, D))


@Theorem(ForAll([X, Y], infinitesimal(Y), within_star(X, Y), infinitesimal(X)))
def infinitesimal_of_within_star(l):
    """A hyperreal bounded by an infinitesimal is infinitesimal."""
    X, Y = l.fixes()
    l.intros()
    l.unfold(infinitesimal)
    r = l.fix()
    l.intro()
    bound = ForAll([X, Y], Implies(And(within_star(X, Y), within(Y, r)), within(X, r)))
    l.auto(by=[within_of_infinitesimal(Y, r), by_transfer(bound)])


# ε > 0, for use as a hyperreal δ.
epsilon_pos = prove(hlt(star_of(RealVal(0)), epsilon), by=[epsilon_pos_lt(RealVal(1))])


@Theorem(ForAll(r, is_st(star_of(r), r)))
def is_st_star_of(l):
    """A real is its own shadow."""
    r = l.fix()
    l.unfold(is_st)
    l.auto(by=[approx_refl(star_of(r))])


@Theorem(ForAll([X, Y, r], heq(X, Y), is_st(Y, r), is_st(X, r)))
def is_st_of_heq(l):
    """Shadows depend only on the hyperreal, not on the representative."""
    X, Y, r = l.fixes()
    l.intros()
    l.have(approx(X, Y))
    with l:
        l.unfold(approx)
        l.unfold(infinitesimal)
        d0 = l.fix()
        l.intro()
        close = Implies(d0 > 0, ForAll([X, Y], Implies(heq(X, Y), within(X - Y, d0))))
        l.auto(by=[by_transfer(close)])
    l.auto(by=[is_st.defn(X, r), is_st.defn(Y, r), approx_trans(X, Y, star_of(r))])


hle_of_hlt = by_transfer(ForAll([X, Y], Implies(hlt(X, Y), hle(X, Y))))


@Theorem(ForAll([X, r, s], hle(star_of(r), X), is_st(X, s), r <= s))
def le_st_of_hle(l):
    """A real below X is below its shadow (Goldblatt Exercise 5.5(2))."""
    X, r, s = l.fixes()
    l.intros()
    # If s < r, then X within r - s of s is below r.
    below = Implies(
        s < r,
        ForAll(
            X,
            Implies(
                And(hle(star_of(r), X), within(X - star_of(s), r - s)), BoolVal(False)
            ),
        ),
    )
    l.auto(
        by=[
            is_st.defn(X, s),
            approx.defn(X, star_of(s)),
            within_of_infinitesimal(X - star_of(s), r - s),
            by_transfer(below),
        ]
    )


@Theorem(ForAll([X, r, s], hle(X, star_of(r)), is_st(X, s), s <= r))
def st_le_of_hle(l):
    """A real above X is above its shadow."""
    X, r, s = l.fixes()
    l.intros()
    above = Implies(
        r < s,
        ForAll(
            X,
            Implies(
                And(hle(X, star_of(r)), within(X - star_of(s), s - r)), BoolVal(False)
            ),
        ),
    )
    l.auto(
        by=[
            is_st.defn(X, s),
            approx.defn(X, star_of(s)),
            within_of_infinitesimal(X - star_of(s), s - r),
            by_transfer(above),
        ]
    )


@Theorem(is_st(epsilon, RealVal(0)))
def is_st_epsilon(l):
    """ε ≈ 0."""
    l.unfold(is_st)
    l.unfold(approx)
    l.have(epsilon - star_of(RealVal(0)) == epsilon, by=_ring)
    l.auto(by=[infinitesimal_epsilon])


@Theorem(ForAll([X, Y, r, s], hle(X, Y), is_st(X, r), is_st(Y, s), r <= s))
def st_le_st_of_hle(l):
    """Shadows preserve ≤ (Goldblatt Theorem 5.6.2(7))."""
    X, Y, r, s = l.fixes()
    l.intros()
    # If s < r, X near r and Y near s would put Y below X.
    d = (r - s) / 2
    apart = Implies(
        s < r,
        ForAll(
            [X, Y],
            Implies(
                And(hle(X, Y), within(X - star_of(r), d), within(Y - star_of(s), d)),
                BoolVal(False),
            ),
        ),
    )
    l.auto(
        by=[
            is_st.defn(X, r),
            is_st.defn(Y, s),
            approx.defn(X, star_of(r)),
            approx.defn(Y, star_of(s)),
            within_of_infinitesimal(X - star_of(r), d),
            within_of_infinitesimal(Y - star_of(s), d),
            by_transfer(apart),
        ]
    )


@Theorem(ForAll([X, Y, r, s], is_st(X, r), is_st(Y, s), is_st(X - Y, r - s)))
def is_st_sub(l):
    """Theorem 5.6.2(1): shadows subtract."""
    X, Y, r, s = l.fixes()
    l.intros()
    dX, dY = X - star_of(r), Y - star_of(s)
    l.unfold(is_st)
    l.unfold(approx)
    l.have(X - Y - star_of(r - s) == dX + -dY, by=_ring)
    l.auto(
        by=[
            is_st.defn(X, r),
            is_st.defn(Y, s),
            approx.defn(X, star_of(r)),
            approx.defn(Y, star_of(s)),
            infinitesimal_neg(dY),
            infinitesimal_add(dX, -dY),
        ]
    )
