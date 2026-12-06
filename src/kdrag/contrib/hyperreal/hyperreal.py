"""
The ultrapower *ℝ (Goldblatt ch. 3).

A hyperreal is represented by a real sequence `X : RSeq = Array(Int, Real)`.
Two sequences are the same hyperreal when they agree on a large set, `heq`
(Goldblatt §3.2, Isabelle `starrel`). Rather than quotienting, every
hyperreal statement is a star predicate `U[λn. …]`, which never looks at a
particular representative. Ring operations are the pointwise ones of
`rseq` (`X + Y`, `X * Y`, …), and they satisfy the ring laws exactly with
`==`.
"""

from kdrag import Theorem, define, define_const, prove
from kdrag.smt import (
    And,
    ArraySort,
    BoolSort,
    Consts,
    Exists,
    ForAll,
    Implies,
    Lambda,
    Not,
    Or,
    RealSort,
    RealVal,
    Reals,
    ToInt,
    ToReal,
)
from kdrag.theories.real import RFun
from kdrag.theories.real.rseq import RSeq, add, const, eventually, mul

from .star import U, U_and, U_const, U_of_eventually, n
from .transfer import transfer

X, Y, W, Z = Consts("X Y W Z", RSeq)
r, s = Reals("r s")

# §3.2, §3.6: [X] = [Y] and [X] < [Y] when they hold at almost all n.
heq = define("heq", [X, Y], U[Lambda(n, X[n] == Y[n])])
hlt = define("hlt", [X, Y], U[Lambda(n, X[n] < Y[n])])
hle = define("hle", [X, Y], U[Lambda(n, X[n] <= Y[n])])

# §3.7: the real r is the constant sequence, Goldblatt's *r, Isabelle `star_of`.
star_of = const

# §3.11: the natural extension of f : ℝ → ℝ, Isabelle `starfun`.
f = Consts("f", RFun)[0]
starfun = define("starfun", [f, X], Lambda(n, f[X[n]]))

# §3.9: the enlargement of A ⊆ ℝ, Isabelle `starset`.
A = Consts("A", ArraySort(RealSort(), BoolSort()))[0]
starset = define("starset", [A, X], U[Lambda(n, A[X[n]])])

# §3.8: ω = [1, 2, 3, …] and ε = [1, 1/2, 1/3, …].
omega = define_const("omega", Lambda(n, ToReal(n)))
epsilon = define_const("epsilon", Lambda(n, 1 / ToReal(n)))

zero, one = star_of(RealVal(0)), star_of(RealVal(1))

heq_equivalence = ForAll(
    [X, Y, W],
    And(
        heq(X, X),
        Implies(heq(X, Y), heq(Y, X)),
        Implies(And(heq(X, Y), heq(Y, W)), heq(X, W)),
    ),
)
# Exercise 3.3(1): agreement almost everywhere is an equivalence relation.
heq_equivalence = prove(heq_equivalence, by=[transfer(heq_equivalence)])

# Exercise 3.3(2), 3.5(4): the operations and < respect heq.
_respects = ForAll(
    [X, Y, W, Z],
    Implies(
        And(heq(X, Y), heq(W, Z)),
        And(heq(X + W, Y + Z), heq(X * W, Y * Z), hlt(X, W) == hlt(Y, Z)),
    ),
)
heq_congr = prove(_respects, by=[transfer(_respects)])

# Theorem 3.6.1 as Goldblatt §4.5 proves it: the ordered field laws that are
# not plain ring identities, transferred from ℝ in one sentence.
_ordered_field = ForAll(
    [X, Y, W],
    And(
        Or(hlt(X, Y), heq(X, Y), hlt(Y, X)),
        Not(And(hlt(X, Y), hlt(Y, X))),
        Implies(And(hlt(X, Y), hlt(Y, W)), hlt(X, W)),
        Implies(hlt(X, Y), hlt(X + W, Y + W)),
        Implies(And(hlt(zero, X), hlt(zero, Y)), hlt(zero, X * Y)),
        Implies(Not(heq(X, zero)), Exists(W, heq(X * W, one))),
        hle(X, Y) == Or(hlt(X, Y), heq(X, Y)),
    ),
)


@Theorem(_ordered_field)
def ordered_field(l):
    """Theorem 3.6.1: *ℝ is an ordered field."""
    # Transfer reduces it to the same sentence about ℝ.
    l.rw(transfer(_ordered_field))
    x = l.fix()
    l.fix()
    l.fix()
    l.split()
    l.auto()
    l.auto()
    l.auto()
    l.auto()
    l.auto()
    # The inverse of x is 1/x; the rest is real arithmetic.
    l.intro()
    l.exists(1 / x)
    l.auto()
    l.auto()


# §3.7, Theorem 3.7.1: r ↦ *r preserves the field operations and the order.
@Theorem(
    ForAll(
        [r, s],
        And(
            star_of(r + s) == star_of(r) + star_of(s),
            star_of(r * s) == star_of(r) * star_of(s),
            hlt(star_of(r), star_of(s)) == (r < s),
            heq(star_of(r), star_of(s)) == (r == s),
        ),
    )
)
def star_of_hom(l):
    r, s = l.fixes()
    # The sums and products agree everywhere; < and = transfer.
    l.auto(
        by=[
            const.defn,
            add.defn,
            mul.defn,
            transfer(hlt(star_of(r), star_of(s))),
            transfer(heq(star_of(r), star_of(s))),
        ]
    )


# §3.8: ω exceeds every real, since {n | r < n} is a tail (Archimedes).
@Theorem(ForAll(r, hlt(star_of(r), omega)))
def lt_omega(l):
    r = l.fix()
    l.unfold(hlt, const, omega)
    big = Lambda(n, r < ToReal(n))
    l.have(eventually(big))
    with l:
        l.unfold(eventually)
        l.exists(ToInt(r))
        l.auto()
    l.auto(by=[U_of_eventually(big)])


# ... so ω is not a real (Goldblatt §3.8, Mathlib `infinite_omega`).
_lt_ne = ForAll([X, Y], Implies(hlt(X, Y), Not(heq(X, Y))))
omega_ne_star_of = prove(
    ForAll(r, Not(heq(star_of(r), omega))), by=[lt_omega, transfer(_lt_ne)]
)


# §3.8: ε is a positive infinitesimal, since {n | 0 < 1/n < r} is a tail.
@Theorem(ForAll(r, r > 0, And(hlt(zero, epsilon), hlt(epsilon, star_of(r)))))
def epsilon_pos_lt(l):
    r = l.fix()
    l.intro()
    l.unfold(hlt, const, epsilon)
    pos, below = Lambda(n, 0 < 1 / ToReal(n)), Lambda(n, 1 / ToReal(n) < r)
    small = pos & below
    l.have(eventually(small))
    with l:
        l.unfold(eventually)
        # Past 1/r, n > 0 and n·r > 1.
        l.exists(ToInt(1 / r))
        m = l.fix()
        l.intro()
        l.have(ToReal(m) > 1 / r, by=[])
        l.have(ToReal(m) * r > 1, by=[])
        l.auto()
    l.auto(by=[U_of_eventually(small), U_and(pos, below)])


# Exercise 3.12(1) and 3.10(5): *f and *A agree with f and A on the reals.
@Theorem(
    ForAll(
        [f, A, r],
        And(starfun(f, star_of(r)) == star_of(f[r]), starset(A, star_of(r)) == A[r]),
    )
)
def star_of_ext(l):
    f, A, r = l.fixes()
    l.unfold(starfun, starset, const)
    l.auto(by=[U_const(A[r])])
