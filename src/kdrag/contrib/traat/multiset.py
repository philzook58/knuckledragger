"""
Multiset orders (TRAAT §2.5).

A multiset over ``A`` is an ``Array(A, Int)`` of nonnegative counts with
finite support, the support being contained in some list.
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.contrib.traat.ars import ars
from kdrag.contrib.traat.wf import _beta, wf
from kdrag.smt import And, Exists, ForAll, Implies, Lambda, Not, Or


def mem(y: smt.ExprRef, L: smt.SeqRef) -> smt.BoolRef:
    return smt.Contains(L, smt.Unit(y))


def _x(M: smt.ArrayRef) -> smt.ExprRef:
    return smt.Const("x", M.domain())


def supported(M: smt.ArrayRef, L: smt.SeqRef) -> smt.BoolRef:
    """Every element of M is in the list L."""
    x = _x(M)
    return ForAll([x], Implies(M[x] > 0, mem(x, L)))


def le(M: smt.ArrayRef, N: smt.ArrayRef) -> smt.BoolRef:
    x = _x(M)
    return ForAll([x], M[x] <= N[x])


def nonempty(M: smt.ArrayRef) -> smt.BoolRef:
    x = _x(M)
    return Exists([x], M[x] > 0)


class Multiset(NamedTuple):
    MSet: smt.ArraySortRef
    is_mset: smt.FuncDeclRef
    add: smt.FuncDeclRef
    sub: smt.FuncDeclRef
    single: smt.FuncDeclRef
    empty: smt.ArrayRef
    is_mset_add: kd.Proof
    is_mset_sub: kd.Proof
    is_mset_single: kd.Proof
    mset_induct: kd.Proof
    exists_maximal: kd.Proof
    mul: smt.FuncDeclRef
    mul_apply: kd.Proof
    mul_irrefl: kd.Proof
    mul_trans: kd.Proof
    mul_iff: kd.Proof


@functools.cache
def multiset(A: smt.SortRef) -> Multiset:
    """Finite multisets over ``A`` and the multiset order."""
    AA = ars(A)
    MSet = smt.ArraySort(A, smt.IntSort())
    R = smt.Const("R", AA.Rel)
    M, N, X, Y = smt.Consts("M N X Y", MSet)
    x, y, a, m = smt.Consts("x y a m", A)
    L = smt.Const("L", smt.SeqSort(A))
    B = smt.Const("B", smt.ArraySort(A, smt.BoolSort()))
    P = smt.Const("P", smt.ArraySort(MSet, smt.BoolSort()))
    k = smt.Int("k")

    # Definitions 2.5.1 and 2.5.2
    is_mset = kd.define(
        "is_mset", [M], And(ForAll([x], M[x] >= 0), Exists([L], supported(M, L)))
    )
    add = kd.define("add", [M, N], Lambda([x], M[x] + N[x]))
    sub = kd.define("sub", [M, N], Lambda([x], smt.If(M[x] >= N[x], M[x] - N[x], 0)))
    single = kd.define("single", [a], Lambda([x], smt.If(x == a, 1, 0)))
    empty = smt.K(A, smt.IntVal(0))

    def support(l, M1):
        """Obtain a support list of the multiset M1 (is_mset(M1) in context)."""
        l.have(Exists([L], supported(M1, L)), by=[is_mset.defn(M1)])
        L1, _ = l.obtain(-1)
        return L1

    # Inside proofs, fixed variables are Q (a relation), M1 M2 ... (multisets),
    # b c d e (elements), L1 (lists) and i1 (counts).

    @kd.Theorem(ForAll([M, N], is_mset(M), is_mset(N), is_mset(add(M, N))))
    def is_mset_add(l):
        M1, M2 = l.fixes()
        l.intros()
        L1, L2 = support(l, M1), support(l, M2)
        l.unfold(is_mset)
        l.split()
        l.auto(by=[add.defn(M1, M2), is_mset.defn(M1), is_mset.defn(M2)])
        l.exists(smt.Concat(L1, L2))
        l.auto(by=[add.defn(M1, M2)])

    @kd.Theorem(ForAll([M, N], is_mset(M), is_mset(N), is_mset(sub(M, N))))
    def is_mset_sub(l):
        M1, M2 = l.fixes()
        l.intros()
        L1 = support(l, M1)
        l.unfold(is_mset)
        l.split()
        l.auto(by=[sub.defn(M1, M2), is_mset.defn(M1)])
        l.exists(L1)
        l.auto(by=[sub.defn(M1, M2), is_mset.defn(M1), is_mset.defn(M2)])

    @kd.Theorem(ForAll([a], is_mset(single(a))))
    def is_mset_single(l):
        b = l.fix()
        l.unfold(is_mset)
        l.split()
        l.auto(by=[single.defn(b)])
        l.exists(smt.Unit(b))
        l.auto(by=[single.defn(b)])

    # Multiset induction, by induction on a support list and then on the
    # count of its head.
    @kd.Theorem(
        ForAll(
            [P],
            P[empty],
            ForAll([M, a], Implies(And(is_mset(M), P[M]), P[add(M, single(a))])),
            ForAll([M], Implies(is_mset(M), P[M])),
        )
    )
    def mset_induct(l):
        P1 = l.fix()
        _, hstep = l.intros()
        l.have(
            ForAll(
                [L],
                ForAll(
                    [M],
                    Implies(And(ForAll([x], M[x] >= 0), supported(M, L)), P1[M]),
                ),
            )
        )
        with l:
            L1 = l.fix()
            l.induct(L1)
            # empty support: M is empty
            M1 = l.fix()
            l.intro()
            l.have(M1 == empty, by=[])
            l.auto()
            # support h :: t
            h, t = l.fixes()
            ih = l.intro()
            M1 = l.fix()
            l.intro()

            # F[i] is M1 with i copies of h
            Fs = smt.Const("F", smt.ArraySort(smt.IntSort(), MSet))
            l.have(
                Exists(
                    [Fs], ForAll([k], Fs[k] == Lambda([x], smt.If(x == h, k, M1[x])))
                )
            )
            with l:
                l.exists(Lambda([k], Lambda([x], smt.If(x == h, k, M1[x]))))
                l.auto()
            F, hF = l.obtain(-1)
            l.have(F[0] == Lambda([x], smt.If(x == h, 0, M1[x])), by=[])
            l.specialize(ih, F[0])
            l.have(P1[F[0]], by=[])
            l.have(ForAll([k], k >= 0, P1[F[k]]))
            with l:
                i1 = l.fix()
                l.intro()
                l.induct(i1, using=int_.induct_nat)
                l.auto()
                i2 = l.fix()
                l.intros()
                # F[i2 + 1] adds one more h to F[i2]
                l.have(F[i2] == Lambda([x], smt.If(x == h, i2, M1[x])), by=[])
                l.have(F[i2 + 1] == Lambda([x], smt.If(x == h, i2 + 1, M1[x])), by=[])
                l.have(is_mset(F[i2]))
                with l:
                    l.unfold(is_mset)
                    l.split()
                    l.auto()
                    l.exists(smt.Concat(smt.Unit(h), t))
                    l.auto()
                l.have(
                    F[i2 + 1] == add(F[i2], single(h)),
                    by=[add.defn(F[i2], single(h)), single.defn(h)],
                )
                l.specialize(hstep, F[i2], h)
                l.auto()
                l.auto()
            l.specialize(-1, M1[h])
            l.have(F[M1[h]] == Lambda([x], smt.If(x == h, M1[h], M1[x])), by=[])
            l.have(M1 == F[M1[h]], by=[])
            l.auto()
        M1 = l.fix()
        l.intro()
        L1 = support(l, M1)
        l.specialize(
            ForAll(
                [L],
                ForAll(
                    [M], Implies(And(ForAll([x], M[x] >= 0), supported(M, L)), P1[M])
                ),
            ),
            L1,
        )
        l.auto(by=[is_mset.defn(M1)])

    # A finite nonempty set has a maximal element (nothing in it is above).
    @kd.Theorem(
        ForAll(
            [R],
            AA.strict_order(R),
            ForAll(
                [L],
                ForAll(
                    [B],
                    Implies(
                        And(Exists([x], B[x]), ForAll([x], Implies(B[x], mem(x, L)))),
                        Exists(
                            [m], And(B[m], ForAll([x], Implies(B[x], Not(R[x, m]))))
                        ),
                    ),
                ),
            ),
        )
    )
    def _exists_maximal(l):
        Q = l.fix()
        l.intro()
        l.unfold(AA.strict_order, at=0)
        L1 = l.fix()
        l.induct(L1)
        l.auto()
        h, t = l.fixes()
        ih = l.intro()
        B1 = l.fix()
        l.intro()
        # the rest of the set, without h
        B2 = Lambda([x], And(B1[x], x != h))
        l.cases(Exists([x], B2[x]), Not(Exists([x], B2[x])))
        l.specialize(ih, B2)
        l.have(
            Exists([m], And(B2[m], ForAll([x], Implies(B2[x], Not(Q[x, m]))))), by=[]
        )
        c, _ = l.obtain(-1)
        # h replaces c if it is in the set and above c
        l.cases(And(B1[h], Q[h, c]), Not(And(B1[h], Q[h, c])))
        l.exists(h)
        l.auto()
        l.exists(c)
        l.auto()
        l.exists(h)
        l.auto()

    @kd.Theorem(
        ForAll(
            [R, L, B],
            AA.strict_order(R),
            Exists([x], B[x]),
            ForAll([x], Implies(B[x], mem(x, L))),
            Exists([m], And(B[m], ForAll([x], Implies(B[x], Not(R[x, m]))))),
        )
    )
    def exists_maximal(l):
        """A finite nonempty set has a maximal element."""
        Q, L1, B1 = l.fixes()
        l.intros()
        inner = _exists_maximal(Q).thm.arg(1)
        l.have(inner, by=[_exists_maximal(Q)])
        l.specialize(-1, L1)
        l.auto()

    # Definition 2.5.3. Here R[x, y] means x > y.
    mul = kd.define(
        "mul",
        [R],
        Lambda(
            [M, N],
            And(
                is_mset(M),
                Exists(
                    [X, Y],
                    And(
                        is_mset(X),
                        is_mset(Y),
                        nonempty(X),
                        le(X, M),
                        N == add(sub(M, X), Y),
                        ForAll(
                            [y], Implies(Y[y] > 0, Exists([x], And(X[x] > 0, R[x, y])))
                        ),
                    ),
                ),
            ),
        ),
    )

    def mul_wit(Q, M1, N1, X1, Y1):
        """The conditions on the witnesses X1, Y1 of mul(Q)[M1, N1]."""
        return And(
            is_mset(X1),
            is_mset(Y1),
            nonempty(X1),
            le(X1, M1),
            N1 == add(sub(M1, X1), Y1),
            ForAll([y], Implies(Y1[y] > 0, Exists([x], And(X1[x] > 0, Q[x, y])))),
        )

    @kd.Theorem(
        ForAll(
            [R, M, N],
            mul(R)[M, N] == And(is_mset(M), Exists([X, Y], mul_wit(R, M, N, X, Y))),
        )
    )
    def mul_apply(l):
        Q, M1, M2 = l.fixes()
        l.unfold(mul)
        l.auto()

    # Lemma 2.5.4, irreflexivity: X = Y would need an element of X above
    # a maximal one.
    @kd.Theorem(ForAll([R, M], AA.strict_order(R), Not(mul(R)[M, M])))
    def mul_irrefl(l):
        Q, M1 = l.fixes()
        l.intro()
        l.contra()
        l.have(Exists([X, Y], mul_wit(Q, M1, M1, X, Y)), by=[mul_apply(Q, M1, M1)])
        (X1, Y1), _ = l.obtain(-1)
        l.have(ForAll([x], Y1[x] == X1[x]))
        with l:
            b = l.fix()
            l.have(M1[b] == add(sub(M1, X1), Y1)[b], by=[])
            l.auto(by=[add.defn(sub(M1, X1), Y1), sub.defn(M1, X1)])
        l.have(is_mset(X1), by=[])
        L1 = support(l, X1)
        Bx = Lambda([x], X1[x] > 0)
        l.have(
            Exists([m], And(Bx[m], ForAll([x], Implies(Bx[x], Not(Q[x, m]))))),
            by=[_beta(exists_maximal(Q, L1, Bx))],
        )
        c, _ = l.obtain(-1)
        l.auto()

    # Lemma 2.5.4, transitivity, with the witnesses of the book
    @kd.Theorem(
        ForAll(
            [R, M, N, X],
            AA.strict_order(R),
            mul(R)[M, N],
            mul(R)[N, X],
            mul(R)[M, X],
        )
    )
    def mul_trans(l):
        Q, M1, M2, M3 = l.fixes()
        l.intros()
        l.unfold(AA.strict_order, at=0)
        l.have(Exists([X, Y], mul_wit(Q, M1, M2, X, Y)), by=[mul_apply(Q, M1, M2)])
        (X1, Y1), _ = l.obtain(-1)
        l.have(Exists([X, Y], mul_wit(Q, M2, M3, X, Y)), by=[mul_apply(Q, M2, M3)])
        (X2, Y2), _ = l.obtain(-1)
        X3 = add(X1, sub(X2, Y1))
        Y3 = add(sub(Y1, X2), Y2)
        # the new elements are each below an old one
        l.have(ForAll([y], Implies(Y3[y] > 0, Exists([x], And(X3[x] > 0, Q[x, y])))))
        with l:
            b = l.fix()
            l.intro()
            l.have(X1[b] >= 0, by=[is_mset.defn(X1)])
            l.have(X2[b] >= 0, by=[is_mset.defn(X2)])
            l.have(Y1[b] >= 0, by=[is_mset.defn(Y1)])
            l.have(
                Y3[b] == smt.If(Y1[b] >= X2[b], Y1[b] - X2[b], 0) + Y2[b],
                by=[add.defn(sub(Y1, X2), Y2), sub.defn(Y1, X2)],
            )

            def in_X3(c):
                return l.have(
                    X3[c] == X1[c] + smt.If(X2[c] >= Y1[c], X2[c] - Y1[c], 0),
                    by=[add.defn(X1, sub(X2, Y1)), sub.defn(X2, Y1)],
                )

            l.cases(Y1[b] > X2[b], Not(Y1[b] > X2[b]))
            # b came from Y1, below some c in X1
            l.have(Exists([x], And(X1[x] > 0, Q[x, b])), by=[])
            c, _ = l.obtain(-1)
            in_X3(c)
            l.have(X2[c] >= 0, by=[is_mset.defn(X2)])
            l.exists(c)
            l.auto()
            # b came from Y2, below some c in X2
            l.have(Exists([x], And(X2[x] > 0, Q[x, b])), by=[])
            c, _ = l.obtain(-1)
            in_X3(c)
            l.have(X1[c] >= 0, by=[is_mset.defn(X1)])
            l.cases(X2[c] > Y1[c], Not(X2[c] > Y1[c]))
            l.exists(c)
            l.auto()
            # c is in Y1, so below some d in X1
            l.have(Exists([x], And(X1[x] > 0, Q[x, c])), by=[])
            d, _ = l.obtain(-1)
            in_X3(d)
            l.have(X2[d] >= 0, by=[is_mset.defn(X2)])
            l.have(Y1[d] >= 0, by=[is_mset.defn(Y1)])
            l.exists(d)
            l.auto()

        def at(t):
            return [
                add.defn(X1, sub(X2, Y1)),
                add.defn(sub(Y1, X2), Y2),
                sub.defn(X2, Y1),
                sub.defn(Y1, X2),
                add.defn(sub(M1, X1), Y1),
                sub.defn(M1, X1),
                add.defn(sub(M2, X2), Y2),
                sub.defn(M2, X2),
                add.defn(sub(M1, X3), Y3),
                sub.defn(M1, X3),
                is_mset.defn(X1),
                is_mset.defn(X2),
                is_mset.defn(Y1),
                is_mset.defn(Y2),
            ]

        # X3 ⊆ M1, and M3 = (M1 - X3) + Y3, pointwise
        l.have(le(X3, M1))
        with l:
            b = l.fix()
            l.have(M2[b] == add(sub(M1, X1), Y1)[b], by=[])
            l.auto(by=at(b))
        l.have(ForAll([x], M3[x] == add(sub(M1, X3), Y3)[x]))
        with l:
            b = l.fix()
            l.have(M2[b] == add(sub(M1, X1), Y1)[b], by=[])
            l.have(M3[b] == add(sub(M2, X2), Y2)[b], by=[])
            l.auto(by=at(b))
        l.have(is_mset(M1), by=[mul_apply(Q, M1, M2)])
        l.have(Exists([X, Y], mul_wit(Q, M1, M3, X, Y)))
        with l:
            l.exists(X3, Y3)
            l.have(is_mset(X3), by=[is_mset_add(X1, sub(X2, Y1)), is_mset_sub(X2, Y1)])
            l.have(is_mset(Y3), by=[is_mset_add(sub(Y1, X2), Y2), is_mset_sub(Y1, X2)])
            l.have(nonempty(X3))
            with l:
                l.have(nonempty(X1), by=[])
                c, _ = l.obtain(-1)
                l.exists(c)
                l.auto(by=at(c))
            l.auto()
        l.auto(by=[mul_apply(Q, M1, M3)])

    # Lemma 2.5.6
    @kd.Theorem(
        ForAll(
            [R, M, N],
            AA.strict_order(R),
            is_mset(M),
            is_mset(N),
            mul(R)[M, N]
            == And(
                M != N,
                ForAll(
                    [y],
                    Implies(
                        sub(N, M)[y] > 0,
                        Exists([x], And(sub(M, N)[x] > 0, R[x, y])),
                    ),
                ),
            ),
        )
    )
    def mul_iff(l):
        Q, M1, M2 = l.fixes()
        l.intros()
        l.split()
        # ⇒: N - M = Y - X, M - N = X - Y; climb to a maximal element of X above y
        l.intro()
        l.have(M1 != M2, by=[mul_irrefl(Q, M1)])
        l.unfold(AA.strict_order, at=0)
        l.have(Exists([X, Y], mul_wit(Q, M1, M2, X, Y)), by=[mul_apply(Q, M1, M2)])
        (X1, Y1), _ = l.obtain(-1)

        def at(t):
            return [
                add.defn(sub(M1, X1), Y1),
                sub.defn(M1, X1),
                sub.defn(M1, M2),
                sub.defn(M2, M1),
                is_mset.defn(X1),
            ]

        l.split()
        l.auto()
        b = l.fix()
        l.intro()
        l.have(M2[b] == add(sub(M1, X1), Y1)[b], by=[])
        l.have(Y1[b] > X1[b], by=at(b))
        l.have(X1[b] >= 0, by=[is_mset.defn(X1)])
        l.have(Exists([x], And(X1[x] > 0, Q[x, b])), by=[])
        l.have(is_mset(X1), by=[])
        L1 = support(l, X1)
        Bx = Lambda([x], And(X1[x] > 0, Q[x, b]))
        l.have(
            Exists([m], And(Bx[m], ForAll([x], Implies(Bx[x], Not(Q[x, m]))))),
            by=[_beta(exists_maximal(Q, L1, Bx)), AA.strict_order.defn(Q)],
        )
        c, _ = l.obtain(-1)
        l.exists(c)
        # c is not in Y, else something in X is above c and b
        l.have(Not(Y1[c] >= X1[c]))
        with l:
            l.intro()
            l.have(Exists([x], And(X1[x] > 0, Q[x, c])), by=[])
            d, _ = l.obtain(-1)
            l.auto()
        l.have(M2[c] == add(sub(M1, X1), Y1)[c], by=[])
        l.auto(by=at(c))
        # ⇐: X = M - N and Y = N - M
        l.intro()
        X1, Y1 = sub(M1, M2), sub(M2, M1)
        l.have(nonempty(X1))
        with l:
            l.contra()
            l.have(ForAll([x], M1[x] <= M2[x]), by=[sub.defn(M1, M2)])
            l.have(Exists([x], M1[x] != M2[x]), by=[])
            b, _ = l.obtain(-1)
            l.have(Exists([x], And(X1[x] > 0, Q[x, b])), by=[sub.defn(M2, M1)])
            l.auto(by=[sub.defn(M1, M2)])
        l.have(M2 == add(sub(M1, X1), Y1))
        with l:
            l.have(ForAll([x], M2[x] == add(sub(M1, X1), Y1)[x]))
            with l:
                b = l.fix()
                l.have(M1[b] >= 0, by=[is_mset.defn(M1)])
                l.have(M2[b] >= 0, by=[is_mset.defn(M2)])
                l.auto(
                    by=[
                        add.defn(sub(M1, X1), Y1),
                        sub.defn(M1, X1),
                        sub.defn(M1, M2),
                        sub.defn(M2, M1),
                    ]
                )
            l.auto()
        l.have(Exists([X, Y], mul_wit(Q, M1, M2, X, Y)))
        with l:
            l.exists(X1, Y1)
            l.auto(
                by=[
                    is_mset_sub(M1, M2),
                    is_mset_sub(M2, M1),
                    sub.defn(M1, M2),
                    is_mset.defn(M1),
                    is_mset.defn(M2),
                ]
            )
        l.auto(by=[mul_apply(Q, M1, M2)])

    return Multiset(
        MSet,
        is_mset,
        add,
        sub,
        single,
        empty,
        is_mset_add,
        is_mset_sub,
        is_mset_single,
        mset_induct,
        exists_maximal,
        mul,
        mul_apply,
        mul_irrefl,
        mul_trans,
        mul_iff,
    )


class MultisetWF(NamedTuple):
    strict_order_mul: kd.Proof
    mult1: smt.FuncDeclRef
    mult1_apply: kd.Proof
    mult1_add_single: kd.Proof
    terminating_mult1: kd.Proof
    plus_mult1_of_mul: kd.Proof
    terminating_mul_iff: kd.Proof


@functools.cache
def multiset_wf(A: smt.SortRef) -> MultisetWF:
    """The multiset order on ``Array(A, Int)`` as a relation: strict order and
    termination (Theorem 2.5.5)."""
    MS, AA, WA = multiset(A), ars(A), wf(A)
    MSet = MS.MSet
    AM, WM = ars(MSet), wf(MSet)
    is_mset, add, sub, single, empty = MS.is_mset, MS.add, MS.sub, MS.single, MS.empty
    is_mset_add, is_mset_sub, is_mset_single = (
        MS.is_mset_add,
        MS.is_mset_sub,
        MS.is_mset_single,
    )
    mset_induct, mul, mul_apply = MS.mset_induct, MS.mul, MS.mul_apply
    mul_irrefl, mul_trans = MS.mul_irrefl, MS.mul_trans
    R = smt.Const("R", AA.Rel)
    M, N, X, Y = smt.Consts("M N X Y", MSet)
    x, y, a = smt.Consts("x y a", A)
    L = smt.Const("L", smt.SeqSort(A))
    k = smt.Int("k")

    def support(l, M1):
        """Obtain a support list of the multiset M1 (is_mset(M1) in context)."""
        l.have(Exists([L], supported(M1, L)), by=[is_mset.defn(M1)])
        L1, _ = l.obtain(-1)
        return L1

    def mul_wit(Q, M1, N1, X1, Y1):
        return And(
            is_mset(X1),
            is_mset(Y1),
            nonempty(X1),
            le(X1, M1),
            N1 == add(sub(M1, X1), Y1),
            ForAll([y], Implies(Y1[y] > 0, Exists([x], And(X1[x] > 0, Q[x, y])))),
        )

    @kd.Theorem(ForAll([R], AA.strict_order(R), AM.strict_order(mul(R))))
    def strict_order_mul(l):
        l.fix()
        l.intro()
        l.unfold(AM.strict_order)
        l.auto(by=[mul_irrefl, mul_trans])

    @kd.Theorem(ForAll([M, N], ForAll([x], M[x] == N[x]), M == N))
    def mset_ext(l):
        M1, M2 = l.fixes()
        l.intro()
        l.auto()

    def ext(l, lhs, rhs, by):
        """Prove the multisets lhs and rhs equal pointwise."""
        l.have(ForAll([x], lhs[x] == rhs[x]))
        with l:
            l.fix()
            l.auto(by=by)
        l.have(lhs == rhs, by=[mset_ext(lhs, rhs)])

    def name(l, body):
        """A fresh multiset K with K[x] == body(x)."""
        l.have(Exists([X], ForAll([x], X[x] == body(x))))
        with l:
            l.exists(Lambda([x], body(x)))
            l.auto()
        K, _ = l.obtain(-1)
        return K

    def below(Q, b, K):
        return ForAll([y], Implies(K[y] > 0, Q[b, y]))

    # One step: replace an element a by finitely many elements below it.
    mult1 = kd.define(
        "mult1",
        [R],
        Lambda(
            [M, N],
            Exists(
                [X, a, Y],
                And(
                    is_mset(X),
                    is_mset(Y),
                    M == add(X, single(a)),
                    N == add(X, Y),
                    below(R, a, Y),
                ),
            ),
        ),
    )

    def mult1_wit(Q, M1, N1, X1, b, Y1):
        return And(
            is_mset(X1),
            is_mset(Y1),
            M1 == add(X1, single(b)),
            N1 == add(X1, Y1),
            below(Q, b, Y1),
        )

    @kd.Theorem(
        ForAll(
            [R, M, N], mult1(R)[M, N] == Exists([X, a, Y], mult1_wit(R, M, N, X, a, Y))
        )
    )
    def mult1_apply(l):
        Q, M1, M2 = l.fixes()
        l.unfold(mult1)
        l.auto()

    @kd.Theorem(ForAll([R, M, N], mult1(R)[M, N], And(is_mset(M), is_mset(N))))
    def is_mset_of_mult1(l):
        Q, M1, M2 = l.fixes()
        l.intro()
        l.have(
            Exists([X, a, Y], mult1_wit(Q, M1, M2, X, a, Y)),
            by=[mult1_apply(Q, M1, M2)],
        )
        (X1, b, Y1), _ = l.obtain(-1)
        l.auto(by=[is_mset_add(X1, single(b)), is_mset_add(X1, Y1), is_mset_single(b)])

    # A step down from M + {a} either steps down from M or replaces this a.
    @kd.Theorem(
        ForAll(
            [R, M, a, N],
            is_mset(M),
            mult1(R)[add(M, single(a)), N],
            Or(
                Exists([X], And(mult1(R)[M, X], N == add(X, single(a)))),
                Exists([Y], And(is_mset(Y), below(R, a, Y), N == add(M, Y))),
            ),
        )
    )
    def mult1_add_single(l):
        Q, M1, b, M2 = l.fixes()
        l.intros()
        l.have(
            Exists([X, a, Y], mult1_wit(Q, add(M1, single(b)), M2, X, a, Y)),
            by=[mult1_apply(Q, add(M1, single(b)), M2)],
        )
        (X1, c, Y1), _ = l.obtain(-1)
        defs = [
            add.defn(M1, single(b)),
            add.defn(X1, single(c)),
            single.defn(b),
            single.defn(c),
        ]
        l.have(ForAll([x], M1[x] + single(b)[x] == X1[x] + single(c)[x]))
        with l:
            d = l.fix()
            l.have(add(M1, single(b))[d] == add(X1, single(c))[d], by=[])
            l.auto(by=defs)
        l.cases(b == c, b != c)
        # the same element: M1 = X1
        ext(l, M1, X1, by=[single.defn(b), single.defn(c)])
        l.auto()
        # different elements: M1 = M3 + {c} and X1 = M3 + {b}
        M3 = sub(X1, single(b))
        sdefs = [
            sub.defn(X1, single(b)),
            single.defn(b),
            single.defn(c),
            is_mset.defn(X1),
            is_mset.defn(M1),
        ]
        ext(l, M1, add(M3, single(c)), by=[add.defn(M3, single(c))] + sdefs)
        ext(l, X1, add(M3, single(b)), by=[add.defn(M3, single(b))] + sdefs)
        l.have(is_mset(M3), by=[is_mset_sub(X1, single(b)), is_mset_single(b)])
        l.have(mult1(Q)[M1, add(M3, Y1)])
        with l:
            l.have(Exists([X, a, Y], mult1_wit(Q, M1, add(M3, Y1), X, a, Y)))
            with l:
                l.exists(M3, c, Y1)
                l.auto()
            l.auto(by=[mult1_apply(Q, M1, add(M3, Y1))])
        ext(
            l,
            M2,
            add(add(M3, Y1), single(b)),
            by=[
                add.defn(add(M3, Y1), single(b)),
                add.defn(M3, Y1),
                add.defn(X1, Y1),
                add.defn(M3, single(b)),
            ],
        )
        l.auto()

    # Every multiset is accessible for mult1 (Nipkow's proof in Isabelle's
    # Multiset theory), by multiset induction, well-founded induction on the
    # new element and accessible-part induction.
    @kd.Theorem(
        ForAll(
            [R, M, a],
            is_mset(M),
            WM.acc(mult1(R), M),
            ForAll(
                [y],
                Implies(
                    R[a, y],
                    ForAll(
                        [N],
                        Implies(
                            And(WM.acc(mult1(R), N), is_mset(N)),
                            WM.acc(mult1(R), add(N, single(y))),
                        ),
                    ),
                ),
            ),
            ForAll([N], Implies(mult1(R)[M, N], WM.acc(mult1(R), add(N, single(a))))),
            WM.acc(mult1(R), add(M, single(a))),
        )
    )
    def acc_add_single_of_step(l):
        Q, M1, b = l.fixes()
        _, _, wf_hyp, acc_hyp = l.intros()
        S1 = mult1(Q)
        l.have(ForAll([N], Implies(S1[add(M1, single(b)), N], WM.acc(S1, N))))
        with l:
            M2 = l.fix()
            l.intro()
            l.have(
                Or(
                    Exists([X], And(S1[M1, X], M2 == add(X, single(b)))),
                    Exists([Y], And(is_mset(Y), below(Q, b, Y), M2 == add(M1, Y))),
                ),
                by=[mult1_add_single(Q, M1, b, M2)],
            )
            l.cases(
                Exists([X], And(S1[M1, X], M2 == add(X, single(b)))),
                Not(Exists([X], And(S1[M1, X], M2 == add(X, single(b))))),
            )
            l.have(Exists([X], And(S1[M1, X], M2 == add(X, single(b)))), by=[])
            M3, _ = l.obtain(-1)
            l.specialize(acc_hyp, M3)
            l.auto()
            # M2 = M1 + Y with Y below b: induction on Y
            l.have(
                Exists([Y], And(is_mset(Y), below(Q, b, Y), M2 == add(M1, Y))), by=[]
            )
            Y1, _ = l.obtain(-1)

            def PY(K):
                return Implies(below(Q, b, K), WM.acc(S1, add(M1, K)))

            l.have(PY(empty))
            with l:
                l.intro()
                ext(l, add(M1, empty), M1, by=[add.defn(M1, empty)])
                l.auto()
            l.have(
                ForAll([X, a], Implies(And(is_mset(X), PY(X)), PY(add(X, single(a)))))
            )
            with l:
                X1, c = l.fixes()
                l.intros()
                l.have(
                    below(Q, b, X1),
                    by=[add.defn(X1, single(c)), single.defn(c), is_mset.defn(X1)],
                )
                l.have(
                    Q[b, c],
                    by=[add.defn(X1, single(c)), single.defn(c), is_mset.defn(X1)],
                )
                l.have(WM.acc(S1, add(M1, X1)), by=[])
                l.have(is_mset(add(M1, X1)), by=[is_mset_add(M1, X1)])
                l.specialize(wf_hyp, c)
                l.have(WM.acc(S1, add(add(M1, X1), single(c))), by=[])
                ext(
                    l,
                    add(M1, add(X1, single(c))),
                    add(add(M1, X1), single(c)),
                    by=[
                        add.defn(M1, add(X1, single(c))),
                        add.defn(add(M1, X1), single(c)),
                        add.defn(M1, X1),
                        add.defn(X1, single(c)),
                    ],
                )
                l.auto()
            l.have(
                ForAll([X], Implies(is_mset(X), PY(X))),
                by=[_beta(mset_induct(Lambda([X], PY(X))))],
            )
            l.specialize(-1, Y1)
            l.auto()
        l.auto(by=[WM.acc_intro(S1, add(M1, single(b)))])

    @kd.Theorem(
        ForAll(
            [R, a],
            ForAll(
                [y],
                Implies(
                    R[a, y],
                    ForAll(
                        [N],
                        Implies(
                            And(WM.acc(mult1(R), N), is_mset(N)),
                            WM.acc(mult1(R), add(N, single(y))),
                        ),
                    ),
                ),
            ),
            ForAll(
                [M],
                Implies(
                    And(WM.acc(mult1(R), M), is_mset(M)),
                    WM.acc(mult1(R), add(M, single(a))),
                ),
            ),
        )
    )
    def acc_add_single(l):
        Q, b = l.fixes()
        l.intro()
        S1 = mult1(Q)
        M1 = l.fix()
        l.intro()

        # induction over the accessible part, carrying accessibility along
        def P2(t):
            return Implies(
                is_mset(t), And(WM.acc(S1, t), WM.acc(S1, add(t, single(b))))
            )

        P2s = smt.Const("P2", smt.ArraySort(MSet, smt.BoolSort()))
        l.have(Exists([P2s], ForAll([M], P2s[M] == P2(M))))
        with l:
            l.exists(Lambda([M], P2(M)))
            l.auto()
        P3, hP3 = l.obtain(-1)
        l.have(ForAll([M], Implies(ForAll([N], Implies(S1[M, N], P3[N])), P3[M])))
        with l:
            M2 = l.fix()
            ih = l.intro()
            l.have(P3[M2] == P2(M2), by=[])
            l.have(P2(M2))
            with l:
                l.intro()
                l.have(ForAll([N], Implies(S1[M2, N], WM.acc(S1, N))))
                with l:
                    M3 = l.fix()
                    l.intro()
                    l.specialize(ih, M3)
                    l.have(P3[M3] == P2(M3), by=[])
                    l.auto(by=[is_mset_of_mult1(Q, M2, M3)])
                l.have(WM.acc(S1, M2), by=[WM.acc_intro(S1, M2)])
                l.have(ForAll([N], Implies(S1[M2, N], WM.acc(S1, add(N, single(b))))))
                with l:
                    M3 = l.fix()
                    l.intro()
                    l.specialize(ih, M3)
                    l.have(P3[M3] == P2(M3), by=[])
                    l.auto(by=[is_mset_of_mult1(Q, M2, M3)])
                l.auto(by=[acc_add_single_of_step(Q, M2, b)])
            l.auto()
        l.have(WM.acc(S1, M1), by=[])
        l.unfold(WM.acc, at=-1)
        l.specialize(-1, P3)
        l.have(P3[M1] == P2(M1), by=[])
        l.auto()

    # Theorem 2.5.5, the core: mult1 terminates if R does.
    @kd.Theorem(ForAll([R], WA.terminating(R), WM.terminating(mult1(R))))
    def terminating_mult1(l):
        Q = l.fix()
        l.intro()
        S1 = mult1(Q)
        l.have(WA.wfi(Q), by=[WA.wfi_of_terminating(Q)])

        def Pa(c):
            return ForAll(
                [M],
                Implies(And(WM.acc(S1, M), is_mset(M)), WM.acc(S1, add(M, single(c)))),
            )

        # every element can be added, by WFI on R
        l.have(ForAll([a], Implies(ForAll([y], Implies(Q[a, y], Pa(y))), Pa(a))))
        with l:
            b = l.fix()
            l.intro()
            l.auto(by=[acc_add_single(Q, b)])
        l.have(ForAll([a], Pa(a)), by=[_beta(WA.wfi_elim(Q, Lambda([a], Pa(a))))])
        # every multiset is accessible, by multiset induction
        l.have(WM.acc(S1, empty))
        with l:
            l.have(ForAll([N], Implies(S1[empty, N], WM.acc(S1, N))))
            with l:
                M2 = l.fix()
                l.intro()
                l.have(
                    Exists([X, a, Y], mult1_wit(Q, empty, M2, X, a, Y)),
                    by=[mult1_apply(Q, empty, M2)],
                )
                (X1, b, Y1), _ = l.obtain(-1)
                l.have(empty[b] == add(X1, single(b))[b], by=[])
                l.auto(by=[add.defn(X1, single(b)), single.defn(b), is_mset.defn(X1)])
            l.auto(by=[WM.acc_intro(S1, empty)])
        l.have(
            ForAll(
                [X, a],
                Implies(And(is_mset(X), WM.acc(S1, X)), WM.acc(S1, add(X, single(a)))),
            ),
            by=[],
        )
        l.have(
            ForAll([X], Implies(is_mset(X), WM.acc(S1, X))),
            by=[_beta(mset_induct(Lambda([X], WM.acc(S1, X))))],
        )
        # other arrays have no successors
        l.have(ForAll([M], WM.acc(S1, M)))
        with l:
            M1 = l.fix()
            l.cases(is_mset(M1), Not(is_mset(M1)))
            l.auto()
            l.have(
                ForAll([N], Implies(S1[M1, N], WM.acc(S1, N))), by=[is_mset_of_mult1]
            )
            l.auto(by=[WM.acc_intro(S1, M1)])
        l.have(WM.wfi(S1), by=[WM.wfi_of_acc(S1)])
        l.auto(by=[WM.terminating_of_wfi(S1)])

    # mul is contained in mult1⁺: remove the elements of J one at a time
    # (Isabelle's one_step_implies_mult), by multiset induction on J.
    I, K = smt.Consts("I K", MSet)

    def PJ(Q, J):  # J must not be the binders I K
        return Implies(
            nonempty(J),
            ForAll(
                [I, K],
                Implies(
                    And(
                        is_mset(I),
                        is_mset(K),
                        ForAll(
                            [y], Implies(K[y] > 0, Exists([x], And(J[x] > 0, Q[x, y])))
                        ),
                    ),
                    AM.plus(mult1(Q))[add(I, J), add(I, K)],
                ),
            ),
        )

    @kd.Theorem(ForAll([R, X], is_mset(X), PJ(R, X)))
    def plus_mult1_of_below(l):
        Q, J0 = l.fixes()
        l.intro()
        S1 = mult1(Q)
        l.have(PJ(Q, empty), by=[])
        l.have(
            ForAll([M, a], Implies(And(is_mset(M), PJ(Q, M)), PJ(Q, add(M, single(a)))))
        )
        with l:
            J1, b = l.fixes()
            l.intros()
            J2 = add(J1, single(b))
            I1, K = l.fixes()
            l.intro()
            jdefs = [add.defn(J1, single(b)), single.defn(b), is_mset.defn(J1)]
            # split K into the elements below b and the rest
            K1 = name(l, lambda t: smt.If(Q[b, t], K[t], 0))
            K2 = name(l, lambda t: smt.If(Q[b, t], 0, K[t]))
            Lk = support(l, K)
            l.have(is_mset(K1))
            with l:
                l.unfold(is_mset)
                l.split()
                l.auto(by=[is_mset.defn(K)])
                l.exists(Lk)
                l.auto()
            l.have(is_mset(K2))
            with l:
                l.unfold(is_mset)
                l.split()
                l.auto(by=[is_mset.defn(K)])
                l.exists(Lk)
                l.auto()
            l.cases(nonempty(J1), Not(nonempty(J1)))
            # J1 nonempty: induction for (I1 + {b}, K2), then one step with K1
            I2 = add(I1, single(b))
            l.have(is_mset(I2), by=[is_mset_add(I1, single(b)), is_mset_single(b)])
            l.have(
                ForAll([y], Implies(K2[y] > 0, Exists([x], And(J1[x] > 0, Q[x, y]))))
            )
            with l:
                c = l.fix()
                l.intro()
                l.have(Exists([x], And(J2[x] > 0, Q[x, c])), by=[])
                d, _ = l.obtain(-1)
                l.exists(d)
                l.auto(by=jdefs)
            l.have(AM.plus(S1)[add(I2, J1), add(I2, K2)], by=[])
            ext(
                l,
                add(I2, J1),
                add(I1, J2),
                by=[add.defn(I2, J1), add.defn(I1, J2), add.defn(I1, single(b))]
                + jdefs,
            )
            l.have(S1[add(I2, K2), add(I1, K)])
            with l:
                l.have(
                    Exists([X, a, Y], mult1_wit(Q, add(I2, K2), add(I1, K), X, a, Y))
                )
                with l:
                    l.exists(add(I1, K2), b, K1)
                    ext(
                        l,
                        add(I2, K2),
                        add(add(I1, K2), single(b)),
                        by=[
                            add.defn(I2, K2),
                            add.defn(add(I1, K2), single(b)),
                            add.defn(I1, K2),
                            add.defn(I1, single(b)),
                        ],
                    )
                    ext(
                        l,
                        add(I1, K),
                        add(add(I1, K2), K1),
                        by=[
                            add.defn(I1, K),
                            add.defn(add(I1, K2), K1),
                            add.defn(I1, K2),
                        ],
                    )
                    l.auto(by=[is_mset_add(I1, K2)])
                l.auto(by=[mult1_apply(Q, add(I2, K2), add(I1, K))])
            l.auto(by=[AM.plus_snoc(S1, add(I1, J2), add(I2, K2), add(I1, K))])
            # J1 empty: everything in K is below b, one step
            ext(l, J2, single(b), by=jdefs)
            l.have(below(Q, b, K))
            with l:
                c = l.fix()
                l.intro()
                l.have(Exists([x], And(J2[x] > 0, Q[x, c])), by=[])
                d, _ = l.obtain(-1)
                l.auto(by=[single.defn(b)])
            l.have(S1[add(I1, J2), add(I1, K)])
            with l:
                l.have(
                    Exists([X, a, Y], mult1_wit(Q, add(I1, J2), add(I1, K), X, a, Y))
                )
                with l:
                    l.exists(I1, b, K)
                    l.auto()
                l.auto(by=[mult1_apply(Q, add(I1, J2), add(I1, K))])
            l.auto(by=[AM.plus_of_rel(S1, add(I1, J2), add(I1, K))])
        l.have(
            ForAll([M], Implies(is_mset(M), PJ(Q, M))),
            by=[_beta(mset_induct(Lambda([M], PJ(Q, M))))],
        )
        l.specialize(-1, J0)
        l.auto()

    @kd.Theorem(ForAll([R, M, N], mul(R)[M, N], AM.plus(mult1(R))[M, N]))
    def plus_mult1_of_mul(l):
        Q, M1, M2 = l.fixes()
        l.intro()
        l.have(is_mset(M1), by=[mul_apply(Q, M1, M2)])
        l.have(Exists([X, Y], mul_wit(Q, M1, M2, X, Y)), by=[mul_apply(Q, M1, M2)])
        (X1, Y1), _ = l.obtain(-1)
        I1 = sub(M1, X1)
        ext(l, M1, add(I1, X1), by=[add.defn(I1, X1), sub.defn(M1, X1)])
        l.have(is_mset(I1), by=[is_mset_sub(M1, X1)])
        l.have(PJ(Q, X1), by=[plus_mult1_of_below(Q, X1)])
        l.auto()

    # Theorem 2.5.5
    @kd.Theorem(ForAll([R], WM.terminating(mul(R)) == WA.terminating(R)))
    def terminating_mul_iff(l):
        Q = l.fix()
        l.split()
        # ⇒: a descending chain gives a chain of singletons
        l.intro()
        l.unfold(WA.terminating)
        As = l.fix()
        l.contra()
        sing = Lambda([k], single(As[k]))
        l.have(WM.chain(mul(Q), sing))
        with l:
            l.unfold(WM.chain)
            i1 = l.fix()
            l.intro()
            b, c = As[i1], As[i1 + 1]
            l.have(Q[b, c], by=[WA.chain.defn(Q, As)])
            l.have(Exists([X, Y], mul_wit(Q, single(b), single(c), X, Y)))
            with l:
                l.exists(single(b), single(c))
                ext(
                    l,
                    single(c),
                    add(sub(single(b), single(b)), single(c)),
                    by=[
                        add.defn(sub(single(b), single(b)), single(c)),
                        sub.defn(single(b), single(b)),
                        single.defn(b),
                        single.defn(c),
                    ],
                )
                l.have(single(b)[b] > 0, by=[single.defn(b)])
                l.auto(by=[is_mset_single(b), is_mset_single(c), single.defn(c)])
            l.auto(by=[mul_apply(Q, single(b), single(c)), is_mset_single(b)])
        l.auto(by=[WM.terminating.defn(mul(Q))])
        # ⇐ via mult1⁺
        l.intro()
        l.have(
            WM.terminating(AM.plus(mult1(Q))),
            by=[terminating_mult1(Q), WM.terminating_plus(mult1(Q))],
        )
        l.unfold(WM.terminating)
        Ms = l.fix()
        l.contra()
        l.have(WM.chain(AM.plus(mult1(Q)), Ms))
        with l:
            l.unfold(WM.chain)
            i1 = l.fix()
            l.intro()
            l.have(mul(Q)[Ms[i1], Ms[i1 + 1]], by=[WM.chain.defn(mul(Q), Ms)])
            l.auto(by=[plus_mult1_of_mul(Q, Ms[i1], Ms[i1 + 1])])
        l.auto(by=[WM.terminating.defn(AM.plus(mult1(Q)))])

    return MultisetWF(
        strict_order_mul,
        mult1,
        mult1_apply,
        mult1_add_single,
        terminating_mult1,
        plus_mult1_of_mul,
        terminating_mul_iff,
    )
