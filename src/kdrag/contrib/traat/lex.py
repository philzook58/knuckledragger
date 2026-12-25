"""
Lexicographic orders (TRAAT §2.4): the lexicographic product of two
relations, and the left-to-right and length-first orders on sequences.
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.contrib.traat.ars import ars
from kdrag.contrib.traat.wf import _beta, wf
from kdrag.smt import And, ForAll, Implies, Lambda, Not, Or


class ProdLex(NamedTuple):
    Pair: smt.DatatypeSortRef
    pair: smt.FuncDeclRef
    prod_lex: smt.FuncDeclRef
    strict_order_prod_lex: kd.Proof
    terminating_prod_lex: kd.Proof


@functools.cache
def prod_lex(A: smt.SortRef, B: smt.SortRef) -> ProdLex:
    """The lexicographic product on ``A × B`` (Lemma 2.4.1, Theorem 2.4.2)."""
    AA, AB = ars(A), ars(B)
    WA, WB = wf(A), wf(B)
    Pair, pair, (fst, snd) = smt.TupleSort(f"Pair_{A}_{B}", [A, B])
    AP, WP = ars(Pair), wf(Pair)
    RA = smt.Const("RA", AA.Rel)
    RB = smt.Const("RB", AB.Rel)
    p, q = smt.Consts("p q", Pair)
    a, a2 = smt.Consts("a a2", A)
    b, b2 = smt.Consts("b b2", B)

    prod_lex = kd.define(
        "prod_lex",
        [RA, RB],
        Lambda(
            [p, q],
            Or(RA[fst(p), fst(q)], And(fst(p) == fst(q), RB[snd(p), snd(q)])),
        ),
    )

    # Lemma 2.4.1
    @kd.Theorem(
        ForAll(
            [RA, RB],
            AA.strict_order(RA),
            AB.strict_order(RB),
            AP.strict_order(prod_lex(RA, RB)),
        )
    )
    def strict_order_prod_lex(l):
        QA, QB = l.fixes()
        l.intros()
        l.unfold(AA.strict_order, at=0)
        l.unfold(AB.strict_order, at=1)
        l.unfold(AP.strict_order)
        l.unfold(prod_lex)
        l.auto()

    # Theorem 2.4.2, by well-founded induction on the first component and then
    # on the second (Exercise 2.10).
    @kd.Theorem(
        ForAll(
            [RA, RB],
            WA.terminating(RA),
            WB.terminating(RB),
            WP.terminating(prod_lex(RA, RB)),
        )
    )
    def terminating_prod_lex(l):
        QA, QB = l.fixes()
        l.intros()
        L = prod_lex(QA, QB)
        l.have(WA.wfi(QA), by=[WA.wfi_of_terminating(QA)])
        l.have(WB.wfi(QB), by=[WB.wfi_of_terminating(QB)])
        l.have(WP.wfi(L))
        with l:
            l.unfold(WP.wfi)
            P = l.fix()
            l.intro()
            # every pair below (c, d) satisfies P
            l.have(ForAll([a], ForAll([b], P[pair(a, b)])))
            with l:

                def Pa(c):  # c must not be the binder b
                    return ForAll([b], P[pair(c, b)])

                l.have(
                    ForAll(
                        [a], Implies(ForAll([a2], Implies(QA[a, a2], Pa(a2))), Pa(a))
                    )
                )
                with l:
                    c = l.fix()
                    iha = l.intro()

                    def Pb(d):
                        return P[pair(c, d)]

                    l.have(
                        ForAll(
                            [b],
                            Implies(ForAll([b2], Implies(QB[b, b2], Pb(b2))), Pb(b)),
                        )
                    )
                    with l:
                        d = l.fix()
                        ihb = l.intro()
                        # closure of P at (c, d)
                        l.have(ForAll([q], Implies(L[pair(c, d), q], P[q])))
                        with l:
                            e = l.fix()
                            l.intro()
                            l.have(
                                Or(QA[c, fst(e)], And(c == fst(e), QB[d, snd(e)])),
                                by=[prod_lex.defn(QA, QB)],
                            )
                            l.have(e == pair(fst(e), snd(e)), by=[])
                            l.cases(QA[c, fst(e)], Not(QA[c, fst(e)]))
                            l.specialize(iha, fst(e))
                            l.auto()
                            l.specialize(ihb, snd(e))
                            l.auto()
                        l.auto()
                    l.have(
                        ForAll([b], Pb(b)),
                        by=[_beta(WB.wfi_elim(QB, Lambda([b], Pb(b))))],
                    )
                    l.auto()
                l.auto(by=[_beta(WA.wfi_elim(QA, Lambda([a], Pa(a))))])
            e = l.fix()
            l.have(e == pair(fst(e), snd(e)), by=[])
            l.auto()
        l.auto(by=[WP.terminating_of_wfi(L)])

    return ProdLex(Pair, pair, prod_lex, strict_order_prod_lex, terminating_prod_lex)


class SeqLex(NamedTuple):
    lex: smt.FuncDeclRef
    lex_irrefl: kd.Proof
    lex_trans: kd.Proof
    strict_order_lex: kd.Proof
    shortlex: smt.FuncDeclRef
    strict_order_shortlex: kd.Proof
    terminating_shortlex: kd.Proof


@functools.cache
def seq_lex(A: smt.SortRef) -> SeqLex:
    """Lexicographic orders on ``Seq(A)`` (Lemmas 2.4.3 and 2.4.4)."""
    AA, WA = ars(A), wf(A)
    S = smt.SeqSort(A)
    AS, WS = ars(S), wf(S)
    R = smt.Const("R", AA.Rel)
    u, v, w = smt.Consts("u v w", S)
    a, a2 = smt.Consts("a a2", A)
    n = smt.Int("n")
    P = smt.Const("P", smt.ArraySort(S, smt.BoolSort()))
    Len = smt.Length

    def tl(s):
        return smt.Extract(s, 1, Len(s) - 1)

    def cons(h, t):
        return smt.Concat(smt.Unit(h), t)

    # >Lex: a proper prefix is smaller, otherwise compare at the first difference
    lex = smt.Function("lex", AA.Rel, S, S, smt.BoolSort())
    lex = kd.define(
        "lex",
        [R, u, v],
        smt.If(
            Len(u) == 0,
            False,
            smt.If(
                Len(v) == 0,
                True,
                Or(R[u[0], v[0]], And(u[0] == v[0], lex(R, tl(u), tl(v)))),
            ),
        ),
    )

    @kd.Theorem(ForAll([u], Len(u) > 0, u == cons(u[0], tl(u))))
    def seq_eta(l):
        l.fix()
        l.intro()
        l.auto()

    @kd.Theorem(ForAll([R], ForAll([a], Not(R[a, a])), ForAll([u], Not(lex(R, u, u)))))
    def lex_irrefl(l):
        Q = l.fix()
        l.intro()
        s = l.fix()
        l.induct(s)
        l.auto(by=[lex.defn])
        h, t = l.fixes()
        l.intro()
        l.auto(by=[lex.defn(Q, cons(h, t), cons(h, t))])

    @kd.Theorem(
        ForAll(
            [R],
            ForAll(
                [a, a2, smt.Const("a3", A)],
                Implies(
                    And(R[a, a2], R[a2, smt.Const("a3", A)]), R[a, smt.Const("a3", A)]
                ),
            ),
            ForAll(
                [u],
                ForAll([v, w], Implies(And(lex(R, u, v), lex(R, v, w)), lex(R, u, w))),
            ),
        )
    )
    def lex_trans(l):
        Q = l.fix()
        l.intro()
        s = l.fix()
        l.induct(s)
        l.auto(by=[lex.defn])
        h, t = l.fixes()
        ih = l.intro()
        s2, s3 = l.fixes()
        l.intro()
        l.cases(Or(Len(s2) == 0, Len(s3) == 0), And(Len(s2) > 0, Len(s3) > 0))
        l.auto(
            by=[
                lex.defn(Q, cons(h, t), s2),
                lex.defn(Q, s2, s3),
                lex.defn(Q, cons(h, t), s3),
            ]
        )
        # compare heads, using the induction hypothesis on the tails
        l.specialize(ih, tl(s2), tl(s3))
        l.auto(
            by=[
                lex.defn(Q, cons(h, t), s2),
                lex.defn(Q, s2, s3),
                lex.defn(Q, cons(h, t), s3),
            ]
        )

    # Lemma 2.4.4
    @kd.Theorem(
        ForAll([R], AA.strict_order(R), AS.strict_order(Lambda([u, v], lex(R, u, v))))
    )
    def strict_order_lex(l):
        Q = l.fix()
        l.intro()
        l.unfold(AA.strict_order, at=0)
        l.unfold(AS.strict_order)
        l.auto(by=[lex_irrefl(Q), lex_trans(Q)])

    # >*lex: longer sequences are bigger; equal lengths compare by lex
    shortlex = kd.define(
        "shortlex",
        [R],
        Lambda([u, v], Or(Len(u) > Len(v), And(Len(u) == Len(v), lex(R, u, v)))),
    )

    # Lemma 2.4.3, strict order
    @kd.Theorem(ForAll([R], AA.strict_order(R), AS.strict_order(shortlex(R))))
    def strict_order_shortlex(l):
        Q = l.fix()
        l.intro()
        l.unfold(AA.strict_order, at=0)
        l.unfold(AS.strict_order)
        l.unfold(shortlex)
        l.auto(by=[lex_irrefl(Q), lex_trans(Q)])

    def closed_at(Q, P1, k):
        """P1 is closed under lex on sequences of length k."""
        return ForAll(
            [u],
            Implies(
                And(
                    Len(u) == k,
                    ForAll([v], Implies(And(Len(v) == k, lex(Q, u, v)), P1[v])),
                ),
                P1[u],
            ),
        )

    # Well-founded induction for lex on sequences of one length, by induction
    # on the length: compare heads by WFI on R, then tails by the hypothesis.
    @kd.Theorem(
        ForAll(
            [R],
            WA.wfi(R),
            ForAll(
                [n],
                n >= 0,
                ForAll(
                    [P], closed_at(R, P, n), ForAll([u], Implies(Len(u) == n, P[u]))
                ),
            ),
        )
    )
    def _wfi_lex_len(l):
        Q = l.fix()
        l.intro()
        n1 = l.fix()
        l.intro()
        l.induct(n1, using=int_.induct_nat)
        # length 0: nothing is below
        P1 = l.fix()
        hc = l.intro()
        s = l.fix()
        l.intro()
        l.specialize(hc, s)
        l.auto(by=[lex.defn])
        # length n2 + 1
        n2 = l.fix()
        _, ih = l.intros()
        P1 = l.fix()
        hc = l.intro()

        def H(c):  # c must not be the binder w
            return ForAll([w], Implies(Len(w) == n2, P1[cons(c, w)]))

        l.have(ForAll([a], Implies(ForAll([a2], Implies(Q[a, a2], H(a2))), H(a))))
        with l:
            c = l.fix()
            iha = l.intro()
            # the tails below a fixed head c
            l.specialize(ih, Lambda([w], P1[cons(c, w)]))
            l.have(Implies(closed_at(Q, Lambda([w], P1[cons(c, w)]), n2), H(c)), by=[])
            l.have(closed_at(Q, Lambda([w], P1[cons(c, w)]), n2))
            with l:
                t = l.fix()
                l.intro()
                l.have(
                    ForAll(
                        [v], Implies(And(Len(v) == n2, lex(Q, t, v)), P1[cons(c, v)])
                    ),
                    by=[],
                )
                l.have(
                    ForAll(
                        [v],
                        Implies(And(Len(v) == n2 + 1, lex(Q, cons(c, t), v)), P1[v]),
                    )
                )
                with l:
                    v1 = l.fix()
                    l.intro()
                    l.have(v1 == cons(v1[0], tl(v1)), by=[seq_eta(v1)])
                    l.have(
                        Or(Q[c, v1[0]], And(c == v1[0], lex(Q, t, tl(v1)))),
                        by=[lex.defn(Q, cons(c, t), v1)],
                    )
                    l.cases(Q[c, v1[0]], Not(Q[c, v1[0]]))
                    l.specialize(iha, v1[0])
                    l.auto()
                    l.auto()
                l.specialize(hc, cons(c, t))
                l.auto()
            l.auto()
        l.have(ForAll([a], H(a)), by=[_beta(WA.wfi_elim(Q, Lambda([a], H(a))))])
        s = l.fix()
        l.intro()
        l.have(s == cons(s[0], tl(s)), by=[seq_eta(s)])
        l.specialize(ForAll([a], H(a)), s[0])
        l.auto()
        l.auto()

    @kd.Theorem(
        ForAll(
            [R, n, P],
            WA.wfi(R),
            n >= 0,
            closed_at(R, P, n),
            ForAll([u], Implies(Len(u) == n, P[u])),
        )
    )
    def wfi_lex_len(l):
        Q, n1, P1 = l.fixes()
        l.intros()
        inner = _wfi_lex_len(Q).thm.arg(1)
        l.have(inner, by=[_wfi_lex_len(Q)])
        l.specialize(-1, n1)
        l.auto()

    # Lemma 2.4.3, termination: strong induction on the length
    @kd.Theorem(ForAll([R], WA.terminating(R), WS.terminating(shortlex(R))))
    def terminating_shortlex(l):
        Q = l.fix()
        l.intro()
        l.have(WA.wfi(Q), by=[WA.wfi_of_terminating(Q)])
        l.have(WS.wfi(shortlex(Q)))
        with l:
            l.unfold(WS.wfi)
            P1 = l.fix()
            hc = l.intro()
            l.have(ForAll([n], n >= 0, ForAll([u], Implies(Len(u) < n, P1[u]))))
            with l:
                n1 = l.fix()
                l.intro()
                l.induct(n1, using=int_.induct_nat)
                l.auto()
                n2 = l.fix()
                _, ih = l.intros()
                # sequences of length n2, by WFI for lex at that length
                l.have(closed_at(Q, P1, n2))
                with l:
                    t = l.fix()
                    l.intro()
                    l.have(
                        ForAll([v], Implies(shortlex(Q)[t, v], P1[v])),
                        by=[shortlex.defn(Q)],
                    )
                    l.specialize(hc, t)
                    l.auto()
                l.have(
                    ForAll([u], Implies(Len(u) == n2, P1[u])),
                    by=[wfi_lex_len(Q, n2, P1)],
                )
                l.auto()
                l.auto()
            s = l.fix()
            l.specialize(-1, Len(s) + 1)
            l.auto()
        l.auto(by=[WS.terminating_of_wfi(shortlex(Q))])

    return SeqLex(
        lex,
        lex_irrefl,
        lex_trans,
        strict_order_lex,
        shortlex,
        strict_order_shortlex,
        terminating_shortlex,
    )
