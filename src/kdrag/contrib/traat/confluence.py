"""
Proving confluence (TRAAT §2.7): Newman's lemma, strong confluence, the
diamond property and commutation.
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.contrib.traat.ars import ars
from kdrag.contrib.traat.wf import _beta, wf
from kdrag.smt import And, Exists, ForAll, Implies, Lambda, Or


class Confluence(NamedTuple):
    locally_confluent: smt.FuncDeclRef
    newman: kd.Proof
    strongly_commute: smt.FuncDeclRef
    commute: smt.FuncDeclRef
    commute_of_strongly_commute: kd.Proof
    strongly_confluent: smt.FuncDeclRef
    confluent_of_strongly_confluent: kd.Proof
    confluent_iff_of_star_eq: kd.Proof
    star_mono: kd.Proof
    star_eq_of_le: kd.Proof
    confluent_of_le_of_strongly_confluent: kd.Proof
    diamond: smt.FuncDeclRef
    strongly_confluent_of_diamond: kd.Proof
    confluent_iff_diamond_star: kd.Proof
    union: smt.FuncDeclRef
    comp: smt.FuncDeclRef
    confluent_union: kd.Proof


@functools.cache
def confluence(T: smt.SortRef) -> Confluence:
    """§2.7 for reductions on ``T``."""
    A, W = ars(T), wf(T)
    star, rpow, joinable, confluent = A.star, A.rpow, A.joinable, A.confluent
    R, S = smt.Consts("R S", A.Rel)
    x, y, z, y1, y2 = smt.Consts("x y z y1 y2", T)
    n = smt.Int("n")

    # Inside proofs, fixed variables are Q Q2 (relations), b c d e f
    # (points) and i1 n1 n2 (lengths), so they never shadow the binders.

    locally_confluent = kd.define(
        "locally_confluent",
        [R],
        ForAll([x, y1, y2], Implies(And(R[x, y1], R[x, y2]), joinable(R, y1, y2))),
    )

    # Lemma 2.7.2, by well-founded induction on the top of the fork.
    @kd.Theorem(ForAll([R], W.terminating(R), locally_confluent(R), confluent(R)))
    def newman(l):
        Q = l.fix()
        l.intros()
        l.have(W.wfi(Q), by=[W.wfi_of_terminating(Q)])

        def P(t):  # t must not be the binders y1 y2
            return ForAll(
                [y1, y2],
                Implies(And(star(Q)[t, y1], star(Q)[t, y2]), joinable(Q, y1, y2)),
            )

        l.have(ForAll([x], Implies(ForAll([y], Implies(Q[x, y], P(y))), P(x))))
        with l:
            b = l.fix()
            l.intro()
            c, d = l.fixes()
            l.intro()
            l.have(
                Or(c == b, Exists([z], And(Q[b, z], star(Q)[z, c]))),
                by=[A.star_cases_left(Q, b, c)],
            )
            l.have(
                Or(d == b, Exists([z], And(Q[b, z], star(Q)[z, d]))),
                by=[A.star_cases_left(Q, b, d)],
            )
            l.cases(Or(c == b, d == b), And(c != b, d != b))
            # trivial fork
            l.auto(by=[joinable.defn(Q, c, d), A.star_refl(Q, c), A.star_refl(Q, d)])
            # b → c1 →* c and b → d1 →* d
            l.have(Exists([z], And(Q[b, z], star(Q)[z, c])), by=[])
            c1, _ = l.obtain(-1)
            l.have(Exists([z], And(Q[b, z], star(Q)[z, d])), by=[])
            d1, _ = l.obtain(-1)
            # local confluence joins c1 and d1 at e
            l.have(joinable(Q, c1, d1), by=[locally_confluent.defn(Q)])
            l.unfold(joinable, at=-1)
            e, _ = l.obtain(-1)
            # induction at c1 joins c and e at f
            l.have(P(c1), by=[])
            l.have(joinable(Q, c, e), by=[])
            l.unfold(joinable, at=-1)
            f, _ = l.obtain(-1)
            # induction at d1 joins f and d
            l.have(star(Q)[d1, f], by=[A.star_trans(Q, d1, e, f)])
            l.have(P(d1), by=[])
            l.have(joinable(Q, f, d), by=[])
            l.unfold(joinable, at=-1)
            g, _ = l.obtain(-1)
            l.unfold(joinable)
            l.exists(g)
            l.auto(by=[A.star_trans(Q, c, f, g)])
        l.have(ForAll([x], P(x)), by=[_beta(W.wfi_elim(Q, Lambda([x], P(x))))])
        l.auto(by=[confluent.defn(Q)])

    # Definition 2.7.9
    strongly_commute = kd.define(
        "strongly_commute",
        [R, S],
        ForAll(
            [x, y1, y2],
            Implies(
                And(R[x, y1], S[x, y2]),
                Exists([z], And(Or(y1 == z, S[y1, z]), star(R)[y2, z])),
            ),
        ),
    )
    commute = kd.define(
        "commute",
        [R, S],
        ForAll(
            [x, y1, y2],
            Implies(
                And(star(R)[x, y1], star(S)[x, y2]),
                Exists([z], And(star(S)[y1, z], star(R)[y2, z])),
            ),
        ),
    )

    # Lemma 2.7.11, first strip: x →ᴿ* y1 against one step x →ˢ y2,
    # by induction on the length of the R-reduction.
    @kd.Theorem(
        ForAll(
            [R, S, x, y2],
            strongly_commute(R, S),
            S[x, y2],
            ForAll(
                [n],
                n >= 0,
                ForAll(
                    [y1],
                    rpow(R, n, x, y1),
                    Exists([z], And(Or(y1 == z, S[y1, z]), star(R)[y2, z])),
                ),
            ),
        )
    )
    def _strip(l):
        Q, Q2, b, c = l.fixes()
        l.intros()
        n1 = l.fix()
        l.intro()
        l.induct(n1, using=int_.induct_nat)
        d = l.fix()
        l.intro()
        l.exists(c)
        l.auto(by=[rpow.defn(Q, 0, b, d), A.star_refl(Q, c)])
        # step: b →ᴿⁿ d →ᴿ d2
        n2 = l.fix()
        _, ih = l.intros()
        d2 = l.fix()
        l.intro()
        l.have(
            Exists([z], And(rpow(Q, n2, b, z), Q[z, d2])),
            by=[rpow.defn(Q, n2 + 1, b, d2)],
        )
        d, _ = l.obtain(-1)
        l.specialize(ih, d)
        l.have(Exists([z], And(Or(d == z, Q2[d, z]), star(Q)[c, z])), by=[])
        e, _ = l.obtain(-1)
        l.cases(d == e, d != e)
        l.exists(d2)
        l.auto(by=[A.star_snoc(Q, c, e, d2)])
        # strong commutation at d closes the tile
        l.have(
            Exists([z], And(Or(d2 == z, Q2[d2, z]), star(Q)[e, z])),
            by=[strongly_commute.defn(Q, Q2)],
        )
        f, _ = l.obtain(-1)
        l.exists(f)
        l.auto(by=[A.star_trans(Q, c, e, f)])
        l.auto()

    @kd.Theorem(
        ForAll(
            [R, S, x, y1, y2],
            strongly_commute(R, S),
            star(R)[x, y1],
            S[x, y2],
            Exists([z], And(Or(y1 == z, S[y1, z]), star(R)[y2, z])),
        )
    )
    def strip(l):
        Q, Q2, b, c, d = l.fixes()
        l.intros()
        l.unfold(star, at=1)
        i1, _ = l.obtain(1)
        l.have(_strip(Q, Q2, b, d).thm.arg(1).arg(1), by=[_strip(Q, Q2, b, d)])
        l.specialize(-1, i1)
        l.auto()

    # Lemma 2.7.11: induction on the length of the S-reduction, one strip each.
    @kd.Theorem(ForAll([R, S], strongly_commute(R, S), commute(R, S)))
    def commute_of_strongly_commute(l):
        Q, Q2 = l.fixes()
        l.intro()
        l.unfold(commute)
        b, c, d = l.fixes()
        l.intro()
        l.have(star(Q)[b, c], by=[])
        l.have(star(Q2)[b, d], by=[])
        l.unfold(star, at=-1)
        i1, _ = l.obtain(-1)
        l.have(
            ForAll(
                [n],
                n >= 0,
                ForAll(
                    [y2],
                    rpow(Q2, n, b, y2),
                    Exists([z], And(star(Q2)[c, z], star(Q)[y2, z])),
                ),
            )
        )
        with l:
            n1 = l.fix()
            l.intro()
            l.induct(n1, using=int_.induct_nat)
            e = l.fix()
            l.intro()
            l.exists(c)
            l.auto(by=[rpow.defn(Q2, 0, b, e), A.star_refl(Q2, c)])
            # step: b →ˢⁿ e →ˢ e2
            n2 = l.fix()
            _, ih = l.intros()
            e2 = l.fix()
            l.intro()
            l.have(
                Exists([z], And(rpow(Q2, n2, b, z), Q2[z, e2])),
                by=[rpow.defn(Q2, n2 + 1, b, e2)],
            )
            e, _ = l.obtain(-1)
            l.specialize(ih, e)
            l.have(Exists([z], And(star(Q2)[c, z], star(Q)[e, z])), by=[])
            f, _ = l.obtain(-1)
            l.have(
                Exists([z], And(Or(f == z, Q2[f, z]), star(Q)[e2, z])),
                by=[strip(Q, Q2, e, f, e2)],
            )
            g, _ = l.obtain(-1)
            l.exists(g)
            l.auto(by=[A.star_snoc(Q2, c, f, g)])
            l.auto()
        l.specialize(-1, i1)
        l.auto()

    # Definition 2.7.3
    strongly_confluent = kd.define(
        "strongly_confluent",
        [R],
        ForAll(
            [x, y1, y2],
            Implies(
                And(R[x, y1], R[x, y2]),
                Exists([z], And(star(R)[y1, z], Or(y2 == z, R[y2, z]))),
            ),
        ),
    )

    # Lemma 2.7.4, as the case R = S of Lemma 2.7.11
    @kd.Theorem(ForAll([R], strongly_confluent(R), confluent(R)))
    def confluent_of_strongly_confluent(l):
        Q = l.fix()
        l.intro()
        l.have(
            strongly_commute(Q, Q),
            by=[strongly_commute.defn(Q, Q), strongly_confluent.defn(Q)],
        )
        l.have(commute(Q, Q), by=[commute_of_strongly_commute(Q, Q)])
        l.auto(by=[commute.defn(Q, Q), confluent.defn(Q), joinable.defn])

    R1, R2 = smt.Consts("R1 R2", A.Rel)

    def le(P1, P2):
        return ForAll([x, y], Implies(P1[x, y], P2[x, y]))

    # Fact 2.7.5
    @kd.Theorem(ForAll([R1, R2], star(R1) == star(R2), confluent(R1) == confluent(R2)))
    def confluent_iff_of_star_eq(l):
        Q, Q2 = l.fixes()
        l.intro()
        l.unfold(confluent)
        l.unfold(joinable)
        l.auto()

    @kd.Theorem(ForAll([R1, R2], le(R1, star(R2)), le(star(R1), star(R2))))
    def star_mono(l):
        """Monotonicity and idempotence of ``star``."""
        Q, Q2 = l.fixes()
        l.intro()
        b, c = l.fixes()
        l.intro()
        l.unfold(star, at=-1)
        i1, _ = l.obtain(-1)
        l.have(ForAll([n], n >= 0, ForAll([y], rpow(Q, n, b, y), star(Q2)[b, y])))
        with l:
            n1 = l.fix()
            l.intro()
            l.induct(n1, using=int_.induct_nat)
            c = l.fix()
            l.intro()
            l.auto(by=[rpow.defn(Q, 0, b, c), A.star_refl(Q2, b)])
            n2 = l.fix()
            _, ih = l.intros()
            c2 = l.fix()
            l.intro()
            l.have(
                Exists([z], And(rpow(Q, n2, b, z), Q[z, c2])),
                by=[rpow.defn(Q, n2 + 1, b, c2)],
            )
            c, _ = l.obtain(-1)
            l.specialize(ih, c)
            l.have(star(Q2)[b, c], by=[])
            l.have(star(Q2)[c, c2], by=[])
            l.auto(by=[A.star_trans(Q2, b, c, c2)])
            l.auto()
        l.specialize(-1, i1)
        l.auto()

    # Lemma 2.7.6
    @kd.Theorem(ForAll([R1, R2], le(R1, R2), le(R2, star(R1)), star(R1) == star(R2)))
    def star_eq_of_le(l):
        Q, Q2 = l.fixes()
        l.intros()
        l.have(le(Q, star(Q2)), by=[A.star_of_rel])
        l.have(le(star(Q), star(Q2)), by=[star_mono(Q, Q2)])
        l.have(le(star(Q2), star(Q)), by=[star_mono(Q2, Q)])
        l.auto()

    # Corollary 2.7.7
    @kd.Theorem(
        ForAll(
            [R1, R2],
            le(R1, R2),
            le(R2, star(R1)),
            strongly_confluent(R2),
            confluent(R1),
        )
    )
    def confluent_of_le_of_strongly_confluent(l):
        Q, Q2 = l.fixes()
        l.intros()
        l.have(star(Q) == star(Q2), by=[star_eq_of_le(Q, Q2)])
        l.have(confluent(Q2), by=[confluent_of_strongly_confluent(Q2)])
        l.auto(by=[confluent_iff_of_star_eq(Q, Q2)])

    # Definition 2.7.8
    diamond = kd.define(
        "diamond",
        [R],
        ForAll(
            [x, y1, y2],
            Implies(And(R[x, y1], R[x, y2]), Exists([z], And(R[y1, z], R[y2, z]))),
        ),
    )

    @kd.Theorem(ForAll([R], diamond(R), strongly_confluent(R)))
    def strongly_confluent_of_diamond(l):
        Q = l.fix()
        l.intro()
        l.unfold(strongly_confluent)
        b, c, d = l.fixes()
        l.intro()
        l.have(Exists([z], And(Q[c, z], Q[d, z])), by=[diamond.defn(Q)])
        e, _ = l.obtain(-1)
        l.exists(e)
        l.auto(by=[A.star_of_rel(Q, c, e)])

    @kd.Theorem(ForAll([R], confluent(R) == diamond(star(R))))
    def confluent_iff_diamond_star(l):
        l.fix()
        l.unfold(confluent, diamond)
        l.unfold(joinable)
        l.auto()

    union = kd.define("union", [R1, R2], Lambda([x, y], Or(R1[x, y], R2[x, y])))
    comp = kd.define(
        "comp", [R1, R2], Lambda([x, y], Exists([z], And(R1[x, z], R2[z, y])))
    )

    # Lemma 2.7.10. The composition R1* ∘ R2* has the diamond property and lies
    # between R1 ∪ R2 and its closure.
    @kd.Theorem(
        ForAll(
            [R1, R2],
            confluent(R1),
            confluent(R2),
            commute(R1, R2),
            confluent(union(R1, R2)),
        )
    )
    def confluent_union(l):
        Q, Q2 = l.fixes()
        l.intros()
        U, C = union(Q, Q2), comp(star(Q), star(Q2))

        def in_C(t, u):
            return Exists([z], And(star(Q)[t, z], star(Q2)[z, u]))

        l.have(le(U, C))
        with l:
            b, c = l.fixes()
            l.intro()
            l.have(Or(Q[b, c], Q2[b, c]), by=[union.defn(Q, Q2)])
            l.have(in_C(b, c))
            with l:
                l.cases(Q[b, c], Q2[b, c])
                l.exists(c)
                l.auto(by=[A.star_of_rel(Q, b, c), A.star_refl(Q2, c)])
                l.exists(b)
                l.auto(by=[A.star_of_rel(Q2, b, c), A.star_refl(Q, b)])
            l.auto(by=[comp.defn(star(Q), star(Q2))])
        l.have(le(C, star(U)))
        with l:
            b, c = l.fixes()
            l.intro()
            l.have(in_C(b, c), by=[comp.defn(star(Q), star(Q2))])
            d, _ = l.obtain(-1)
            l.have(le(Q, star(U)), by=[union.defn(Q, Q2), A.star_of_rel])
            l.have(le(Q2, star(U)), by=[union.defn(Q, Q2), A.star_of_rel])
            l.have(star(U)[b, d], by=[star_mono(Q, U)])
            l.have(star(U)[d, c], by=[star_mono(Q2, U)])
            l.auto(by=[A.star_trans(U, b, d, c)])
        l.have(diamond(C))
        with l:
            l.unfold(diamond)
            b, c, d = l.fixes()
            l.intro()
            # b →₁* c1 →₂* c and b →₁* d1 →₂* d
            l.have(in_C(b, c), by=[comp.defn(star(Q), star(Q2))])
            c1, _ = l.obtain(-1)
            l.have(in_C(b, d), by=[comp.defn(star(Q), star(Q2))])
            d1, _ = l.obtain(-1)
            # (1) join c1 and d1 at e by confluence of R1
            l.have(joinable(Q, c1, d1), by=[confluent.defn(Q)])
            l.unfold(joinable, at=-1)
            e, _ = l.obtain(-1)
            # (12) commute at c1 and at d1
            l.have(
                Exists([z], And(star(Q2)[e, z], star(Q)[c, z])),
                by=[commute.defn(Q, Q2)],
            )
            f, _ = l.obtain(-1)
            l.have(
                Exists([z], And(star(Q2)[e, z], star(Q)[d, z])),
                by=[commute.defn(Q, Q2)],
            )
            g, _ = l.obtain(-1)
            # (2) join f and g at h by confluence of R2
            l.have(joinable(Q2, f, g), by=[confluent.defn(Q2)])
            l.unfold(joinable, at=-1)
            h, _ = l.obtain(-1)
            l.exists(h)
            l.have(in_C(c, h), by=[A.star_trans(Q2, f, h, h), A.star_refl(Q2, h)])
            l.have(in_C(d, h), by=[])
            l.auto(by=[comp.defn(star(Q), star(Q2))])
        l.have(strongly_confluent(C), by=[strongly_confluent_of_diamond(C)])
        l.auto(by=[confluent_of_le_of_strongly_confluent(U, C)])

    return Confluence(
        locally_confluent,
        newman,
        strongly_commute,
        commute,
        commute_of_strongly_commute,
        strongly_confluent,
        confluent_of_strongly_confluent,
        confluent_iff_of_star_eq,
        star_mono,
        star_eq_of_le,
        confluent_of_le_of_strongly_confluent,
        diamond,
        strongly_confluent_of_diamond,
        confluent_iff_diamond_star,
        union,
        comp,
        confluent_union,
    )
