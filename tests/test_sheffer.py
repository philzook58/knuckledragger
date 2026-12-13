from kdrag.all import *
import pytest

# for line_profiler
# @profile
@pytest.mark.slow
def test_sheffer():
    simp = []
    Stroke = smt.DeclareSort("Stroke")
    x, y, z, a, b, d = smt.Consts("x y z a b d", Stroke)
    nand = smt.Function("nand", Stroke, Stroke, Stroke)
    kd.notation.or_.register(Stroke, nand)

    # prime is "not"
    invert = kd.define("inv", [x], x | x)
    kd.notation.invert.register(Stroke, invert)

    sh1 = kd.axiom(smt.ForAll([a], ~(~a) == a))
    sh2 = kd.axiom(smt.ForAll([a, b], a | (b | ~b) == ~a))
    sh3 = kd.axiom(smt.ForAll([a, b, d], ~(a | (b | d)) == (~b | a) | (~d | a)))

    @kd.Theorem(smt.ForAll([a, b], a | b == b | a))
    def commut(l):
        a, b = l.fixes()
        l.symm()
        l.eq(~(~(a | b)), by=[sh1])
        l.eq(~(~(a | (~(~b)))), by=sh1)
        l.eq(~~(~~b | a), by=[sh3, invert.defn])
        l.eq((~~b) | a, by=[sh1])
        l.eq(b | a, by=[sh1])

    @kd.Theorem(smt.ForAll([a, b], a | ~a == b | ~b))
    def all_bot(l):
        a, b = l.fixes()
        l.symm()
        l.eq(~~(a | ~a), by=sh1)
        l.eq(~((a | ~a) | (b | ~b)), by=sh2)
        l.eq(~((b | ~b) | (a | ~a)), by=commut)
        l.eq(~~(b | ~b), by=sh2)
        l.eq(b | ~b, by=sh1)

    inf = kd.define("inf", [a, b], ~a | ~b)
    sup = kd.define("sup", [a, b], ~(a | b))

    bot = kd.define_const("bot", a | ~a)
    top = kd.define_const("top", ~bot)

    inf_comm = kd.prove(
        smt.ForAll([a, b], inf(a, b) == inf(b, a)), by=[inf.defn, commut]
    )
    sup_comm = kd.prove(
        smt.ForAll([a, b], sup(a, b) == sup(b, a)), by=[sup.defn, commut]
    )

    ident1 = kd.prove(
        smt.ForAll([a], sup(a, bot) == a), by=[sup.defn, bot.defn, sh1, sh2]
    )
    ident2 = kd.prove(
        smt.ForAll([a], inf(a, top) == a), by=[inf.defn, top.defn, bot.defn, sh1, sh2]
    )

    distrib1 = kd.prove(
        smt.ForAll([a, b, d], sup(a, inf(b, d)) == inf(sup(a, b), sup(a, d))),
        by=[inf.defn, sup.defn, sh1, sh3, commut],
    )
    distrib2 = kd.prove(
        smt.ForAll([a, b, d], inf(a, sup(b, d)) == sup(inf(a, b), inf(a, d))),
        by=[inf.defn, sup.defn, sh1, sh3, commut],
    )

    compl1 = kd.prove(
        smt.ForAll([a], sup(a, ~a) == top),
        by=[sup.defn, top.defn, bot.defn, sh1, sh2, all_bot],
    )
    compl2 = kd.prove(
        smt.ForAll([a], inf(a, ~a) == bot), by=[inf.defn, bot.defn, sh1, sh2, all_bot]
    )

    simp += [ident1, ident2, compl1, compl2]

    @kd.Theorem(smt.ForAll([a], sup(a, top) == top))
    def bound1(l):
        a = l.fix()
        l.symm()
        l.eq(inf(sup(a, top), top), by=ident2)
        l.eq(inf(top, sup(a, top)), by=inf_comm)
        l.eq(inf(sup(a, ~a), sup(a, top)), by=compl1)
        l.eq(sup(a, inf(~a, top)), by=distrib1)
        l.eq(sup(a, ~a), by=ident2)
        l.eq(top, by=compl1)

    # this is where I first started talking to chatgpt

    @kd.Theorem(smt.ForAll([a], inf(a, bot) == bot))
    def bound2(l):
        a = l.fix()
        l.symm()
        l.eq(sup(inf(a, bot), bot), by=ident1)
        l.eq(sup(bot, inf(a, bot)), by=sup_comm)
        l.eq(sup(inf(a, ~a), inf(a, bot)), by=compl2)
        l.eq(inf(a, sup(~a, bot)), by=distrib2)
        l.eq(inf(a, ~a), by=ident1)
        l.eq(bot, by=compl2)

    @kd.Theorem(smt.ForAll([a, b], sup(a, inf(a, b)) == a))
    def absorb1(l):
        a, b = l.fixes()
        l.symm()
        l.eq(sup(inf(a, top), inf(a, b)), by=ident2)
        l.eq(inf(a, sup(top, b)), by=distrib2)
        l.eq(inf(a, sup(b, top)), by=sup_comm)
        l.eq(inf(a, top), by=bound1)
        l.eq(a, by=ident2)

    @kd.Theorem(smt.ForAll([a, b], inf(a, sup(a, b)) == a))
    def absorb2(l):
        a, b = l.fixes()
        l.symm()
        l.eq(inf(sup(a, bot), sup(a, b)), by=ident1)
        l.eq(sup(a, inf(bot, b)), by=distrib1)
        l.eq(sup(a, inf(b, bot)), by=inf_comm)
        l.eq(sup(a, bot), by=bound2)
        l.eq(a, by=ident1)

    @kd.Theorem(smt.ForAll([a], a == inf(a, a)))
    def idemp2(l):
        a = l.fix()
        l.symm()
        l.eq(
            inf(a, sup(a, bot)), by=absorb2
        )  # Rewrite using absorb2: a ⊓ (a ⊔ bot) = a
        l.eq(inf(a, a), by=ident1)  # Simplify sup(a, bot) = a using ident1

    simp += [bound1, bound2, absorb1, absorb2, idemp2]

    l = kd.Lemma(kd.QForAll([a, b], sup(a, b) == top, inf(a, b) == bot, b == ~a))
    _a, _b = l.fixes()
    l.intros()
    l.symm()
    l.eq(inf(_b, top), by=[ident2])
    l.eq(inf(_b, sup(_a, ~_a)), by=[compl1])
    l.eq(sup(inf(_b, _a), inf(_b, ~_a)), by=[distrib2])
    l.eq(sup(inf(_a, _b), inf(~_a, _b)), by=[inf_comm])
    l.eq(sup(bot, inf(~_a, _b)))
    l.eq(sup(inf(_a, ~_a), inf(~_a, _b)), by=[compl2])
    l.eq(sup(inf(~_a, _a), inf(~_a, _b)), by=[inf_comm])
    l.eq(inf(~_a, sup(_a, _b)), by=[distrib2])
    l.eq(inf(~_a, top))
    l.eq(~_a, by=[ident2])
    l.auto()
    inv = l.qed()

    l = kd.Lemma(kd.QForAll([a], ~~a == a))
    _a = l.fix()
    l.symm()
    l.apply(inv)
    l.auto(by=[inf_comm, sup_comm, compl1, compl2])
    dne = l.qed()

    l = kd.Lemma(kd.QForAll([a, b], ~a == ~b, a == b))
    _a, _b = l.fixes()
    l.intro()
    l.have(~~_a == ~~_b, by=[])
    l.rw(dne, at=-1)
    l.auto(by=dne(_a))
    inv_elim = l.qed()

    l = kd.Lemma(kd.QForAll([a, b], sup(a, ~b) == top, inf(a, ~b) == bot, a == b))
    _a, _b = l.fixes()
    l.intros()
    l.have(~_b == ~_a, by=[inv])
    l.apply(inv_elim)
    l.auto()
    cancel = l.qed()

    @kd.Theorem(smt.ForAll([a, b], sup(a, sup(~a, b)) == top))
    def A1(l):
        a, b = l.fixes()
        l.symm()
        l.eq(
            inf(sup(a, sup(~a, b)), top), by=ident2
        )  # Rewrite: a ⊔ (¬a ⊔ b) = (a ⊔ (¬a ⊔ b)) ⊓ u
        l.eq(
            inf(top, sup(a, sup(~a, b))), by=inf_comm
        )  # Commute: u ⊓ (a ⊔ (¬a ⊔ b)) -> (a ⊔ (¬a ⊔ b)) ⊓ u
        l.eq(inf(sup(a, ~a), sup(a, sup(~a, b))), by=compl1)  # Replace a ⊔ ¬a = u
        l.eq(sup(a, inf(~a, sup(~a, b))), by=distrib1)  # Distribute sup over inf
        l.eq(sup(a, ~a), by=[absorb2, compl1])  # Simplify: ¬a ⊓ (¬a ⊔ b) = ¬a
        l.eq(top, by=compl1)  # Simplify a ⊔ ¬a = u

    @kd.Theorem(smt.ForAll([a, b], inf(a, inf(~a, b)) == bot))
    def A2(l):
        a, b = l.fixes()
        l.symm()
        l.eq(
            sup(inf(a, inf(~a, b)), bot), by=ident1
        )  # Rewrite: a ⊓ (¬a ⊓ b) = (a ⊓ (¬a ⊓ b)) ⊔ z
        l.eq(
            sup(bot, inf(a, inf(~a, b))), by=sup_comm
        )  # Commute: z ⊔ (a ⊓ (¬a ⊓ b)) -> (a ⊓ (¬a ⊓ b)) ⊔ z
        l.eq(sup(inf(a, ~a), inf(a, inf(~a, b))), by=compl2)  # Replace a ⊓ ¬a = z
        l.eq(inf(a, sup(~a, inf(~a, b))), by=distrib2)  # Distribute inf over sup
        l.eq(inf(a, ~a), by=[absorb1, compl2])  # Simplify: ¬a ⊔ (¬a ⊓ b) = ¬a
        l.eq(bot, by=compl2)  # Simplify a ⊓ ¬a = z

    simp += [A1, A2]

    c = kd.Lemma(smt.ForAll([a, b], ~sup(a, b) == inf(~a, ~b)))
    _a, _b = c.fixes()
    c.symm()
    c.apply(cancel)  # Hmm. apply should already apply split?
    c.split()

    # First case
    c.rw(dne)
    c.rw(sup_comm)
    c.rw(distrib1)
    # c
    c.auto(by=[dne(_a), dne(_b), A1, inf_comm, sup_comm, ident2])

    # c.rw(distrib2)
    # from kdrag.solvers import VampireSolver, TweeSolver, EProverTHFSolver

    c.auto(by=[A1, A2, inf_comm, distrib2, sup_comm, ident1] + simp)
    dm1 = c.qed()

    l = kd.Lemma(smt.ForAll([a, b], ~inf(a, b) == sup(~a, ~b)))
    _a, _b = l.fixes()
    l.symm()
    l.apply(cancel)
    l.split()

    l.auto(by=[A1, A2, inf_comm, distrib2, sup_comm, ident1] + simp)
    l.auto(by=[dne(_a), dne(_b), A2, inf_comm, distrib2, sup_comm, ident1] + simp)
    dm2 = l.qed()

    simp += [dm1, dm2]

    D1 = kd.prove(
        smt.ForAll([a, b, d], sup(sup(a, sup(b, d)), ~a) == top),
        by=[sup_comm, ident2, distrib1, compl1] + simp,
    )

    E1 = kd.prove(
        smt.ForAll([a, b, d], inf(b, sup(a, sup(b, d))) == b),
        by=[distrib2, absorb2, sup_comm, absorb1],
    )

    E2 = kd.prove(
        smt.ForAll([a, b, d], sup(b, inf(a, inf(b, d))) == b),
        by=[distrib1, absorb1, inf_comm, absorb2],
    )

    @kd.Theorem(smt.ForAll([a, b, d], sup(sup(a, sup(b, d)), ~b) == top))
    def F1(l):
        a, b, d = l.fixes()
        l.symm()
        l.eq(
            sup(~b, sup(a, sup(b, d))), by=sup_comm
        )  # Commute: (a ⊔ (b ⊔ c)) ⊔ bᶜ -> bᶜ ⊔ (a ⊔ (b ⊔ c))
        l.eq(
            inf(top, sup(~b, sup(a, sup(b, d)))), by=[inf_comm] + simp
        )  # Rewrite: u ⊓ (bᶜ ⊔ (a ⊔ (b ⊔ c)))
        l.eq(
            inf(sup(b, ~b), sup(~b, sup(a, sup(b, d)))), by=simp
        )  # Substitute u = b ⊔ bᶜ
        l.eq(
            inf(sup(~b, b), sup(~b, sup(a, sup(b, d)))), by=sup_comm
        )  # Commute: (b ⊔ bᶜ) -> (bᶜ ⊔ b)
        l.eq(sup(~b, inf(b, sup(a, sup(b, d)))), by=distrib1)  # Distribute inf over sup
        l.eq(sup(~b, b), by=E1)  # Simplify using E₁: b ⊓ (a ⊔ (b ⊔ c)) = b
        l.eq(top, by=[sup_comm] + simp)  # Substitute: bᶜ ⊔ b = u

    @kd.Theorem(smt.ForAll([a, b, d], sup(sup(a, sup(b, d)), ~d) == top))
    def G1(l):
        a, b, d = l.fixes()
        l.symm()
        l.eq(
            sup(sup(a, sup(d, b)), ~d), by=sup_comm
        )  # Apply commutativity to reorder (b ⊔ c) -> (c ⊔ b)
        # Apply F₁: (a ⊔ (c ⊔ b)) ⊔ cᶜ = u
        l.eq(top, by=F1)  # Substitute: cᶜ ⊔ (a ⊔ (c ⊔ b)) = u

    c = smt.Const("c", Stroke)

    @kd.Theorem(smt.ForAll([a, b, c], inf(~sup(sup(a, b), c), a) == bot))
    def H1(l):
        a, b, c = l.fixes()
        l.symm()
        l.eq(inf(a, inf(inf(~a, ~b), ~c)), by=simp + [inf_comm])
        l.eq(
            sup(inf(a, inf(inf(~a, ~b), ~c)), bot), by=ident1
        )  # Rewrite using identity
        l.eq(
            sup(bot, inf(a, inf(inf(~a, ~b), ~c))), by=sup_comm
        )  # Commute bot ⊔ (...) -> (...) ⊔ bot
        l.eq(
            sup(inf(a, ~a), inf(a, inf(inf(~a, ~b), ~c))), by=compl2
        )  # Substitute a ⊓ ¬a = z
        l.eq(
            inf(a, sup(~a, inf(inf(~a, ~b), ~c))), by=distrib2
        )  # Distribute inf over sup
        l.eq(
            inf(a, sup(~a, inf(~c, inf(~a, ~b)))), by=inf_comm
        )  # Reorder terms: (~b ⊓ (~a ⊓ ~c)) -> (~a ⊓ (~c ⊓ ~b))
        l.eq(inf(a, ~a), by=E2)  # Apply E₂: ¬a ⊔ (¬a ⊓ (¬c ⊓ ¬b)) = ¬a
        l.eq(bot, by=compl2)  # Simplify a ⊓ ¬a = z

    @kd.Theorem(smt.ForAll([a, b, c], inf(~sup(sup(a, b), c), b) == bot))
    def I1(l):
        a, b, c = l.fixes()
        l.symm()
        l.eq(
            inf(~sup(sup(b, a), c), b), by=sup_comm
        )  # Reorder: (a ⊔ b ⊔ c) -> (b ⊔ a ⊔ c)
        l.eq(bot, by=H1)  # Apply \( H₁ \): \( \neg (b \lor a \lor c) \land b = z \)

    J1 = kd.prove(
        smt.ForAll([a, b, c], inf(~sup(sup(a, b), c), c) == bot),
        by=[sup_comm, inf_comm] + simp,
    )

    l = kd.Lemma(smt.ForAll([a, b, c], sup(a, sup(b, c)) == sup(sup(a, b), c)))
    _a, _b, _c = l.fixes()
    l.apply(cancel)
    l.split()

    l.auto(by=[distrib1, D1, F1, G1] + simp)
    l.auto(by=[distrib2, inf_comm, H1, I1, J1] + simp)
    assoc1 = l.qed()

    simp += [assoc1]

    assoc2 = kd.prove(
        smt.ForAll([a, b, c], inf(a, inf(b, c)) == inf(inf(a, b), c)),
        by=[inv_elim] + simp,
    )

    le = kd.define("le", [a, b], a == inf(b, a))
    kd.notation.le.register(Stroke, le)

    le_trans = kd.prove(
        kd.QForAll([a, b, c], a <= b, b <= c, a <= c), by=[assoc2, le.defn]
    )

    le_antisym = kd.prove(
        kd.QForAll([a, b], a <= b, b <= a, a == b), by=[le.defn, inf_comm]
    )


if __name__ == "__main__":
    test_sheffer()
