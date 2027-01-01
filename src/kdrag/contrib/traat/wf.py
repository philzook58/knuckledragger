"""Well-founded induction and termination (TRAAT §2.2, §2.3).

``terminating(R)`` is Definition 2.1.3: no infinite chain ``a₀ → a₁ → ⋯``,
with chains as arrays ``Int -> T``. ``wfi(R)`` is the rule of well-founded
induction (WFI). Theorems 2.2.1 and 2.2.2 show the two coincide.

A set is finite if some list contains all its elements (finite sets are not
assumed duplicate-free). The counting arguments use ``pigeonhole`` on Int
functions.
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt
from kdrag.contrib.traat.ars import ars
from kdrag.smt import And, Exists, ForAll, Implies, Lambda, Not, Or

n, m, i, j, k = smt.Ints("n m i j k")
g = smt.Array("g", smt.IntSort(), smt.IntSort())
B = smt.Array("B", smt.IntSort(), smt.BoolSort())


@kd.Theorem(
    ForAll(
        [n],
        n >= 0,
        ForAll(
            [g],
            ForAll([k], And(0 <= k, k <= n), And(0 <= g[k], g[k] < n)),
            Exists([i, j], And(0 <= i, i < j, j <= n, g[i] == g[j])),
        ),
    )
)
def _pigeonhole(l):
    n1 = l.fix()
    l.intro()
    l.induct(n1, using=int_.induct_nat)
    l.auto()  # n = 0: there is no slot for index 0
    # step: g maps [0, m+1] into [0, m+1)
    m1 = l.fix()
    _, ih = l.intros()
    g1 = l.fix()
    l.intro()
    collide = Exists([i], And(0 <= i, i <= m1, g1[i] == g1[m1 + 1]))
    l.cases(collide, Not(collide))
    # some earlier index collides with m + 1
    i1, _ = l.obtain(-1)
    l.exists(i1, m1 + 1)
    l.auto()
    # otherwise redirect slot m to g[m+1] and use the hypothesis on [0, m]
    l.have(Exists([g], ForAll([k], g[k] == smt.If(g1[k] == m1, g1[m1 + 1], g1[k]))))
    with l:
        l.exists(Lambda([k], smt.If(g1[k] == m1, g1[m1 + 1], g1[k])))
        l.auto()
    h, _ = l.obtain(-1)
    l.have(ForAll([k], And(0 <= k, k <= m1), And(0 <= h[k], h[k] < m1)))
    with l:
        l.fix()
        l.intro()
        l.auto()
    l.specialize(ih, h)
    l.have(Exists([i, j], And(0 <= i, i < j, j <= m1, h[i] == h[j])), by=[])
    i1, j1 = l.obtain(-1)[0]
    l.exists(i1, j1)
    l.auto()
    l.auto()


@kd.Theorem(
    ForAll(
        [n, g],
        n >= 0,
        ForAll([k], And(0 <= k, k <= n), And(0 <= g[k], g[k] < n)),
        Exists([i, j], And(0 <= i, i < j, j <= n, g[i] == g[j])),
    )
)
def pigeonhole(l):
    """n + 1 indices mapped into n slots: two of them collide."""
    n1, g1 = l.fixes()
    l.intro()
    l.have(_pigeonhole(n1).thm.arg(1), by=[_pigeonhole(n1)])
    l.specialize(-1, g1)
    l.auto()


@kd.Theorem(
    ForAll(
        [B, n],
        n >= 0,
        B[n],
        Exists([k], And(0 <= k, B[k], ForAll([m], And(0 <= m, m < k), Not(B[m])))),
    )
)
def exists_least(l):
    """A predicate true at some natural is true at a least one."""
    B1, n1 = l.fixes()
    l.intro()
    least = Exists([k], And(0 <= k, B1[k], ForAll([m], And(0 <= m, m < k), Not(B1[m]))))
    # induction on n: any witness at most n gives a least witness
    l.have(ForAll([n], n >= 0, ForAll([m], And(0 <= m, m <= n, B1[m]), least)))
    with l:
        n2 = l.fix()
        l.intro()
        l.induct(n2, using=int_.induct_nat)
        l.auto()
        n3 = l.fix()
        l.intros()
        l.fix()
        l.intro()
        earlier = Exists([m], And(0 <= m, m <= n3, B1[m]))
        l.cases(earlier, Not(earlier))
        l.auto()
        l.exists(n3 + 1)
        l.auto()
        l.auto()
    l.auto()


def _beta(pf: kd.Proof) -> kd.Proof:
    """Beta-reduce an instance of a theorem at lambdas."""
    thm = kd.rewrite.beta(pf.thm)
    assert isinstance(thm, smt.BoolRef)
    return kd.prove(thm, by=[pf])


class WF(NamedTuple):
    chain: smt.FuncDeclRef
    terminating: smt.FuncDeclRef
    wfi: smt.FuncDeclRef
    wfi_elim: kd.Proof
    wfi_of_terminating: kd.Proof
    terminating_of_wfi: kd.Proof
    terminating_iff_wfi: kd.Proof
    acyclic: smt.FuncDeclRef
    acyclic_of_terminating: kd.Proof
    terminating_plus: kd.Proof
    terminating_plus_iff: kd.Proof
    acc: smt.FuncDeclRef
    acc_intro: kd.Proof
    wfi_of_acc: kd.Proof


class Measure(NamedTuple):
    finitely_branching: smt.FuncDeclRef
    globally_finite: smt.FuncDeclRef
    star_of_path: kd.Proof
    globally_finite_of_terminating: kd.Proof
    terminating_of_globally_finite: kd.Proof
    path_of_rpow: kd.Proof
    bounded_by: smt.FuncDeclRef
    exists_bounded_by: kd.Proof
    decreasing: smt.FuncDeclRef
    terminating_of_decreasing: kd.Proof
    height: smt.FuncDeclRef
    height_least_bound: kd.Proof
    terminating_iff_exists_decreasing: kd.Proof


@functools.cache
def wf(T: smt.SortRef) -> WF:
    """Termination and well-founded induction for reductions on ``T``."""
    A = ars(T)
    star, plus = A.star, A.plus
    R = smt.Const("R", A.Rel)
    PSort = smt.ArraySort(T, smt.BoolSort())
    P = smt.Const("P", PSort)
    a = smt.Const("a", smt.ArraySort(smt.IntSort(), T))
    x, y, z = smt.Consts("x y z", T)

    chain = kd.define("chain", [R, a], ForAll([i], i >= 0, R[a[i], a[i + 1]]))
    terminating = kd.define("terminating", [R], ForAll([a], Not(chain(R, a))))
    wfi = kd.define(
        "wfi",
        [R],
        ForAll(
            [P],
            Implies(
                ForAll([x], Implies(ForAll([y], Implies(R[x, y], P[y])), P[x])),
                ForAll([x], P[x]),
            ),
        ),
    )

    # Inside proofs, fixed variables are Q (a relation), b c d e (points)
    # and i1 j1 (indices), so they never shadow the binders.

    @kd.Theorem(
        ForAll(
            [R, P],
            wfi(R),
            ForAll([x], Implies(ForAll([y], Implies(R[x, y], P[y])), P[x])),
            ForAll([x], P[x]),
        )
    )
    def wfi_elim(l):
        Q, P1 = l.fixes()
        l.intros()
        l.auto(by=[wfi.defn(Q)])

    # Theorem 2.2.1, by contraposition: a counterexample gives an infinite chain
    # of counterexamples, built with a choice function.
    (descend1,), descend1_spec = kd.tactics.choose_fun(
        [R, P, x], Exists([y], And(R[x, y], Not(P[y])))
    )
    descend = smt.Function("descend", A.Rel, PSort, T, smt.IntSort(), T)
    descend = kd.define(
        "descend",
        [R, P, x, n],
        smt.If(n <= 0, x, descend1(R, P, descend(R, P, x, n - 1))),
    )

    @kd.Theorem(ForAll([R], terminating(R), wfi(R)))
    def wfi_of_terminating(l):
        Q = l.fix()
        l.intro()
        l.unfold(wfi)
        P1 = l.fix()
        l.intro()
        b = l.fix()
        l.contra()

        def d(t):
            return descend(Q, P1, b, t)

        def step(t):
            return [descend.defn(Q, P1, b, t + 1), descend1_spec(Q, P1, d(t))]

        # every element of the chain is a counterexample
        l.have(ForAll([n], n >= 0, Not(P1[d(n)])))
        with l:
            n1 = l.fix()
            l.intro()
            l.induct(n1, using=int_.induct_nat)
            l.auto(by=[descend.defn])
            n2 = l.fix()
            l.intros()
            l.have(Exists([y], And(Q[d(n2), y], Not(P1[y]))), by=[])
            l.auto(by=step(n2))
            l.auto()
        # and it descends
        l.have(chain(Q, Lambda([i], d(i))))
        with l:
            l.unfold(chain)
            i1 = l.fix()
            l.intro()
            l.have(Not(P1[d(i1)]), by=[])
            l.have(Exists([y], And(Q[d(i1), y], Not(P1[y]))), by=[])
            l.auto(by=step(i1))
        l.auto(by=[terminating.defn(Q)])

    # Theorem 2.2.2: by WFI, no chain starts anywhere.
    @kd.Theorem(ForAll([R], wfi(R), terminating(R)))
    def terminating_of_wfi(l):
        Q = l.fix()
        l.intro()

        def no_chain(t):  # t must not be the binder a
            return ForAll([a], Implies(a[0] == t, Not(chain(Q, a))))

        l.have(
            ForAll(
                [x], Implies(ForAll([y], Implies(Q[x, y], no_chain(y))), no_chain(x))
            )
        )
        with l:
            b = l.fix()
            l.intro()
            a1 = l.fix()
            l.intro()
            l.contra()
            # the chain from b continues from a1[1], a successor of b
            shift = Lambda([i], a1[i + 1])
            l.have(chain(Q, shift), by=[chain.defn(Q, a1), chain.defn(Q, shift)])
            l.have(Q[b, a1[1]], by=[chain.defn(Q, a1)])
            l.have(no_chain(a1[1]), by=[])
            l.auto()
        l.have(
            ForAll([x], no_chain(x)), by=[_beta(wfi_elim(Q, Lambda([x], no_chain(x))))]
        )
        l.unfold(terminating)
        a1 = l.fix()
        l.auto()

    @kd.Theorem(ForAll([R], terminating(R) == wfi(R)))
    def terminating_iff_wfi(l):
        Q = l.fix()
        l.auto(by=[wfi_of_terminating(Q), terminating_of_wfi(Q)])

    acyclic = kd.define("acyclic", [R], ForAll([x], Not(plus(R)[x, x])))

    @kd.Theorem(ForAll([R], terminating(R), acyclic(R)))
    def acyclic_of_terminating(l):
        Q = l.fix()
        l.intro()
        l.have(wfi(Q), by=[wfi_of_terminating(Q)])
        l.unfold(acyclic)
        # by WFI: a cycle through b passes through a successor c of b,
        # and then c is on a cycle too
        l.have(
            ForAll(
                [x],
                Implies(
                    ForAll([y], Implies(Q[x, y], Not(plus(Q)[y, y]))),
                    Not(plus(Q)[x, x]),
                ),
            )
        )
        with l:
            b = l.fix()
            l.intro()
            l.contra()
            l.have(plus(Q)[b, b], by=[])
            l.unfold(plus, at=-1)
            c, _ = l.obtain(-1)
            l.have(
                Or(c == b, Exists([z], And(Q[c, z], star(Q)[z, b]))),
                by=[A.star_cases_left(Q, c, b)],
            )
            l.cases(c == b, c != b)
            l.have(plus(Q)[c, c], by=[plus.defn, A.star_refl(Q, c)])
            l.auto()
            l.have(Exists([z], And(Q[c, z], star(Q)[z, b])), by=[])
            d, _ = l.obtain(-1)
            l.have(star(Q)[d, c], by=[A.star_snoc(Q, d, b, c)])
            l.have(plus(Q)[c, c], by=[plus.defn])
            l.auto()
        l.auto(by=[_beta(wfi_elim(Q, Lambda([x], Not(plus(Q)[x, x]))))])

    # Exercise 2.4: R⁺ terminates if R does. By WFI with the motive
    # "everything reachable from x satisfies P".
    @kd.Theorem(ForAll([R], terminating(R), terminating(plus(R))))
    def terminating_plus(l):
        Q = l.fix()
        l.intro()
        l.have(wfi(Q), by=[wfi_of_terminating(Q)])
        l.have(wfi(plus(Q)))
        with l:
            l.unfold(wfi)
            P1 = l.fix()
            hc = l.intro()

            def M(t):  # t must not be the binder y
                return ForAll([y], Implies(star(Q)[t, y], P1[y]))

            l.have(ForAll([x], Implies(ForAll([z], Implies(Q[x, z], M(z))), M(x))))
            with l:
                b = l.fix()
                ih = l.intro()
                # P1 holds at b: its plus-successors pass through a successor
                l.have(ForAll([y], Implies(plus(Q)[b, y], P1[y])))
                with l:
                    c = l.fix()
                    l.intro()
                    l.unfold(plus, at=-1)
                    d, _ = l.obtain(-1)
                    l.specialize(ih, d)
                    l.auto()
                l.specialize(hc, b)
                c = l.fix()
                l.intro()
                l.have(
                    Or(c == b, Exists([z], And(Q[b, z], star(Q)[z, c]))),
                    by=[A.star_cases_left(Q, b, c)],
                )
                l.cases(c == b, c != b)
                l.auto()
                l.have(Exists([z], And(Q[b, z], star(Q)[z, c])), by=[])
                d, _ = l.obtain(-1)
                l.specialize(ih, d)
                l.auto()
            l.have(ForAll([x], M(x)), by=[_beta(wfi_elim(Q, Lambda([x], M(x))))])
            b = l.fix()
            l.specialize(ForAll([x], M(x)), b)
            l.auto(by=[A.star_refl(Q, b)])
        l.auto(by=[terminating_of_wfi(plus(Q))])

    # Exercise 2.4
    @kd.Theorem(ForAll([R], terminating(plus(R)) == terminating(R)))
    def terminating_plus_iff(l):
        Q = l.fix()
        l.split()
        # a chain of R is a chain of R⁺
        l.intro()
        l.unfold(terminating)
        a1 = l.fix()
        l.contra()
        l.have(chain(Q, a1), by=[])
        l.have(chain(plus(Q), a1))
        with l:
            l.unfold(chain)
            i1 = l.fix()
            l.intro()
            l.have(Q[a1[i1], a1[i1 + 1]], by=[chain.defn(Q, a1)])
            l.auto(by=[A.plus_of_rel(Q, a1[i1], a1[i1 + 1])])
        l.auto(by=[terminating.defn(plus(Q))])
        l.intro()
        l.auto(by=[terminating_plus(Q)])

    # The accessible part: elements from which every descent ends.
    acc = kd.define(
        "acc",
        [R, x],
        ForAll(
            [P],
            Implies(
                ForAll([x], Implies(ForAll([y], Implies(R[x, y], P[y])), P[x])),
                P[x],
            ),
        ),
    )

    @kd.Theorem(ForAll([R, x], ForAll([y], Implies(R[x, y], acc(R, y))), acc(R, x)))
    def acc_intro(l):
        Q, b = l.fixes()
        l.intro()
        l.unfold(acc)
        P1 = l.fix()
        l.intro()
        l.have(ForAll([y], Implies(Q[b, y], P1[y])), by=[acc.defn])
        l.auto()

    @kd.Theorem(ForAll([R], ForAll([x], acc(R, x)), wfi(R)))
    def wfi_of_acc(l):
        Q = l.fix()
        l.intro()
        l.unfold(wfi)
        l.fix()
        l.intro()
        b = l.fix()
        l.have(acc(Q, b), by=[])
        l.unfold(acc, at=-1)
        l.auto()

    return WF(
        chain,
        terminating,
        wfi,
        wfi_elim,
        wfi_of_terminating,
        terminating_of_wfi,
        terminating_iff_wfi,
        acyclic,
        acyclic_of_terminating,
        terminating_plus,
        terminating_plus_iff,
        acc,
        acc_intro,
        wfi_of_acc,
    )


@functools.cache
def measure(T: smt.SortRef) -> Measure:
    """Finitely branching reductions and measure functions (§2.2–2.3)."""
    A, W = ars(T), wf(T)
    rpow, star, plus = A.rpow, A.star, A.plus
    chain, terminating, wfi, wfi_elim = W.chain, W.terminating, W.wfi, W.wfi_elim
    wfi_of_terminating, acyclic = W.wfi_of_terminating, W.acyclic
    acyclic_of_terminating = W.acyclic_of_terminating
    R = smt.Const("R", A.Rel)
    p = smt.Const("p", smt.ArraySort(smt.IntSort(), T))
    a = smt.Const("a", smt.ArraySort(smt.IntSort(), T))
    x, y, z = smt.Consts("x y z", T)
    L = smt.Const("L", smt.SeqSort(T))
    F = smt.Const("F", smt.ArraySort(T, smt.SeqSort(T)))

    def mem(y, L):
        return smt.Contains(L, smt.Unit(y))

    # Definition 2.2.3. Finite sets are those contained in some list.
    finitely_branching = kd.define(
        "finitely_branching",
        [R],
        ForAll([x], Exists([L], ForAll([y], Implies(R[x, y], mem(y, L))))),
    )
    globally_finite = kd.define(
        "globally_finite",
        [R],
        ForAll([x], Exists([L], ForAll([y], Implies(star(R)[x, y], mem(y, L))))),
    )
    (succs,), succs_spec = kd.tactics.choose_fun(
        [R, x], Exists([L], ForAll([y], Implies(R[x, y], mem(y, L))))
    )
    (reach,), reach_spec = kd.tactics.choose_fun(
        [R, x], Exists([L], ForAll([y], Implies(star(R)[x, y], mem(y, L))))
    )

    @kd.Theorem(ForAll([R, x, y], finitely_branching(R), R[x, y], mem(y, succs(R, x))))
    def mem_succs(l):
        Q, b, c = l.fixes()
        l.intros()
        l.unfold(finitely_branching, at=0)
        l.specialize(0, b)
        l.auto(by=[succs_spec(Q, b)])

    @kd.Theorem(
        ForAll([R, x, y], globally_finite(R), star(R)[x, y], mem(y, reach(R, x)))
    )
    def mem_reach(l):
        Q, b, c = l.fixes()
        l.intros()
        l.unfold(globally_finite, at=0)
        l.specialize(0, b)
        l.auto(by=[reach_spec(Q, b)])

    @kd.Theorem(ForAll([L, y], mem(y, L), L[smt.IndexOf(L, smt.Unit(y), 0)] == y))
    def nth_index_of(l):
        L1, c = l.fixes()
        l.intro()
        l.auto()

    @kd.Theorem(
        ForAll(
            [L, y, z],
            mem(y, L),
            mem(z, L),
            smt.IndexOf(L, smt.Unit(y), 0) == smt.IndexOf(L, smt.Unit(z), 0),
            y == z,
        )
    )
    def eq_of_index_of_eq(l):
        L1, c, d = l.fixes()
        l.intros()
        l.auto(by=[nth_index_of(L1, c), nth_index_of(L1, d)])

    # Concatenate the lists F[c] for c in L.
    cat = smt.Function("cat", F.sort(), L.sort(), L.sort())
    cat = kd.define(
        "cat",
        [F, L],
        smt.If(
            smt.Length(L) == 0,
            smt.Empty(L.sort()),
            smt.Concat(F[L[0]], cat(F, smt.Extract(L, 1, smt.Length(L) - 1))),
        ),
    )

    @kd.Theorem(
        ForAll([F, L], ForAll([y, z], mem(z, L), mem(y, F[z]), mem(y, cat(F, L))))
    )
    def mem_cat(l):
        F1, L1 = l.fixes()
        l.induct(L1)
        l.auto()
        h, tl = l.fixes()
        l.intro()
        l.auto(by=[cat.defn(F1, smt.Concat(smt.Unit(h), tl))])

    # A path p of length d from i
    @kd.Theorem(
        ForAll(
            [R, p, i, n],
            n >= 0,
            ForAll([k], And(i <= k, k < i + n), R[p[k], p[k + 1]]),
            star(R)[p[i], p[i + n]],
        )
    )
    def star_of_path(l):
        Q, p1, i1, n1 = l.fixes()
        l.intro()
        l.induct(n1, using=int_.induct_nat)
        l.auto(by=[A.star_refl(Q, p1[i1])])
        n2 = l.fix()
        l.intros()
        l.have(star(Q)[p1[i1], p1[i1 + n2]], by=[])
        l.auto(by=[A.star_snoc(Q, p1[i1], p1[i1 + n2], p1[i1 + n2 + 1])])
        l.auto()

    @kd.Theorem(
        ForAll([R, a, i, n], chain(R, a), i >= 0, n >= 0, star(R)[a[i], a[i + n]])
    )
    def star_of_chain(l):
        Q, a1, i1, n1 = l.fixes()
        l.intros()
        l.have(
            ForAll([k], And(i1 <= k, k < i1 + n1), Q[a1[k], a1[k + 1]]),
            by=[chain.defn(Q, a1)],
        )
        l.auto(by=[star_of_path(Q, a1, i1, n1)])

    # Lemma 2.2.4, by WFI: the successors of b are b and the successors of its
    # finitely many direct successors.
    @kd.Theorem(ForAll([R], finitely_branching(R), terminating(R), globally_finite(R)))
    def globally_finite_of_terminating(l):
        Q = l.fix()
        l.intros()
        l.have(wfi(Q), by=[wfi_of_terminating(Q)])

        # fin(t): reach(Q, t) lists every successor of t
        def fin(t):  # t must not be the binder y
            return ForAll([y], Implies(star(Q)[t, y], mem(y, reach(Q, t))))

        l.have(ForAll([x], Implies(ForAll([z], Implies(Q[x, z], fin(z))), fin(x))))
        with l:
            b = l.fix()
            ih = l.intro()
            # b and the successors of its direct successors
            F1 = Lambda([x], reach(Q, x))
            L2 = smt.Concat(smt.Unit(b), cat(F1, succs(Q, b)))
            l.have(ForAll([y], Implies(star(Q)[b, y], mem(y, L2))))
            with l:
                c = l.fix()
                l.intro()
                l.have(
                    Or(c == b, Exists([z], And(Q[b, z], star(Q)[z, c]))),
                    by=[A.star_cases_left(Q, b, c)],
                )
                l.cases(c == b, c != b)
                l.auto()
                l.have(Exists([z], And(Q[b, z], star(Q)[z, c])), by=[])
                d, _ = l.obtain(-1)
                l.have(mem(d, succs(Q, b)), by=[mem_succs(Q, b, d)])
                l.specialize(ih, d)
                l.have(mem(c, reach(Q, d)), by=[])
                l.auto(by=[mem_cat(F1, succs(Q, b))(c, d)])
            l.have(Exists([L], ForAll([y], Implies(star(Q)[b, y], mem(y, L)))))
            with l:
                l.exists(L2)
                l.auto()
            l.auto(by=[reach_spec(Q, b)])
        l.have(ForAll([x], fin(x)), by=[_beta(wfi_elim(Q, Lambda([x], fin(x))))])
        l.unfold(globally_finite)
        b = l.fix()
        l.specialize(ForAll([x], fin(x)), b)
        l.exists(reach(Q, b))
        l.auto()

    # Lemma 2.2.5: an infinite chain stays in the finite set of successors of
    # its start, so by pigeonhole it repeats an element, giving a cycle.
    @kd.Theorem(ForAll([R], acyclic(R), globally_finite(R), terminating(R)))
    def terminating_of_globally_finite(l):
        Q = l.fix()
        l.intros()
        l.unfold(terminating)
        a1 = l.fix()
        l.contra()
        L1 = reach(Q, a1[0])
        l.have(ForAll([y], Implies(star(Q)[a1[0], y], mem(y, L1))), by=[mem_reach])
        l.have(chain(Q, a1), by=[])
        # index of each chain element in L1
        l.have(Exists([g], ForAll([k], g[k] == smt.IndexOf(L1, smt.Unit(a1[k]), 0))))
        with l:
            l.exists(Lambda([k], smt.IndexOf(L1, smt.Unit(a1[k]), 0)))
            l.auto()
        g1, _ = l.obtain(-1)
        N = smt.Length(L1)
        l.have(ForAll([k], And(0 <= k, k <= N), And(0 <= g1[k], g1[k] < N)))
        with l:
            k1 = l.fix()
            l.intro()
            l.have(star(Q)[a1[0], a1[0 + k1]], by=[star_of_chain(Q, a1, 0, k1)])
            l.have(mem(a1[k1], L1), by=[])
            l.auto()
        l.have(
            Exists([i, j], And(0 <= i, i < j, j <= N, g1[i] == g1[j])),
            by=[pigeonhole(N, g1)],
        )
        (i1, j1), _ = l.obtain(-1)
        # a1[i1] = a1[j1] closes a cycle
        l.have(mem(a1[i1], L1), by=[])
        l.have(mem(a1[j1], L1), by=[])
        l.have(a1[i1] == a1[j1], by=[eq_of_index_of_eq(L1, a1[i1], a1[j1])])
        l.have(Q[a1[i1], a1[i1 + 1]], by=[chain.defn(Q, a1)])
        l.have(
            star(Q)[a1[i1 + 1], a1[i1 + 1 + (j1 - i1 - 1)]],
            by=[star_of_chain(Q, a1, i1 + 1, j1 - i1 - 1)],
        )
        l.have(plus(Q)[a1[i1], a1[i1]], by=[plus.defn])
        l.auto(by=[acyclic.defn(Q)])

    @kd.Theorem(
        ForAll(
            [R, x, n],
            n >= 0,
            ForAll(
                [y],
                rpow(R, n, x, y),
                Exists(
                    [p],
                    And(
                        p[0] == x,
                        p[n] == y,
                        ForAll([k], And(0 <= k, k < n), R[p[k], p[k + 1]]),
                    ),
                ),
            ),
        )
    )
    def _path_of_rpow(l):
        Q, b, n1 = l.fixes()
        l.intro()
        l.induct(n1, using=int_.induct_nat)
        c = l.fix()
        l.intro()
        l.exists(Lambda([k], b))
        l.auto(by=[rpow.defn])
        # step: extend the path to w by one more step to c
        n2 = l.fix()
        _, ih = l.intros()
        c = l.fix()
        l.intro()
        l.have(
            Exists([z], And(rpow(Q, n2, b, z), Q[z, c])),
            by=[rpow.defn(Q, n2 + 1, b, c)],
        )
        d, _ = l.obtain(-1)
        l.specialize(ih, d)
        l.have(
            Exists(
                [p],
                And(
                    p[0] == b,
                    p[n2] == d,
                    ForAll([k], And(0 <= k, k < n2), Q[p[k], p[k + 1]]),
                ),
            ),
            by=[],
        )
        p1, _ = l.obtain(-1)
        l.exists(smt.Store(p1, n2 + 1, c))
        l.auto()
        l.auto()

    def is_path(p, t, n, u):
        return And(
            p[0] == t, p[n] == u, ForAll([k], And(0 <= k, k < n), R[p[k], p[k + 1]])
        )

    @kd.Theorem(
        ForAll([R, x, n, y], n >= 0, rpow(R, n, x, y), Exists([p], is_path(p, x, n, y)))
    )
    def path_of_rpow(l):
        """A reduction of length n is a path of n steps."""
        Q, b, n1, c = l.fixes()
        l.intro()
        l.have(_path_of_rpow(Q, b, n1).thm.arg(1), by=[_path_of_rpow(Q, b, n1)])
        l.specialize(-1, c)
        l.auto()

    bounded_by = kd.define(
        "bounded_by", [R, x, k], ForAll([n, y], Implies(rpow(R, n, x, y), n <= k))
    )
    """Every reduction from ``x`` has length at most ``k``."""

    # Exercise 2.6(b), one direction: in an acyclic globally finite relation a
    # path from x visits distinct successors of x, so it is no longer than the
    # list of them.
    @kd.Theorem(
        ForAll(
            [R, x],
            acyclic(R),
            globally_finite(R),
            Exists([k], And(k >= 0, bounded_by(R, x, k))),
        )
    )
    def exists_bounded_by(l):
        Q, b = l.fixes()
        l.intros()
        L1 = reach(Q, b)
        N = smt.Length(L1)
        l.exists(N)
        l.unfold(bounded_by)
        l.split()
        l.auto()
        n1, c = l.fixes()
        l.intro()
        l.contra()
        l.have(n1 >= 0, by=[])
        l.have(
            Exists(
                [p],
                And(
                    p[0] == b,
                    p[n1] == c,
                    ForAll([k], And(0 <= k, k < n1), Q[p[k], p[k + 1]]),
                ),
            ),
            by=[path_of_rpow(Q, b, n1, c)],
        )
        p1, _ = l.obtain(-1)
        # the first N + 1 points of the path are successors of b
        l.have(ForAll([k], And(0 <= k, k <= N), mem(p1[k], L1)))
        with l:
            k1 = l.fix()
            l.intro()
            l.have(star(Q)[p1[0], p1[0 + k1]], by=[star_of_path(Q, p1, 0, k1)])
            l.auto(by=[mem_reach(Q, b, p1[k1])])
        l.have(Exists([g], ForAll([k], g[k] == smt.IndexOf(L1, smt.Unit(p1[k]), 0))))
        with l:
            l.exists(Lambda([k], smt.IndexOf(L1, smt.Unit(p1[k]), 0)))
            l.auto()
        g1, _ = l.obtain(-1)
        l.have(ForAll([k], And(0 <= k, k <= N), And(0 <= g1[k], g1[k] < N)))
        with l:
            k1 = l.fix()
            l.intro()
            l.have(mem(p1[k1], L1), by=[])
            l.auto()
        l.have(
            Exists([i, j], And(0 <= i, i < j, j <= N, g1[i] == g1[j])),
            by=[pigeonhole(N, g1)],
        )
        (i1, j1), _ = l.obtain(-1)
        # two equal points close a cycle
        l.have(mem(p1[i1], L1), by=[])
        l.have(mem(p1[j1], L1), by=[])
        l.have(p1[i1] == p1[j1], by=[eq_of_index_of_eq(L1, p1[i1], p1[j1])])
        l.have(Q[p1[i1], p1[i1 + 1]], by=[])
        l.have(
            star(Q)[p1[i1 + 1], p1[i1 + 1 + (j1 - i1 - 1)]],
            by=[star_of_path(Q, p1, i1 + 1, j1 - i1 - 1)],
        )
        l.have(plus(Q)[p1[i1], p1[i1]], by=[plus.defn])
        l.auto(by=[acyclic.defn(Q)])

    phi = smt.Const("phi", smt.ArraySort(T, smt.IntSort()))
    decreasing = kd.define(
        "decreasing",
        [R, phi],
        ForAll([x, y], Implies(R[x, y], And(phi[y] >= 0, phi[x] > phi[y]))),
    )
    """``phi`` is a monotone embedding of ``R`` into ``(ℕ, >)``."""

    # Soundness of measure functions into ℕ (§2.3)
    @kd.Theorem(ForAll([R, phi], decreasing(R, phi), terminating(R)))
    def terminating_of_decreasing(l):
        Q, phi1 = l.fixes()
        l.intro()
        l.unfold(terminating)
        a1 = l.fix()
        l.contra()
        l.have(chain(Q, a1), by=[])
        l.have(ForAll([n], n >= 0, phi1[a1[n]] <= phi1[a1[0]] - n))
        with l:
            n1 = l.fix()
            l.intro()
            l.induct(n1, using=int_.induct_nat)
            l.auto()
            l.fix()
            l.intros()
            l.auto(by=[chain.defn(Q, a1), decreasing.defn(Q, phi1)])
            l.auto()
        # phi1[a1[phi1[a1[0]] + 1]] is negative
        k1 = smt.If(phi1[a1[0]] >= 0, phi1[a1[0]], 0) + 1
        l.have(phi1[a1[k1]] <= phi1[a1[0]] - k1, by=[])
        l.have(Q[a1[k1 - 1], a1[k1]], by=[chain.defn(Q, a1)])
        l.auto(by=[decreasing.defn(Q, phi1)])

    def least_bound(Q, t, u):
        return And(
            0 <= u,
            bounded_by(Q, t, u),
            ForAll([m], And(0 <= m, m < u), Not(bounded_by(Q, t, m))),
        )

    (height,), height_spec = kd.tactics.choose_fun(
        [R, x], Exists([k], least_bound(R, x, k))
    )
    """``height(R, x)``: the least bound on reductions from ``x``, if any."""

    @kd.Theorem(
        ForAll([R, x], acyclic(R), globally_finite(R), least_bound(R, x, height(R, x)))
    )
    def height_least_bound(l):
        Q, b = l.fixes()
        l.intros()
        l.have(
            Exists([k], And(k >= 0, bounded_by(Q, b, k))), by=[exists_bounded_by(Q, b)]
        )
        k1, _ = l.obtain(-1)
        l.have(
            Exists([k], least_bound(Q, b, k)),
            by=[_beta(exists_least(Lambda([k], bounded_by(Q, b, k)), k1))],
        )
        l.auto(by=[height_spec(Q, b)])

    # Lemma 2.3.3. The measure is the length of the longest reduction.
    @kd.Theorem(
        ForAll(
            [R],
            finitely_branching(R),
            terminating(R) == Exists([phi], decreasing(R, phi)),
        )
    )
    def terminating_iff_exists_decreasing(l):
        Q = l.fix()
        l.intro()
        l.split()
        # ⇐: by the measure
        l.intro()
        phi1, _ = l.obtain(-1)
        l.auto(by=[terminating_of_decreasing(Q, phi1)])
        # ⇒
        l.intro()
        l.have(acyclic(Q), by=[acyclic_of_terminating(Q)])
        l.have(globally_finite(Q), by=[globally_finite_of_terminating(Q)])
        l.exists(Lambda([x], height(Q, x)))
        l.unfold(decreasing)
        b, c = l.fixes()
        l.intro()
        hb, hc = height(Q, b), height(Q, c)
        l.have(least_bound(Q, b, hb), by=[height_least_bound(Q, b)])
        l.have(least_bound(Q, c, hc), by=[height_least_bound(Q, c)])
        # b → c, so hb ≥ 1 and a reduction of length n from c gives one of
        # length n + 1 from b: hb - 1 bounds the reductions from c
        l.have(rpow(Q, 1, b, c), by=[rpow.defn(Q, 1, b, c), rpow.defn(Q, 0, b, b)])
        l.have(hb >= 1, by=[bounded_by.defn(Q, b, hb)])
        l.have(bounded_by(Q, c, hb - 1))
        with l:
            l.unfold(bounded_by)
            n1, d = l.fixes()
            l.intro()
            l.cases(n1 >= 0, n1 < 0)
            l.have(rpow(Q, 1 + n1, b, d), by=[A.rpow_add(Q, n1)])
            l.auto(by=[bounded_by.defn(Q, b, hb)])
            l.auto()
        l.auto()

    return Measure(
        finitely_branching,
        globally_finite,
        star_of_path,
        globally_finite_of_terminating,
        terminating_of_globally_finite,
        path_of_rpow,
        bounded_by,
        exists_bounded_by,
        decreasing,
        terminating_of_decreasing,
        height,
        height_least_bound,
        terminating_iff_exists_decreasing,
    )


@functools.cache
def terminating_of_embedding(T: smt.SortRef, U: smt.SortRef) -> kd.Proof:
    """§2.3: ``R`` terminates if ``phi`` embeds it in a terminating ``S`` on ``U``."""
    WT, WU = wf(T), wf(U)
    R = smt.Const("R", ars(T).Rel)
    S = smt.Const("S", ars(U).Rel)
    phi = smt.Const("phi", smt.ArraySort(T, U))
    x, y = smt.Consts("x y", T)

    @kd.Theorem(
        ForAll(
            [R, S, phi],
            WU.terminating(S),
            ForAll([x, y], Implies(R[x, y], S[phi[x], phi[y]])),
            WT.terminating(R),
        )
    )
    def res(l):
        Q, S1, phi1 = l.fixes()
        l.intros()
        l.unfold(WT.terminating)
        a1 = l.fix()
        l.contra()
        # the image of a chain is a chain
        img = Lambda([i], phi1[a1[i]])
        l.have(WU.chain(S1, img), by=[WT.chain.defn(Q, a1), WU.chain.defn(S1, img)])
        l.auto(by=[WU.terminating.defn(S1)])

    return res
