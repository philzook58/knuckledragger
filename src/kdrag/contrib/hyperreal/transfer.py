"""
The transfer principle (Goldblatt §4.5), proved one formula at a time.

A *star formula* quantifies over sequences `Array(Int, T)`, Goldblatt's *T,
and its atoms are *star predicates*: defined predicates whose body is
`U[λn. …]`, like `hlt(X, Y) := U[λn. X[n] < Y[n]]`. `los(G)` proves Łoś's
theorem for G (§4.6): `G == U[λn. B(n)]`, where B is G read at index n. It
recurses on G as Goldblatt describes but does not carry out:

- an atom is its definition, with star-valued terms evaluated at n;
- ¬, ∧, ∨, →, ↔ use the large-set facts of `star` (Goldblatt Facts 2.5);
- ∃X uses pointwise choice of a witness, and ∀X of a counterexample.

When G has no free sequence variables, B does not depend on n and `transfer`
returns `G == B`: the star formula is equivalent to the standard one. This
mirrors Isabelle's `transfer` method (`transfer_principle.ML`), which also
works by intro rules for each connective rather than by a single theorem.
"""

import itertools

import kdrag as kd
import kdrag.smt as smt
from kdrag import prove
from kdrag.smt import (
    And,
    ArraySortRef,
    Exists,
    ForAll,
    Implies,
    IntSort,
    Lambda,
    Not,
    Or,
)

from kdrag.smt import IntVal
from kdrag.theories.real.rseq import eventually

from .star import (
    P,
    Q,
    U,
    U_and,
    U_const,
    U_iff,
    U_imp,
    U_mono,
    U_not,
    U_of_eventually,
    U_or,
    n,
)


class TransferError(Exception):
    pass


def _arr(e: smt.ExprRef) -> smt.ArrayRef:
    assert isinstance(e, smt.ArrayRef)
    return e


def _bool(e: smt.ExprRef) -> smt.BoolRef:
    assert isinstance(e, smt.BoolRef)
    return e


# The large-set facts restated pointwise. `los` instantiates them at lambdas
# whose bodies hold quantifiers; matching `~(λn. B)` against `λn. ¬B` would
# make z3 prove an extensional equality under those quantifiers.
def _pointwise(thm: smt.QuantifierRef, setlem: kd.Proof, eqs) -> kd.Proof:
    """Restate a set-operator lemma at fixed P, Q via the given set identities."""
    l = kd.Lemma(thm)
    P1, Q1 = l.fixes() if thm.num_vars() == 2 else (l.fix(), None)
    for lhs, rhs in eqs(P1, Q1):
        l.have(smt.Eq(lhs, rhs), by=[])
    l.auto(by=[setlem(P1, Q1) if Q1 is not None else setlem(P1)])
    return l.qed()


_U_and = _pointwise(
    ForAll([P, Q], smt.Eq(U[Lambda(n, And(P[n], Q[n]))], And(U[P], U[Q]))),
    U_and,
    lambda P, Q: [(Lambda(n, And(P[n], Q[n])), P & Q)],
)
_U_or = _pointwise(
    ForAll([P, Q], smt.Eq(U[Lambda(n, Or(P[n], Q[n]))], Or(U[P], U[Q]))),
    U_or,
    lambda P, Q: [(Lambda(n, Or(P[n], Q[n])), P | Q)],
)
_U_not = _pointwise(
    ForAll(P, smt.Eq(U[Lambda(n, Not(P[n]))], Not(U[P]))),
    U_not,
    lambda P, Q: [(Lambda(n, Not(P[n])), ~P)],
)
_U_imp = _pointwise(
    ForAll([P, Q], smt.Eq(U[Lambda(n, Implies(P[n], Q[n]))], Implies(U[P], U[Q]))),
    U_imp,
    lambda P, Q: [(Lambda(n, Implies(P[n], Q[n])), ~P | Q)],
)


@kd.Theorem(ForAll([P, Q], U[P], ForAll(n, P[n], Q[n]), U[Q]))
def _U_mono(l):
    P1, Q1 = l.fixes()
    l.intros()
    l.have(P1 <= Q1, by=[])
    l.auto(by=[U_mono(P1, Q1)])


def _is_star_sort(T: smt.SortRef) -> bool:
    return (
        isinstance(T, ArraySortRef)
        and T.domain() == IntSort()
        and T == smt.ArraySort(IntSort(), T.range())
    )


def _is_star_pred(d: smt.FuncDeclRef) -> bool:
    """A defined predicate whose definition is `U[λn. …]`."""
    defn = kd.kernel.defns.get(d)
    return defn is not None and smt.is_select(defn.body) and defn.body.arg(0).eq(U)


def _star_decls(e: smt.ExprRef) -> list[smt.FuncDeclRef]:
    """Defined star predicates and star-valued functions occurring in e."""
    out = []
    todo = [e]
    while todo:
        t = todo.pop()
        if isinstance(t, smt.QuantifierRef):
            todo.append(t.body())
        elif smt.is_app(t):
            d = t.decl()
            if d in kd.kernel.defns and (_is_star_pred(d) or _is_star_sort(d.range())):
                if not any(d.eq(d1) for d1 in out):
                    out.append(d)
            todo.extend(t.children())
    return out


def _unfold_star(e: smt.ExprRef) -> tuple[smt.ExprRef, kd.Proof]:
    """Unfold star predicates and star-valued functions to a fixpoint."""
    p = prove(smt.Eq(e, e))
    while decls := _star_decls(e):
        e1, p1 = kd.kernel.unfold(e, decls)
        p = prove(smt.Eq(p.thm.arg(0), e1), by=[p, p1])
        e = e1
    return e, p


def _mentions_star(e: smt.ExprRef) -> bool:
    if isinstance(e, smt.QuantifierRef):
        return _mentions_star(e.body())
    if smt.is_app(e):
        if e.eq(U) or _is_star_pred(e.decl()):
            return True
        return any(_mentions_star(c) for c in e.children())
    return False


def _std_var(X: smt.ExprRef, T: smt.SortRef, avoid: smt.ExprRef) -> smt.ExprRef:
    """A standard variable named after the star binder X, e.g. X ↦ x."""
    name = X.decl().name().split("!")[0].lower()
    x = smt.Const(name, T)
    return x if kd.utils.free_in([x], avoid) else smt.FreshConst(T, prefix=name)


_picks = itertools.count()


def _choice(x: smt.ExprRef, P: smt.BoolRef) -> tuple[smt.ArrayRef, kd.Proof, kd.Proof]:
    """
    A sequence Xp choosing, at each index n, an x with P(n, x) if one exists.

    Returns `(Xp, spec, at)` with `spec : ∀n. (∃x. P(n, x)) → P(n, f(n))` and
    `at : ∀n. Xp[n] == f(n)` for a Skolem function f. Xp is a defined constant
    applied to P's parameters, not a lambda, so no beta redexes arise.
    """
    nv = kd.FreshVar("n", IntSort())
    (f_nv,), spec = kd.kernel.obtain(Exists(x, smt.substitute(P, (n, nv))))
    params = [c for c in f_nv.children() if not c.eq(nv)]
    pick = kd.define(
        f"star_pick{next(_picks)}", params, Lambda(n, smt.substitute(f_nv, (nv, n)))
    )
    Xp = _arr(pick(*params))
    at = prove(smt.Eq(Xp[nv], f_nv), by=[pick.defn])
    return Xp, kd.kernel.generalize([nv], spec), kd.kernel.generalize([nv], at)


def _los_binder(G: smt.QuantifierRef) -> tuple[smt.BoolRef, kd.Proof]:
    """Łoś for ∃X or ∀X over one sequence variable."""
    T = G.var_sort(0)
    if not _is_star_sort(T):
        raise TransferError(f"bound variable of non-star sort {T} in {G}")
    T = T.range()
    name = G.var_name(0)
    Xv = _arr(kd.FreshVar(name, smt.ArraySort(IntSort(), T)))
    body = _bool(smt.substitute_body(G, Xv))
    B1, p1 = los(body)
    x = _std_var(smt.Const(name, T), T, B1)
    B1x = smt.substitute(B1, (Xv[n], x))
    if not kd.utils.free_in([Xv], B1x):
        raise TransferError(f"{name} is used other than pointwise in {B1}")
    p1 = kd.kernel.generalize([Xv], p1)  # ∀X. body(X) == U[λn. B1(X[n])]
    if G.is_exists():
        B = Exists(x, B1x)
    else:
        B = ForAll(x, B1x)
    rhs = U[Lambda(n, B)]
    Xp, spec, pick_at = _choice(x, B1x if G.is_exists() else Not(B1x))
    B1p = smt.substitute(B1, (Xv, Xp))
    # Pointwise, B1(X[n]) relates to B by ∃-intro or ∀-elim at X[n] ...
    lp = kd.Lemma(ForAll(n, Implies(B1, B) if G.is_exists() else Implies(B, B1)))
    m = lp.fix()
    h = lp.intro()
    if G.is_exists():
        lp.exists(Xv[m])
    else:
        lp.specialize(h, Xv[m])
    lp.auto()
    lp = kd.kernel.generalize([Xv], lp.qed())
    # ... and to the chosen sequence by the choice spec: a witness where one
    # exists, or a counterexample unless B holds. `subst` moves between
    # Xp[m] and the Skolem term it names, under any binders.
    lq = kd.Lemma(ForAll(n, Implies(B, B1p) if G.is_exists() else Implies(B1p, B)))
    m = lq.fix()
    lq.intro()
    spec_m = kd.kernel.instan([m], spec)
    eq_m = kd.kernel.instan([m], pick_at)
    _, at_m = kd.kernel.subst(smt.substitute(B1p, (n, m)), [eq_m])
    if G.is_forall():
        x0 = lq.fix()
        lq.contra()
        # x0 is a counterexample, so the chosen one is too.
        lq.have(spec_m.thm.arg(0))
        with lq:
            lq.exists(x0)
            lq.auto()
    lq.auto(by=[spec_m, at_m])
    lq = lq.qed()
    # The two directions, with ∃/∀ steps explicit: z3's own search stalls on
    # equivalences between nested quantifiers.
    p1_Xp = p1(Xp)
    l1 = kd.Lemma(Implies(G, rhs))
    l2 = kd.Lemma(Implies(rhs, G))
    if G.is_exists():
        X1, _ = l1.obtain(l1.intro())
        assert isinstance(X1, smt.ExprRef)
        B1_1 = smt.substitute(B1, (Xv, X1))
        l1.auto(by=[p1(X1), lp(X1), _U_mono(Lambda(n, B1_1), Lambda(n, B))])
        l2.intro()
        l2.exists(Xp)
        l2.auto(by=[p1_Xp, _U_mono(Lambda(n, B), Lambda(n, B1p)), lq])
    else:
        h = l1.intro()
        l1.specialize(h, Xp)
        l1.auto(by=[p1_Xp, _U_mono(Lambda(n, B1p), Lambda(n, B)), lq])
        l2.intro()
        X1 = l2.fix()
        B1_1 = smt.substitute(B1, (Xv, X1))
        l2.auto(by=[p1(X1), lp(X1), _U_mono(Lambda(n, B), Lambda(n, B1_1))])
    return B, _iff(l1.qed(), l2.qed())


_a, _b = smt.Bools("a b")
_iff_intro = prove(ForAll([_a, _b], Implies(_a, _b), Implies(_b, _a), smt.Eq(_a, _b)))


def _iff(fwd: kd.Proof, bwd: kd.Proof) -> kd.Proof:
    """`A == B` from `A → B` and `B → A`, by kernel steps only. A and B are
    quantified formulas; a z3 call here could loop instantiating them."""
    A, B = fwd.thm.arg(0), fwd.thm.arg(1)
    step = kd.kernel.instan([A, B], _iff_intro)
    return kd.kernel.modus(kd.kernel.modus(step, fwd), bwd)


def _as_list(w) -> list:
    return list(w) if isinstance(w, (list, tuple)) else [w]


def _curry(G: smt.QuantifierRef) -> tuple[smt.BoolRef, kd.Proof]:
    """`|= Q[x, ys]. φ == Q x. Q ys. φ`, with the quantifier steps explicit."""
    vs, body = kd.utils.open_binder(G)
    Q = ForAll if G.is_forall() else Exists
    inner = Q(vs[0], Q(vs[1:], body))
    l1, l2 = kd.Lemma(Implies(G, inner)), kd.Lemma(Implies(inner, G))
    h1, h2 = l1.intro(), l2.intro()
    if G.is_forall():
        xs = [l1.fix(), *_as_list(l1.fixes())]
        l1.specialize(h1, *xs)
        xs = _as_list(l2.fixes())
        l2.specialize(l2.specialize(h2, xs[0]), *xs[1:])
    else:
        ws, _ = l1.obtain(h1)
        ws = _as_list(ws)
        l1.exists(ws[0])
        l1.exists(*ws[1:])
        w0, h3 = l2.obtain(h2)
        ws, _ = l2.obtain(h3)
        l2.exists(w0, *_as_list(ws))
    l1.auto()
    l2.auto()
    return inner, _iff(l1.qed(), l2.qed())


def los(G: smt.BoolRef) -> tuple[smt.BoolRef, kd.Proof]:
    """
    Łoś's theorem for one star formula: `(B, |= G == U[λn. B])`.

    B mentions the bound index `n` of `star` wherever G has a free sequence
    variable X, as `X[n]`.
    """
    if not _mentions_star(G):
        # A standard formula: U[λn. G] == G.
        return G, U_const(G)
    if smt.is_app(G) and _is_star_pred(G.decl()):
        e, p = _unfold_star(G)
        B = _bool(kd.rewrite.beta(smt.Select(e.arg(1), n)))
        return B, prove(smt.Eq(G, U[Lambda(n, B)]), by=[p])
    if smt.is_select(G) and G.arg(0).eq(U):
        e, p = _unfold_star(G)
        B = _bool(kd.rewrite.beta(smt.Select(e.arg(1), n)))
        return B, prove(smt.Eq(G, U[Lambda(n, B)]), by=[p])
    if smt.is_not(G):
        B1, p1 = los(G.arg(0))
        return Not(B1), prove(
            smt.Eq(G, U[Lambda(n, Not(B1))]), by=[p1, _U_not(Lambda(n, B1))]
        )
    if smt.is_and(G) or smt.is_or(G):
        op, lem = (And, _U_and) if smt.is_and(G) else (Or, _U_or)
        B, p = los(G.arg(0))
        Bs = [B]
        acc = G.arg(0)
        for i in range(1, G.num_args()):
            B2, p2 = los(G.arg(i))
            Bs.append(B2)
            acc = op(acc, G.arg(i))
            p = prove(
                smt.Eq(acc, U[Lambda(n, op(B, B2))]),
                by=[p, p2, lem(Lambda(n, B), Lambda(n, B2))],
            )
            B = op(B, B2)
        # Flatten the nested binary op back to G's shape.
        flat = op(*Bs)
        return flat, prove(smt.Eq(G, U[Lambda(n, flat)]), by=[p])
    if smt.is_implies(G):
        B1, p1 = los(G.arg(0))
        B2, p2 = los(G.arg(1))
        B = Implies(B1, B2)
        return B, prove(
            smt.Eq(G, U[Lambda(n, B)]),
            by=[p1, p2, _U_imp(Lambda(n, B1), Lambda(n, B2))],
        )
    if smt.is_eq(G) and G.arg(0).sort() == smt.BoolSort():
        B1, p1 = los(G.arg(0))
        B2, p2 = los(G.arg(1))
        B = smt.Eq(B1, B2)
        return B, prove(
            smt.Eq(G, U[Lambda(n, B)]), by=[p1, p2, U_iff(Lambda(n, B1), Lambda(n, B2))]
        )
    if isinstance(G, smt.QuantifierRef) and not G.is_lambda():
        if G.num_vars() == 1:
            return _los_binder(G)
        # Peel one binder at a time.
        inner, p0 = _curry(G)
        B, p = los(inner)
        return B, kd.kernel.trans(p0, p)
    raise TransferError(f"no transfer rule for {G}")


def transfer(G: smt.BoolRef) -> kd.Proof:
    """
    `|= G == G°`, where G° is the standard formula that the star formula G
    transfers to. If G has free sequence variables, G° is Łoś's `U[λn. …]`.

    Typical use: `prove(thm, by=[transfer(thm), standard_fact])`.
    """
    B, p = los(G)
    if not kd.utils.free_in([n], B):
        return p
    # G == U[λn. B] == B, chained in the kernel: a z3 call would have to see
    # through the quantifiers in B.
    return kd.kernel.trans(p, U_const(B))


def by_transfer(thm: smt.BoolRef, by=()) -> kd.Proof:
    """Prove a star sentence from the standard sentence it transfers to."""
    return prove(thm, by=[transfer(thm), *by])


_eq_mp = prove(ForAll([_a, _b], smt.Eq(_a, _b), _b, _a))


def transfer_from(G: smt.BoolRef, std: kd.Proof) -> kd.Proof:
    """Prove the star sentence G from a proof of its standard transfer, by
    kernel steps only. Use it when the standard side needs its own proof."""
    t = transfer(G)
    if not std.thm.eq(t.thm.arg(1)):
        raise TransferError(f"{std.thm} is not the transfer of {G}")
    step = kd.kernel.instan([t.thm.arg(0), t.thm.arg(1)], _eq_mp)
    return kd.kernel.modus(kd.kernel.modus(step, t), std)


def almost_all(l, facts: smt.BoolRef, hyps, prove_at, cutoff=IntVal(0)):
    """
    Prove star `facts` in the proof state `l` from a pointwise proof.

    Łoś reduces the facts to `U[λn. B(n)]`. `prove_at(lp, m)` proves B(m) in
    a lemma whose context holds `hyps` and `m > cutoff`; the facts follow
    since every tail is large. `hyps` must hold in `l`'s context.
    """
    los = transfer(facts)
    big = los.thm.arg(1).arg(1)
    lp = kd.Lemma(Implies(And(*hyps), ForAll(n, n > cutoff, smt.Select(big, n))))
    lp.intro()
    m0 = lp.fix()
    lp.intro()
    prove_at(lp, m0)
    l.have(ForAll(n, n > cutoff, smt.Select(big, n)), by=[lp.qed()])
    l.have(eventually(big))
    with l:
        l.unfold(eventually)
        l.exists(cutoff)
        l.auto()
    l.have(facts, by=[los, U_of_eventually(big)])
