"""
Inductive relations and recursive functions, without new axioms.

The theorems behind them are proved once per signature, about opaque operators:
`indrel.knaster_tarski` for least fixed points, and `funrec.recursion` for recursion on a
decreasing measure. `indrel.define_indrel` and `funrec.define_rec` instantiate them, so
the only proof about your rules or equation is the one check that z3 does on them:
that the rules are monotone, or that the recursive calls decrease the measure. The
rest needs no proof search: beta reduction, a definition instance, and syntactic checks.
"""

import kdrag as kd
import kdrag.smt as smt


def _simp():
    """A solver that simplifies first, which settles beta reduction without search"""
    return smt.Then("simplify", "smt").solver()


def _beta(pf: kd.kernel.Proof) -> kd.kernel.Proof:
    thm = kd.rewrite.beta(pf.thm)
    return kd.kernel.modus(kd.kernel.prove(smt.Eq(pf.thm, thm), solver=_simp), pf)


def _exact(thm: smt.BoolRef, pf: kd.kernel.Proof) -> kd.kernel.Proof:
    """`pf` restated as the alpha-equivalent `thm`, with no solver"""
    l = kd.Lemma(thm)
    l.exact(pf(*l.fixes()))
    return l.qed()


def _modus(l, imp) -> smt.BoolRef:
    """
    Add the conclusion of `imp`, a proof or hypothesis `H → C`, to the context of `l`.
    `H` must be in the context, which is checked syntactically rather than by z3.
    """
    thm = imp.thm if isinstance(imp, kd.kernel.Proof) else imp
    ctx = l.top_goal().ctx
    l.have(thm.arg(1))
    l.apply(
        imp
        if isinstance(imp, kd.kernel.Proof)
        else next(i for i, c in enumerate(ctx) if c.eq(imp))
    )
    l.assumption()
    return thm.arg(1)
