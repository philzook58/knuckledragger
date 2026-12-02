"""
Intuitionistic proofs from classical solver calls, aimed at smooth infinitesimal analysis.

SIA is classically inconsistent, so its axioms must never reach the classical kernel.
`IProof` is therefore a separate judgement, not a `kd.Proof`.

`iprove` calls z3, but only on sequents where a classical proof can be turned into an
intuitionistic one (Nadathur, "Correspondences between classical, intuitionistic and
uniform provability", TCS 2000, Theorems 5, 6 and 8). Concretely:

- After introducing the goal's leading ∀, → and ∧, the remaining sequent must avoid the
  rule set of one of those theorems, read off from connective polarities.
- Terms use only uninterpreted sorts and functions, so z3 reasons with pure equality.
  Interpreted theories smuggle in classical facts: over RealSort z3 proves
  `x*x == 0 → x == 0`, which contradicts Kock–Lawvere.
- Arrays are allowed via Select, K and Lambda, but only under Theorem 5, the one class
  that covers extensionality. No binders over array sorts: Skolemizing and then
  λ-abstracting would amount to the axiom of choice.
"""

from dataclasses import dataclass
from typing import Any

import z3

import kdrag.smt as smt
from kdrag.kernel import free_vars, is_fresh_var

# Nadathur's Theorems 5, 6 and 8, as forbidden (connective, polarity) pairs.
# Polarity True is the goal side (right rule); False is the hypothesis side (left rule).
FORBIDDEN = {
    5: {("imp", True), ("or", False)},
    6: {("imp", True), ("all", True)},
    8: {("imp", False), ("or", True), ("ex", True)},
}


def check_term(t: smt.ExprRef, out: set):
    """
    Check that a term only uses uninterpreted sorts and functions, or arrays built from
    Select, K and Lambda. Records ("array", None) in `out` if arrays occur.
    """
    srt = t.sort()
    if isinstance(srt, smt.ArraySortRef):
        if smt.BoolSort() in (srt.range(), srt.domain()):
            raise ValueError("iprove: Bool arrays (sets) not allowed", t)
        out.add(("array", None))
    elif srt.kind() != z3.Z3_UNINTERPRETED_SORT:
        raise ValueError("iprove: sort not allowed", srt, "in", t)
    if smt.is_var(t):
        return
    if isinstance(t, smt.QuantifierRef):  # Lambda
        out.add(("array", None))
        check_term(t.body(), out)
        return
    if smt.is_select(t) or smt.is_const_array(t):
        out.add(("array", None))
    elif not smt.is_uninterp(t):
        raise ValueError("iprove: interpreted symbol not allowed", t)
    for a in t.children():
        check_term(a, out)


def occurrences(f: smt.BoolRef, pol: bool, out: set):
    """Collect the signed connectives of `f` into `out`, checking atoms along the way."""
    if smt.is_true(f) or smt.is_false(f):
        return
    if isinstance(f, smt.QuantifierRef):
        if f.is_lambda():
            raise ValueError("iprove: Bool-valued lambda not allowed", f)
        if any(
            isinstance(f.var_sort(k), smt.ArraySortRef) for k in range(f.num_vars())
        ):
            raise ValueError("iprove: quantifier over an array sort not allowed", f)
        out.add(("all" if f.is_forall() else "ex", pol))
        occurrences(f.body(), pol, out)
    elif smt.is_and(f) or smt.is_or(f):
        out.add(("and" if smt.is_and(f) else "or", pol))
        for c in f.children():
            occurrences(c, pol, out)
    elif smt.is_implies(f):
        out.add(("imp", pol))
        occurrences(f.arg(0), not pol, out)
        occurrences(f.arg(1), pol, out)
    elif smt.is_not(f):  # ¬A is A → ⊥
        out.add(("imp", pol))
        occurrences(f.arg(0), not pol, out)
    elif smt.is_distinct(f) and f.num_args() == 2:  # a ≠ b is (a = b) → ⊥
        out.add(("imp", pol))
        occurrences(f.arg(0) == f.arg(1), not pol, out)
    elif smt.is_eq(f) and f.arg(0).sort() == smt.BoolSort():  # A ↔ B
        out.add(("imp", pol))
        out.add(("imp", not pol))
        for c in f.children():
            occurrences(c, pol, out)
            occurrences(c, not pol, out)
    elif smt.is_eq(f) or smt.is_uninterp(f):
        for a in f.children():  # an atom: p(t1, ..., tn) or t1 == t2
            check_term(a, out)
    else:
        raise ValueError("iprove: connective not allowed", f)


def intros(
    thm: smt.BoolRef, hyps: list[smt.BoolRef]
) -> list[tuple[list[smt.BoolRef], smt.BoolRef]]:
    """
    Apply ∀-I, →-I and ∧-I at the root of the goal, which is always intuitionistic.
    Returns the remaining sequents.
    """
    if isinstance(thm, smt.QuantifierRef) and thm.is_forall():
        vs = [
            smt.FreshConst(thm.var_sort(i), prefix=thm.var_name(i))
            for i in range(thm.num_vars())
        ]
        return intros(smt.substitute_body(thm, *vs), hyps)  # type: ignore
    if smt.is_implies(thm):
        return intros(thm.arg(1), hyps + [thm.arg(0)])
    if smt.is_not(thm):
        return intros(smt.BoolVal(False), hyps + [thm.arg(0)])
    if smt.is_distinct(thm) and thm.num_args() == 2:
        return intros(smt.BoolVal(False), hyps + [thm.arg(0) == thm.arg(1)])
    if smt.is_and(thm):
        return [seq for c in thm.children() for seq in intros(c, hyps)]
    return [(hyps, thm)]


def classify1(thm: smt.BoolRef, hyps: list[smt.BoolRef]) -> tuple[int, bool]:
    """A Nadathur theorem covering `hyps ⊢ thm`, and whether the sequent uses arrays."""
    occs: set = set()
    occurrences(thm, True, occs)
    for h in hyps:
        occurrences(h, False, occs)
    arrays = ("array", None) in occs
    for n, bad in FORBIDDEN.items():
        if n != 5 and arrays:
            continue  # extensionality is a Theorem 5 hypothesis only
        if not (occs & bad):
            return n, arrays
    raise ValueError(
        "iprove: sequent is in no intuitionistic class", sorted(occs, key=str)
    )


def classify(thm: smt.BoolRef, hyps: list[smt.BoolRef]) -> list[tuple[int, bool]]:
    """Classify each sequent left after `intros`."""
    return [classify1(g, hs) for hs, g in intros(thm, hyps)]


@dataclass(frozen=True)
class IProof:
    """
    `thm` holds intuitionistically for every value of the schema variables `fvs`
    (made with `kd.FreshVar`). Deliberately not a `kd.Proof`: SIA's axioms are
    classically inconsistent and must never reach the classical kernel.

    Invariant: schema variables never occur in axioms, and every schema variable
    occurring in `thm` is in `fvs`. So a schema variable is genuinely arbitrary, and
    generalizing over it (`iforall`) or instantiating it (`isubst`) is sound.
    """

    fvs: frozenset[smt.ExprRef]
    thm: smt.BoolRef
    reason: list[Any]

    def __repr__(self):
        return "|=ᵢ " + repr(self.thm)


def _iproof(thm: smt.BoolRef, reason: list[Any], premises: list[IProof]) -> IProof:
    """
    Conclude `thm` from `premises`, taking the union of their schema variables
    (automatic weakening). Adding a variable to a premise's context is sound because,
    by the invariant, it does not occur in that premise's theorem unless already there.
    """
    fvs = frozenset(free_vars(thm)).union(*(p.fvs for p in premises))
    return IProof(fvs, thm, reason)


def iaxiom(thm: smt.BoolRef) -> IProof:
    """Assert an intuitionistic axiom. Axioms may not mention schema variables."""
    if free_vars(thm):
        raise ValueError("iaxiom: axioms must not mention schema variables", thm)
    return IProof(frozenset(), thm, ["axiom"])


def iprove(thm: smt.BoolRef, by: list[IProof] = [], timeout=1000) -> IProof:
    """
    Prove `thm` from `by` with z3, if the sequent is in one of Nadathur's classes.
    Schema variables are constants to z3.

    >>> R = smt.DeclareSort("R")
    >>> lt = smt.Function("lt", R, R, smt.BoolSort())
    >>> x, y, z = smt.Consts("x y z", R)
    >>> trans = iaxiom(smt.ForAll([x, y, z], smt.Implies(smt.And(lt(x, y), lt(y, z)), lt(x, z))))
    >>> iprove(smt.ForAll([x, y, z], smt.Implies(smt.And(lt(x, y), lt(y, z)), lt(x, z))), by=[trans])
    |=ᵢ ForAll([x, y, z], Implies(And(lt(x, y), lt(y, z)), lt(x, z)))
    """
    if not all(isinstance(p, IProof) for p in by):
        raise ValueError("iprove: by= must be IProofs", by)
    ns = classify(thm, [p.thm for p in by])
    s = smt.Solver()
    s.set("timeout", timeout)
    if any(arrays for _, arrays in ns):
        s.set("mbqi", False)  # don't let model-built ite arrays instantiate anything
    for p in by:
        s.add(p.thm)
    s.add(smt.Not(thm))
    res = s.check()
    if res != smt.unsat:
        raise ValueError("iprove: z3 failed", thm, res)
    return _iproof(thm, ["nadathur", [n for n, _ in ns], *by], by)


def instan(pf: IProof, *ts: smt.ExprRef) -> IProof:
    """
    ∀-elimination: from `∀x. P x` conclude `P t`.

    >>> R = smt.DeclareSort("R")
    >>> p = smt.Function("p", R, smt.BoolSort())
    >>> x, c = smt.Consts("x c", R)
    >>> instan(iaxiom(smt.ForAll([x], p(x))), c)
    |=ᵢ p(c)
    """
    if not (isinstance(pf.thm, smt.QuantifierRef) and pf.thm.is_forall()):
        raise ValueError("instan: not a ForAll", pf.thm)
    for t in ts:
        check_term(t, set())
    thm = smt.substitute_body(pf.thm, *ts)
    return _iproof(thm, ["instan", pf, *ts], [pf])  # type: ignore


def modus(ab: IProof, a: IProof) -> IProof:
    """
    Modus ponens: from `A → B` and `A` conclude `B`.

    >>> p, q = smt.Bools("p q")
    >>> modus(iaxiom(smt.Implies(p, q)), iaxiom(p))
    |=ᵢ q
    """
    if not (smt.is_implies(ab.thm) and ab.thm.arg(0).eq(a.thm)):
        raise ValueError("modus: not an implication from", a.thm, ab.thm)
    return _iproof(ab.thm.arg(1), ["modus", ab, a], [ab, a])


def _check_schema_var(pf: IProof, x: smt.ExprRef, rule: str):
    if not (is_fresh_var(x) and x in pf.fvs):
        raise ValueError(f"{rule}: not a schema variable of the proof", x, pf)


def iforall(pf: IProof, *xs: smt.ExprRef) -> IProof:
    """
    ∀-introduction: generalize over schema variables.

    >>> from kdrag import FreshVar
    >>> R = smt.DeclareSort("R")
    >>> p = smt.Function("p", R, smt.BoolSort())
    >>> x = smt.Const("x", R)
    >>> y = FreshVar("y", R)
    >>> iforall(instan(iaxiom(smt.ForAll([x], p(x))), y), y)
    |=ᵢ ForAll(y!..., p(y!...))
    """
    for x in xs:
        _check_schema_var(pf, x, "iforall")
    thm = smt.ForAll(list(xs), pf.thm)
    return IProof(pf.fvs - set(xs), thm, ["iforall", pf, *xs])


def isubst(pf: IProof, *pairs: tuple[smt.ExprRef, smt.ExprRef]) -> IProof:
    """
    Instantiate schema variables: from `φ(x)` conclude `φ(t)`. A Bool schema variable
    only ever occurs as an atom, so it may be replaced by any formula. That makes a
    propositional schema proved once by `iprove` reusable.

    >>> from kdrag import FreshVar
    >>> h, p, q = [FreshVar(n, smt.BoolSort()) for n in "hpq"]
    >>> trans = iprove(smt.Implies(smt.Implies(h, p), smt.Implies(smt.Implies(p, q), smt.Implies(h, q))))
    >>> a, b, c = smt.Bools("a b c")
    >>> isubst(trans, (h, a), (p, b), (q, c))
    |=ᵢ Implies(Implies(a, b), Implies(Implies(b, c), Implies(a, c)))
    """
    for x, t in pairs:
        _check_schema_var(pf, x, "isubst")
        if not x.sort() == t.sort():
            raise ValueError("isubst: sort mismatch", x, t)
        if t.sort() != smt.BoolSort():
            check_term(t, set())
    thm = smt.substitute(pf.thm, *pairs)
    rest = IProof(pf.fvs - {x for x, _ in pairs}, pf.thm, pf.reason)
    return _iproof(thm, ["isubst", pf, *pairs], [rest])
