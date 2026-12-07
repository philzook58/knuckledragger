"""
Schema variables: constants that may later be generalized to a ∀.

Moved out of the kernel. State the ∀ first instead, with `ForAll(...).by(...)`,
`ForAll(...).fun(lambda x, goal: ...)`, or a `Theorem` with `fix`.

Warning: `generalize` and `substitute_fresh_vars` are only sound if no proof about
the variable mentions a constant chosen against it. A `herb` or `obtain` lemma
about a formula containing a FreshVar does, and generalizing it derives False:
`herb(ForAll([x], x != v))` gives `c != v -> ForAll(x, x != v)`, and generalizing
`v` then instantiating `v := c + 1` refutes `ForAll(x, x != c + 1)`.
"""

from dataclasses import dataclass

import kdrag as kd
import kdrag.smt as smt


@dataclass(frozen=True)
class _FreshVarEvidence(kd.kernel.Judgement):
    """
    Do not instantiate this class directly. Use `FreshVar`.
    Holding it is evidence that the variable was generated freshly, so it is generic.
    """

    v: smt.ExprRef


def FreshVar(prefix: str, sort: smt.SortRef, assume=None) -> smt.ExprRef:
    """
    Generate a fresh schema variable, implicitly universally quantified.
    Never assert axioms like `v == t` about it.

    >>> FreshVar("x", smt.IntSort()).fresh_evidence
    _FreshVarEvidence(v=x!...)
    """
    v = smt.FreshConst(sort, prefix=prefix)
    v.fresh_evidence = _FreshVarEvidence(v)  # type: ignore
    if assume is not None:
        v.assume = assume(v)  # type: ignore
    return v


def FreshVars(names: str, sort: smt.SortRef) -> list[smt.ExprRef]:
    """Schema variables with the given names and sort."""
    return [FreshVar(name, sort) for name in names.split()]


def is_fresh_var(v: smt.ExprRef) -> bool:
    """
    >>> is_fresh_var(FreshVar("x", smt.IntSort()))
    True
    >>> is_fresh_var(smt.Int("x"))
    False
    """
    evidence = getattr(v, "fresh_evidence", None)
    return isinstance(evidence, _FreshVarEvidence) and evidence.v.eq(v)


def generalize(vs: list[smt.ExprRef], pf: kd.Proof) -> kd.Proof:
    """
    Generalize a theorem over schema variables. See the module warning.

    >>> x = FreshVar("x", smt.IntSort())
    >>> generalize([x], kd.prove(x + 1 > x))
    |= ForAll(x!..., x!... + 1 > x!...)
    """
    assert all(is_fresh_var(v) for v in vs)
    assert isinstance(pf, kd.Proof)
    return kd.axiom(smt.RawForAll(vs, pf.thm), by=["generalize", vs, pf])


ForAllI = generalize


def open_binder(pf: kd.Proof) -> tuple[list[smt.ExprRef], kd.Proof]:
    """
    Open a proof with schema variables so that it can be reconstructed by `generalize`.

    >>> x, y = smt.Reals("x y")
    >>> open_binder(kd.prove(smt.ForAll([x, y], x + y + 1 > x + y)))
    ([x!..., y!...], |= x!... + y!... + 1 > x!... + y!...)
    """
    thm = pf.thm
    assert isinstance(pf, kd.Proof) and isinstance(thm, smt.QuantifierRef)
    vs = [FreshVar(thm.var_name(n), thm.var_sort(n)) for n in range(thm.num_vars())]
    return vs, pf(*vs)


def substitute_fresh_vars(pf: kd.Proof, *subst) -> kd.Proof:
    """
    Substitute schema variables in a theorem. See the module warning.

    >>> x = FreshVar("x", smt.IntSort())
    >>> substitute_fresh_vars(kd.prove(x == x), (x, smt.IntVal(42)))
    |= 42 == 42
    """
    assert all(is_fresh_var(v) for v, _ in subst) and isinstance(pf, kd.Proof)
    return kd.axiom(
        smt.substitute(pf.thm, *subst), by=["substitute_fresh_vars", pf, subst]
    )
