"""Equations used by tactics to unfold function symbols."""

from typing import Iterable, Sequence

import kdrag.config as config
import kdrag.kernel as kernel
import kdrag.smt as smt

defns: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""The active unfolding for each symbol."""
smt.FuncDeclRef.defn = property(lambda self: defns[self].ax)
smt.ExprRef.defn = property(lambda self: defns[self.decl()].ax)


_defined: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""What `define` made for each symbol. Unlike `defns`, `register_definition` does not change it."""

_code_definitions: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""
What to compute a symbol with, if not its definition. See `register_code_definition`.
"""


def register_definition(defn: kernel.Unfolding) -> None:
    """Use a proved equation as the unfolding for its left-hand symbol."""
    defns[defn.decl] = defn


def register_code_definition(defn: kernel.Unfolding) -> None:
    """
    Compute the left-hand symbol with a proved equation, like Isabelle's `[code]` equations and
    ACL2's `mbe`. The definition can then be the one that is good for proofs. `unfold` and `.defn`
    do not change.

    A symbol that `define` did not make, like one from `kd.tactics.choose_fun`, needs a code
    equation to be computed at all.

    >>> n = smt.Int("n")
    >>> double = define("code_double", [n], n + n)
    >>> pf = kernel.prove(smt.ForAll([n], double(n) == 2 * n), by=[double.defn])
    >>> register_code_definition(kernel.make_unfolding(pf))
    >>> code_definition(double).body
    2*n!...
    >>> double.defn
    |= ForAll(n, code_double(n) == n + n)

    Built-in symbols have their own meaning when they are computed.

    >>> m = smt.Int("m")
    >>> comm = kernel.prove(smt.ForAll([n, m], n + m == m + n))
    >>> register_code_definition(kernel.make_unfolding(comm))
    Traceback (most recent call last):
        ...
    ValueError: ('Only an uninterpreted symbol can have a code definition', +)
    """
    if not smt.is_uninterp(defn.decl):
        raise ValueError(
            "Only an uninterpreted symbol can have a code definition", defn.decl
        )
    _code_definitions[defn.decl] = defn


def code_definition(decl: smt.FuncDeclRef) -> kernel.Unfolding | None:
    """
    What to compute `decl` with: its code definition, or else what `define` made. This does not
    depend on `register_definition`, which is about proofs.
    """
    return _code_definitions.get(decl) or _defined.get(decl)


def is_defined(x: smt.ExprRef) -> bool:
    """Return whether the head of an expression has a registered unfolding."""
    return smt.is_app(x) and x.decl() in defns


def define(
    name: str,
    args: smt.ExprRef | list[smt.ExprRef],
    body: smt.ExprRef,
    decreases: smt.ExprRef | Sequence[smt.ExprRef] | None = None,
    admit=False,
    by: kernel.Proof | Iterable[kernel.Proof] = [],
) -> smt.FuncDeclRef:
    """
    Define a function and register its unfolding.

    For recursive definitions, `decreases` supplies a termination measure. By
    default the kernel checks whether the first argument decreases, and `by` are
    lemmas for that proof. Only if the check fails, `diagnose.suggest_decreases`
    looks for a `decreases` to suggest in the error. Passing `admit=True` skips
    the recursion check when admissions are enabled.

    >>> n = smt.Int("n")
    >>> half = define("define_half", [n], n / 2)
    >>> smaller = kernel.prove(smt.ForAll([n], n > 0, half(n) < n), by=[half.defn])
    >>> log2 = smt.Function("define_log2", smt.IntSort(), smt.IntSort())
    >>> define("define_log2", [n], smt.If(n <= 1, 0, 1 + log2(half(n))), by=smaller).defn
    |= ForAll(n, define_log2(n) == If(n <= 1, 0, 1 + define_log2(define_half(n))))

    Returns:
        smt.FuncDeclRef: The function declaration, including for zero arguments.
            Apply it with `()` to obtain a constant expression.
    """
    # A generator could not be used again to look for a suggestion
    by = [by] if isinstance(by, kernel.Proof) else list(by)
    try:
        defn = kernel.define(name, args, body, decreases=decreases, admit=admit, by=by)
    except (kernel.DecreaseError, TimeoutError) as e:
        if config.diagnose:
            from kdrag.diagnose import suggest_decreases  # it imports this module

            vs = [args] if isinstance(args, smt.ExprRef) else args
            f = smt.Function(name, *[v.sort() for v in vs], body.sort())
            found = suggest_decreases(f, vs, body, by)
            if found is not None:
                e.add_note(f"✅ passes with decreases={found}")
        raise
    register_definition(defn)
    # Like the kernel, keep the first definition, unless it was admitted and this one is checked
    if defn.decl not in _defined or not defn.ax.admit:
        _defined[defn.decl] = defn
    return defn.decl


def unfold(
    e: smt.ExprRef, decls: Sequence[smt.FuncDeclRef]
) -> tuple[smt.ExprRef, kernel.Proof]:
    """
    Unfold function definitions in an expression.

    >>> x,y = smt.Ints("x y")
    >>> f = define("f", [x,y], x + 2*y)
    >>> g = define("g", [x,y], f(x,y) + 1)
    >>> unfold(f(42,13) + g(7,8), [f])
    (42 + 2*13 + g(7, 8), |= f(42, 13) + g(7, 8) == 42 + 2*13 + g(7, 8))
    >>> unfold(f(42,13) + g(7,8), [f,g])
    (42 + 2*13 + f(7, 8) + 1, |= f(42, 13) + g(7, 8) == 42 + 2*13 + f(7, 8) + 1)
    """
    assert all(isinstance(d, smt.FuncDeclRef) and d in defns for d in decls), (
        "All decls must be defined functions",
    )
    return kernel.unfold_defns(e, [defns[d] for d in decls])
