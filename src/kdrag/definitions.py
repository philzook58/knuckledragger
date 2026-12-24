"""Equations used by tactics to unfold function symbols."""

from typing import Sequence

import kdrag.kernel as kernel
import kdrag.smt as smt

defns: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""The active unfolding for each symbol."""
smt.FuncDeclRef.defn = property(lambda self: defns[self].ax)
smt.ExprRef.defn = property(lambda self: defns[self.decl()].ax)


code_equations: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""
What to compute a symbol with, if not its definition, which can then be the one that is good for
proofs. This is like Isabelle's `[code]` equations and ACL2's `mbe`. `kdrag.contrib.wasm` uses it.
"""


def register_definition(defn: kernel.Unfolding) -> None:
    """Use a proved equation as the unfolding for its left-hand symbol."""
    defns[defn.decl] = defn


def register_code_equation(defn: kernel.Unfolding) -> None:
    """
    Compute the left-hand symbol with a proved equation. `unfold` and `.defn` do not change.

    >>> n = smt.Int("n")
    >>> double = define("code_double", [n], n + n)
    >>> pf = kernel.prove(smt.ForAll([n], double(n) == 2 * n), by=[double.defn])
    >>> register_code_equation(kernel.make_unfolding(pf))
    >>> code_equations[double].body
    2*n!...
    >>> double.defn
    |= ForAll(n, code_double(n) == n + n)
    """
    code_equations[defn.decl] = defn


def is_defined(x: smt.ExprRef) -> bool:
    """Return whether the head of an expression has a registered unfolding."""
    return smt.is_app(x) and x.decl() in defns


def define(
    name: str,
    args: smt.ExprRef | list[smt.ExprRef],
    body: smt.ExprRef,
    decreases: smt.ExprRef | Sequence[smt.ExprRef] | None = None,
    admit=False,
) -> smt.FuncDeclRef:
    """
    Define a function and register its unfolding.

    For recursive definitions, `decreases` supplies a termination measure. By
    default the kernel checks whether the first argument decreases. Passing
    `admit=True` skips the recursion check when admissions are enabled.

    Returns:
        smt.FuncDeclRef: The function declaration, including for zero arguments.
            Apply it with `()` to obtain a constant expression.
    """
    defn = kernel.define(name, args, body, decreases=decreases, admit=admit)
    register_definition(defn)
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
