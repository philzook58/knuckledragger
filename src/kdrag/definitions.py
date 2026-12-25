"""Equations used by tactics to unfold function symbols."""

from typing import Iterable, Sequence

import kdrag.kernel as kernel
import kdrag.smt as smt

defns: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""The active unfolding for each symbol."""
smt.FuncDeclRef.defn = property(lambda self: defns[self].ax)
smt.ExprRef.defn = property(lambda self: defns[self.decl()].ax)


_defined: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""What `define` made for each symbol. Unlike `defns`, `register_definition` does not change it."""

code_equations: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""
What to compute a symbol with, if not its definition. See `register_code_equation`.
"""


def register_definition(defn: kernel.Unfolding) -> None:
    """Use a proved equation as the unfolding for its left-hand symbol."""
    defns[defn.decl] = defn


def register_code_equation(defn: kernel.Unfolding) -> None:
    """
    Compute the left-hand symbol with a proved equation, like Isabelle's `[code]` equations and
    ACL2's `mbe`. The definition can then be the one that is good for proofs. `unfold` and `.defn`
    do not change.

    A symbol that `define` did not make, like one from `kd.tactics.choose_fun`, needs a code
    equation to be computed at all.

    >>> n = smt.Int("n")
    >>> double = define("code_double", [n], n + n)
    >>> pf = kernel.prove(smt.ForAll([n], double(n) == 2 * n), by=[double.defn])
    >>> register_code_equation(kernel.make_unfolding(pf))
    >>> code_equations[double].body
    2*n!...
    >>> double.defn
    |= ForAll(n, code_double(n) == n + n)

    Built-in symbols have their own meaning when they are computed.

    >>> m = smt.Int("m")
    >>> comm = kernel.prove(smt.ForAll([n, m], n + m == m + n))
    >>> register_code_equation(kernel.make_unfolding(comm))
    Traceback (most recent call last):
        ...
    ValueError: ('Only an uninterpreted symbol can have a code equation', +)
    """
    if not smt.is_uninterp(defn.decl):
        raise ValueError(
            "Only an uninterpreted symbol can have a code equation", defn.decl
        )
    code_equations[defn.decl] = defn


def code_equation(decl: smt.FuncDeclRef) -> kernel.Unfolding | None:
    """
    What to compute `decl` with: its code equation, or else what `define` made. This does not
    depend on `register_definition`, which is about proofs.
    """
    return code_equations.get(decl) or _defined.get(decl)


def is_defined(x: smt.ExprRef) -> bool:
    """Return whether the head of an expression has a registered unfolding."""
    return smt.is_app(x) and x.decl() in defns


def check_recursion(
    f: smt.FuncDeclRef,
    args: list[smt.ExprRef],
    body: smt.ExprRef,
    decreases: smt.ExprRef | Sequence[smt.ExprRef] | None = None,
    by: kernel.Proof | Iterable[kernel.Proof] = [],
) -> kernel.Proof | str:
    """
    Check that the guards `kernel.define` puts on the recursive calls in `body` are true, so that
    `f(*args) == body`. Return `|= ForAll([*args, junk], guarded == body)`, where `guarded` returns
    `junk` from each call that does not decrease, or "tail recursive", when there are no guards.

    >>> n, m = smt.Ints("n m")
    >>> fact = smt.Function("fact", smt.IntSort(), smt.IntSort())
    >>> check_recursion(fact, [n], smt.If(n <= 0, 1, n * fact(n - 1)))
    |= ...
    >>> check_recursion(fact, [n], smt.If(n == 0, 1, n * fact(n - 1)))
    Traceback (most recent call last):
        ...
    LemmaError: Recursive calls of `fact` must decrease n, but those in fact(-1) may not.
    Fix the base case, or pass what decreases as `decreases=`, or lemmas as `by=`.

    `decreases` is a term that decreases instead.

    >>> sum_to = smt.Function("sum_to", smt.IntSort(), smt.IntSort(), smt.IntSort())
    >>> body = smt.If(m >= n, 0, m + sum_to(m + 1, n))
    >>> check_recursion(sum_to, [m, n], body, decreases=n - m)
    |= ...

    A list is compared lexicographically: a term may grow if one before it decreases.

    >>> ack = smt.Function("ack", smt.IntSort(), smt.IntSort(), smt.IntSort())
    >>> body = smt.If(m <= 0, n + 1, smt.If(n <= 0, ack(m - 1, 1), ack(m - 1, ack(m, n - 1))))
    >>> check_recursion(ack, [m, n], body, decreases=[m, n])
    |= ...

    If the body is a `Lambda`, the index can decrease. Then `decreases` is a `Lambda` too.

    >>> a = smt.Array("a", smt.IntSort(), smt.IntSort())
    >>> cumsum = smt.Function("cumsum", a.sort(), a.sort())
    >>> body = smt.Lambda([n], smt.If(n <= 0, 0, cumsum(a)[n - 1] + a[n]))
    >>> check_recursion(cumsum, [a], body, decreases=smt.Lambda([n], n))
    |= ...

    If every call is a tail call, some function satisfies the equation even if the calls never end.
    So this does not show that they do. Pass `decreases` to check it.

    >>> check_recursion(fact, [n], smt.If(n == 0, 1, fact(n - 1)))
    'tail recursive'
    """
    if decreases is None and kernel._is_tail_recursive(f, body):
        return "tail recursive"
    sort = body.sort()
    if isinstance(body, smt.QuantifierRef) and body.is_lambda():
        sort = sort.range()
    junk = smt.FreshConst(sort, prefix="junk")
    thm = smt.ForAll(
        [*args, junk], smt.Eq(kernel.guard(f, args, body, decreases, junk), body)
    )
    # Prove it for fresh constants, so that a counterexample says where a call does not decrease
    cs, herb = kernel.herb(thm)
    try:
        return kernel.modus(herb, kernel.prove(herb.thm.arg(0), by=by))
    except kernel.SolverFailure as e:
        model = e.args[-1]
        why = "z3 could not decide"
        if isinstance(model, smt.ModelRef):
            at = [model.eval(c, model_completion=True) for c in cs[: len(args)]]
            why = f"those in {f(*at)} may not"
        what = decreases if decreases is not None else args[0]
        what = ", ".join(map(str, [what] if isinstance(what, smt.ExprRef) else what))
        raise kernel.LemmaError(
            f"Recursive calls of `{f}` must decrease {what}, but {why}.\n"
            "Fix the base case, or pass what decreases as `decreases=`, or lemmas as `by=`."
        ) from e


def _equation(
    f: smt.FuncDeclRef, args: list[smt.ExprRef], body: smt.ExprRef
) -> smt.BoolRef:
    """`ForAll(args, f(*args) == body)`, as `kernel.define` states it"""
    lhs = f(*args)
    thm = smt.Eq(lhs, body)
    return smt.RawForAll(args, thm, patterns=[lhs]) if args else thm


def _unguard(defn: kernel.Unfolding, check: kernel.Proof, thm) -> kernel.Unfolding:
    """`thm`, the equation without guards, from the guarded definition and `check_recursion`"""
    cs, herb = kernel.herb(thm)
    assert isinstance(check.thm, smt.QuantifierRef)
    undef = smt.Const(f"{defn.decl.name()}!undef", check.thm.var_sort(len(cs)))
    # f(cs) == guarded(cs) == body(cs)
    eq = kernel.trans(kernel.instan(cs, defn.ax), kernel.instan([*cs, undef], check))
    return kernel.make_unfolding(kernel.modus(herb, eq))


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

    If the body calls the function, `kernel.define` guards the calls, and `check_recursion` proves
    that the guards are true. By default the first argument must decrease in them, and `decreases`
    supplies another termination measure. The registered definition is without the guards.
    `by` are lemmas for that proof. A call inside `kdrag.contrib.seq.map` needs `map_congr`, which
    says that `map` only applies its function to elements of the list, like Isabelle's `fundef_cong`.
    Passing `admit=True` skips the recursion check when admissions are enabled.

    >>> n = smt.Int("n")
    >>> fact = smt.Function("define_fact", smt.IntSort(), smt.IntSort())
    >>> define("define_fact", [n], smt.If(n <= 0, 1, n * fact(n - 1))).defn
    |= ForAll(n, define_fact(n) == If(n <= 0, 1, n*define_fact(n - 1)))

    >>> import kdrag as kd
    >>> from kdrag.contrib import seq
    >>> Rose = kd.Inductive("DefineRose")
    >>> Rose.declare("Leaf")
    >>> Rose.declare("Node", ("kids", smt.SeqSort(smt.DatatypeSort("DefineRose"))))
    >>> Rose = Rose.create()
    >>> t, x = smt.Consts("t x", Rose)
    >>> copy = smt.Function("define_copy", Rose, Rose)
    >>> body = smt.If(t.is_Leaf, t, Rose.Node(seq.map(smt.Lambda([x], copy(x)), t.kids)))
    >>> define("define_copy", [t], body, by=seq.map_congr(Rose, Rose))
    define_copy

    Returns:
        smt.FuncDeclRef: The function declaration, including for zero arguments.
            Apply it with `()` to obtain a constant expression.
    """
    args = [args] if isinstance(args, smt.ExprRef) else list(args)
    f = smt.Function(name, *[a.sort() for a in args], body.sort())
    thm = _equation(f, args, body)
    previous = _defined.get(f)
    if previous is not None:
        if previous.ax.thm.eq(thm) and (admit or not previous.ax.admit):
            register_definition(previous)
            return f
        # The kernel refuses or admits another definition, before the slow check
        defn = kernel.define(name, args, body, decreases=decreases, admit=admit)
        admit = defn.ax.admit
    check = None
    if not admit and f in kernel._symbols(body):
        check = check_recursion(f, args, body, decreases, by)
    if previous is None:
        # After the check, so that a failure leaves nothing defined
        defn = kernel.define(name, args, body, decreases=decreases, admit=admit)
    if isinstance(check, kernel.Proof):
        defn = _unguard(defn, check, thm)
    register_definition(defn)
    # Like the kernel, keep the first definition, unless it was admitted and this one is checked
    if previous is None or not admit:
        _defined[f] = defn
    return f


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
