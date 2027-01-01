"""Equations used by tactics to unfold function symbols."""

import functools
import itertools
from typing import Iterable, Sequence

import kdrag.kernel as kernel
import kdrag.smt as smt

defns: dict[smt.FuncDeclRef, kernel.Unfolding] = {}
"""The active unfolding for each symbol."""
smt.FuncDeclRef.defn = property(lambda self: defns[self].ax)
smt.ExprRef.defn = property(lambda self: defns[self.decl()].ax)
smt.FuncDeclRef.eqns = property(lambda self: eqns(self))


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
    lemmas for that proof. Passing `admit=True` skips the recursion check when
    admissions are enabled.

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
    defn = kernel.define(name, args, body, decreases=decreases, admit=admit, by=by)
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


class Eqns(tuple[kernel.Proof, ...]):
    """Equations by number, or by the constructors on the left, like `f.eqns["Cons"]`."""

    def __getitem__(self, key):
        if isinstance(key, (int, slice)):
            return super().__getitem__(key)
        names = {key} if isinstance(key, str) else set(key)
        found = [i for i, pf in enumerate(self) if names <= _constructors(pf)]
        if len(found) != 1:
            msg = f"{len(found)} equations have {key!r} on the left, not one"
            raise KeyError(msg, {i: self[i] for i in found or range(len(self))})
        return self[found[0]]


def _constructors(pf: kernel.Proof) -> set[str]:
    """The constructors on the left of an equation."""
    t = pf.thm.body() if isinstance(pf.thm, smt.QuantifierRef) else pf.thm
    while smt.is_implies(t):
        t = t.arg(1)
    names, todo = set(), t.arg(0).children()
    while todo:
        t = todo.pop()
        if smt.is_constructor(t):
            names.add(t.decl().name())
            todo += t.children()
    return names


def eqns(decl: smt.FuncDeclRef) -> Eqns:
    """
    The definition as an equation for each branch, also available as `f.eqns`.

    If a condition is `is(C, x)` or `x == 0`, then `x` is replaced. The others are hypotheses.

    >>> n = smt.Int("n")
    >>> fac = smt.Function("eqns_fac", smt.IntSort(), smt.IntSort())
    >>> fac = define("eqns_fac", [n], smt.If(n <= 0, 1, n * fac(n - 1)))
    >>> fac.eqns[0]
    |= ForAll(n, Implies(n <= 0, eqns_fac(n) == 1))
    >>> fac.eqns[1]
    |= ForAll(n, Implies(Not(n <= 0), eqns_fac(n) == n*eqns_fac(n - 1)))

    If `x` is replaced, the constructor is a name for the equation.

    >>> import kdrag as kd
    >>> x = smt.Const("x", kd.OptionSort(smt.IntSort()))
    >>> get = define("eqns_get", [x, n], smt.If(x.is_None_, n, x.val))
    >>> get.eqns["Some"]
    |= ForAll([val, n], eqns_get(Some(val), n) == val)
    """
    defn = defns[decl]
    if decl not in _eqns or _eqns[decl][0] is not defn:
        vs = kernel._fresh([str(x) for x in defn.args], [x.sort() for x in defn.args])
        rhs = smt.substitute(defn.body, *zip(defn.args, vs))
        branches = list(_branches(vs, [], decl(*vs), rhs))
        pfs = [_prove_eqn(defn, *b) for b in branches] if len(branches) > 1 else []
        _eqns[decl] = (defn, Eqns(pfs or [defn.ax]))
    return _eqns[decl][1]


_eqns: dict[smt.FuncDeclRef, tuple[kernel.Unfolding, Eqns]] = {}


def _prove_eqn(defn, vs, conds, lhs, rhs) -> kernel.Proof:
    """Prove the equation of a branch from the definition at the arguments in `lhs`."""
    ts = lhs.children()
    thm = functools.reduce(
        lambda q, c: smt.Implies(c, q), conds[::-1], smt.Eq(lhs, rhs)
    )
    if not vs:
        return kernel.prove(thm, by=[kernel.instan(ts, defn.ax)] if ts else [defn.ax])
    xs, intro = kernel.herb(smt.ForAll(vs, thm))
    ts = [smt.substitute(t, *zip(vs, xs)) for t in ts]
    at = kernel.instan(ts, defn.ax) if ts else defn.ax
    pf = kernel.modus(intro, kernel.prove(intro.thm.arg(0), by=[at]))
    return kernel.rename_vars2(pf, _names(vs))


def _branches(vs, conds, lhs, rhs, todo=()):
    """Yield variables, conditions and sides for each branch of `rhs`, if `todo` holds."""
    if todo:
        c, *todo = todo
        if smt.is_false(smt.simplify(c)):
            return
        elif smt.is_and(c):
            todo = c.children() + todo
        elif not smt.is_true(smt.simplify(c)):
            x, ys, eqs = _solve(c, vs)
            if eqs:
                # Look at `conds` again, since they may be trivial now
                todo = [smt.substitute(t, *eqs) for t in [*conds, *todo]]
                lhs, rhs = smt.substitute(lhs, *eqs), smt.substitute(rhs, *eqs)
                vs = [w for v in vs for w in (ys if v.eq(x) else [v])]
                conds = []
            else:
                conds = [*conds, c]
        yield from _branches(vs, conds, lhs, rhs, todo)
    elif smt.is_if(rhs):
        c, a, b = rhs.children()
        yield from _branches(vs, conds, lhs, a, [c])
        no = c.arg(0) if smt.is_not(c) else smt.Not(c)
        yield from _branches(vs, conds, lhs, b, [no])
    else:
        for c in conds:
            # If `x` is not a `Cons`, it is one of the others. `f(x)` would match everything.
            if smt.is_not(c) and smt.is_recognizer(c.arg(0)):
                x = c.arg(0).arg(0)
                if any(x.eq(t) for t in lhs.children()):
                    for i in range(x.sort().num_constructors()):
                        is_i = x.sort().recognizer(i)(x)
                        yield from _branches(vs, conds, lhs, rhs, [is_i])
                    return
        yield vs, conds, lhs, rhs


def _solve(c, vs):
    """A variable that `c` fixes, new variables, and the substitution that makes `c` true."""
    x = c.arg(0) if smt.is_app(c) and c.num_args() > 0 else c
    if any(x.eq(v) for v in vs):
        if smt.is_eq(c) and smt.is_const(c.arg(1)) and not smt.is_uninterp(c.arg(1)):
            return x, [], [(x, c.arg(1))]
        if smt.is_recognizer(c):
            s = x.sort()
            i = [s.recognizer(i) for i in range(s.num_constructors())].index(c.decl())
            k = s.constructor(i)
            accs = [s.accessor(i, j) for j in range(k.arity())]
            # Fields of a Python dataclass are named like `Cons_head`
            names = [a.name().removeprefix(k.name() + "_") for a in accs]
            ys = kernel._fresh(names, [a.range() for a in accs])
            return x, ys, [(x, k(*ys)), *((a(x), y) for a, y in zip(accs, ys))]
    return x, [], []


def _names(vs):
    """Constants with the names that the fresh `vs` came from, numbered if they repeat."""
    names: list[str] = []
    for v in vs:
        base = str(v).split("!")[0]
        numbered = (f"{base}{i}" for i in itertools.count(1))
        names.append(
            next(n for n in itertools.chain([base], numbered) if n not in names)
        )
    return [smt.Const(n, v.sort()) for n, v in zip(names, vs)]
