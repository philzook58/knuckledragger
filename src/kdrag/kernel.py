"""
The kernel hold core proof datatypes and core inference rules. By and large, all proofs must flow through this module.
"""

import kdrag as kd
import kdrag.smt as smt
from dataclasses import dataclass
from typing import Any, Callable, Iterable, Sequence
from . import config
import tempfile
import time


class Judgement:
    """
    Judgements should be constructed by smart constructors.
    Having an object of supertype judgement represents having shown some kind of truth.
    Judgements are the things that go above and below inference lines in a proof system.
    Don't worry about it. It is just nice to have a name for the concept.

    See:
    - https://en.wikipedia.org/wiki/Judgment_(mathematical_logic)
    - https://mathoverflow.net/questions/254518/what-exactly-is-a-judgement
    - https://ncatlab.org/nlab/show/judgment
    """


@dataclass(frozen=True)
class Proof(Judgement):
    """
    It is unlikely that users should be accessing the `Proof` constructor directly.
    This is not ironclad. If you really want the Proof constructor, I can't stop you.
    """

    fvs: frozenset[smt.ExprRef]
    thm: smt.BoolRef
    reason: list[Any]
    admit: bool = False

    def __post_init__(self):
        if self.admit and not config.admit_enabled:
            raise ValueError(
                self.thm, "was called with admit=True but config.admit_enabled=False"
            )
        _remember_symbols(self.thm, *self.fvs)

    def __hash__(self) -> int:
        return hash(self.thm)

    def _repr_html_(self):
        return "&#x22A8;" + repr(self.thm)

    def __repr__(self):
        return "|= " + repr(self.thm)

    def __call__(self, *args: "smt.ExprRef | Proof | int | float | complex | str"):
        """

        >>> x,y = smt.Ints("x y")
        >>> p = prove(smt.ForAll([y], smt.ForAll([x], x >= x - 1)))
        >>> p(x)
        |= ForAll(x, x >= x - 1)
        >>> p(x, 7)
        |= 7 >= 7 - 1
        >>> r = smt.Real("r")
        >>> prove(smt.ForAll(r, r <= r))(42).thm.arg(0).sort()
        Real

        >>> a,b,c = smt.Bools("a b c")
        >>> ab = prove(smt.Implies(a,smt.Implies(a, a)))
        >>> a = axiom(a)
        >>> ab(a)
        |= Implies(a, a)
        >>> ab(a,a)
        |= a
        """
        # Note: Not trusted code. Trusted code is in `instan` and `modus`
        for i, arg in enumerate(args, start=1):
            if not isinstance(
                arg, (smt.ExprRef, Proof, bool, int, float, complex, str)
            ):
                raise TypeError(
                    f"Proof argument {i}: expected ExprRef, Proof, or Python scalar, "
                    f"got {arg!r} ({type(arg).__name__})."
                )
        acc = self
        n = 0
        while n < len(args):
            if isinstance(acc.thm, smt.QuantifierRef) and acc.thm.is_forall():
                i = acc.thm.num_vars()
                subargs = []
                for j, arg in enumerate(args[n : n + i]):
                    sort = acc.thm.var_sort(j)
                    # TODO: Use the general casting mechanism in kdrag.cast
                    # once it handles Python string literals.
                    try:
                        if isinstance(arg, str) and sort.eq(
                            smt.StringSort(ctx=sort.ctx)
                        ):
                            term = smt.StringVal(arg, ctx=sort.ctx)
                        elif isinstance(arg, smt.ExprRef):
                            term = arg
                        else:
                            term = sort.cast(arg)
                    except (smt.Z3Exception, TypeError, ValueError) as error:
                        raise TypeError(
                            f"Proof argument {n + j + 1} for bound variable "
                            f"{acc.thm.var_name(j)} must have sort {sort}, "
                            f"got {arg!r} ({type(arg).__name__})"
                        ) from error
                    subargs.append(term)
                acc = instan(subargs, acc)
                n += i
            elif smt.is_implies(acc.thm):
                x = args[n]
                n += 1
                assert isinstance(x, kd.Proof), "Can only apply implication to kd.Proof"
                acc = modus(acc, x)
            else:
                raise TypeError(
                    "Failure to apply",
                    self,
                    "to",
                    args,
                    "Only implications and forall quantifier Proofs can be called",
                )
        return acc


def is_proof(p: Proof) -> bool:
    return isinstance(p, Proof)


class LemmaError(Exception):
    pass


class SolverFailure(LemmaError):
    """The solver could not establish a theorem."""

    diagnostic: Callable[[], str] | None = None

    def __str__(self) -> str:
        if self.diagnostic is not None:
            return "\n" + self.diagnostic()
        return super().__str__()


def prove(
    thm: smt.BoolRef,
    by: Proof | Iterable[Proof] = [],
    admit=False,
    timeout=1000,
    dump=False,
    solver: str | Callable[[], Any] | None = None,
    fvs=frozenset(),
) -> Proof:
    """Prove a theorem using a list of previously proved lemmas.

    In essence `prove(Implies(by, thm))`.

    :param thm: The theorem to prove.
    Args:
        thm (smt.BoolRef): The theorem to prove.
        by (list[Proof]): A list of previously proved lemmas.
        admit     (bool): If True, admit the theorem without proof.
        solver: A solver factory or "z3", "cvc5", "vampire", "eprover".
            None uses the configured default.

    Returns:
        Proof: A proof object of thm

    >>> prove(smt.BoolVal(True))
    |= True
    >>> prove(smt.RealVal(1) >= smt.RealVal(0))
    |= 1 >= 0
    """
    if isinstance(by, Proof):
        by = [by]
    if admit:
        print("Admitting lemma {}".format(thm))
        return Proof(fvs, thm, list(by), admit=True)
    else:
        if isinstance(solver, str):
            # Vampire and E prover translations are less reliable than the direct Z3 path.
            from .solvers import VampireSolver, EProverSolver, CVC5Solver

            solvers: dict[str, Callable[[], Any]] = {
                "z3": smt.Z3Solver,
                "cvc5": CVC5Solver,
                "vampire": VampireSolver,
                "eprover": EProverSolver,
            }
            if solver not in solvers:
                raise ValueError(
                    f"Unknown solver {solver!r}; expected one of {', '.join(solvers)}"
                )
            solver = solvers[solver]
        if solver is None:
            s = config.solver()  # type: ignore
        else:
            s = solver()
        smt.set_timeout(s, timeout)
        for p in by:
            if not isinstance(p, Proof):
                raise LemmaError("In by reasons:", p, "is not a Proof object")
            if p.fvs != fvs:
                raise LemmaError(
                    "In by reasons:",
                    p,
                    "has free variables",
                    p.fvs,
                    "but expected",
                    fvs,
                )
            s.add(p.thm)
        s.add(smt.Not(thm))
        if dump:
            print(s.sexpr())
        start = time.perf_counter()
        res = s.check()
        config.perf_event("solver.check", thm, time.perf_counter() - start)
        if res != smt.unsat:
            if res == smt.sat:
                model = s.model() if hasattr(s, "model") else "Model unavailable"
                raise SolverFailure(thm, "Countermodel", model)
            else:
                with tempfile.NamedTemporaryFile(
                    delete=False, mode="w", suffix=".smt2"
                ) as smtfile:
                    smtfile.write(s.sexpr())
            raise SolverFailure("prove", thm, res, smtfile.name)
        else:
            reason: list[object] = ["prove"]
            reason.extend(by)
            return Proof(fvs, thm, reason, False)


def axiom(thm: smt.BoolRef, fvs=frozenset(), by=["axiom"]) -> Proof:
    """Assert an axiom.

    Axioms are necessary and useful. But you must use great care.

    Args:
        thm: The axiom to assert.
        by: A python object explaining why the axiom should exist. Often a string explaining the axiom.
    """
    if not isinstance(thm, smt.BoolRef):
        raise TypeError(f"axiom: {thm} is not a Bool")
    assert isinstance(fvs, frozenset) and all(isinstance(v, smt.ExprRef) for v in fvs)
    return Proof(fvs, thm, by)


__reserved_decls: dict[str, smt.FuncDeclRef] = {}
_choice_names: set[str] = set()
_used_names: set[str] = set()
_seen_terms: dict[tuple[smt.Context, int], smt.ExprRef] = {}


def _uninterpreted_name(decl: smt.FuncDeclRef) -> str | None:
    if decl.kind() == smt.Z3_OP_UNINTERPRETED:
        return decl.name()
    if decl.kind() in (smt.Z3_OP_AS_ARRAY, smt.Z3_OP_ARRAY_MAP):
        return _uninterpreted_name(decl.params()[0])
    return None


def _remember_symbols(*terms: smt.ExprRef) -> None:
    # Raw SMT constructors can alias named declarations. Remember the symbols
    # of admitted formulas, even when their callers bypassed declare().
    if len(_seen_terms) >= 8192:
        _seen_terms.clear()
    todo = list(terms)
    while todo:
        t = todo.pop()
        key = (t.ctx, t.get_id())
        if key in _seen_terms:
            continue
        # Keep the AST alive while using its id as a cache key.
        _seen_terms[key] = t
        if smt.is_app(t):
            name = _uninterpreted_name(t.decl())
            if name is not None:
                _used_names.add(name)
            todo.extend(t.children())
        elif smt.is_quantifier(t):
            todo.append(t.body())


def declare(name: str, *sorts: smt.SortRef) -> smt.FuncDeclRef:
    """
    Reserve a name. This helps avoid accidental clashing of axioms over the same symbol.
    It also make serialization possible and easier.

    >>> declare("reserved_example", smt.IntSort())
    reserved_example
    >>> declare("reserved_example", smt.IntSort())
    Traceback (most recent call last):
        ...
    ValueError: ('Declaration name already reserved: reserved_example', 'with sorts', [], Int)
    """
    assert len(sorts) >= 1, "Must provide at least return sort"
    if name in __reserved_decls:
        # we don't even want the same name declared twice with the same sorts
        decl = __reserved_decls[name]
        suggestions = [sorts[-1].name() + "." + name, name + "1"]
        suggestions = [s for s in suggestions if s not in __reserved_decls]
        # TODO: it would be really nice to report the site from whence this was previously defined.
        raise ValueError(
            "Declaration name already reserved: " + name,
            "with sorts",
            [decl.domain(i) for i in range(decl.arity())],
            decl.range(),
        )
    else:
        decl = smt.Function(name, *sorts)
        __reserved_decls[name] = decl
        return decl


def is_declared(e: smt.ExprRef | smt.FuncDeclRef) -> bool:
    if isinstance(e, smt.ExprRef):
        decl = e.decl()
    elif isinstance(e, smt.FuncDeclRef):
        decl = e
    else:
        raise TypeError("Expected ExprRef or FuncDeclRef", e)
    reserved = __reserved_decls.get(decl.name())
    return reserved is not None and reserved.eq(decl)


@dataclass(frozen=True)
class Unfolding(Judgement):
    """
    A record storing definition. It is useful to record definitions as special axioms because we often must unfold them.
    It's more a recognition of a fact in unfoldable form
    """

    name: str
    decl: smt.FuncDeclRef
    args: list[smt.ExprRef]
    body: smt.ExprRef
    ax: Proof
    _subst_fun_body: (
        smt.ExprRef
    )  # Body with Vars for args. Used for unfolding by z3.substitute_funs

    # def __call__(self, *args) -> smt.ExprRef:
    #    return self.decl(*args)


# TODO: move out of kernel? Just useful as a tactic not as a source of truth
defns: dict[smt.FuncDeclRef, Unfolding] = {}
"""
defn holds definitional axioms for function symbols.
"""
smt.FuncDeclRef.defn = property(lambda self: defns[self].ax)
smt.ExprRef.defn = property(lambda self: defns[self.decl()].ax)


def register_definition(defn: Unfolding):
    """
    Can register other unfoldings besides those generated by `define`.
    This may be useful to get unfolding for objects constructed in roundabout ays.
    """
    defns[defn.decl] = defn


def is_defined(x: smt.ExprRef) -> bool:
    """
    Determined if expression head is in definitions.
    """
    return smt.is_app(x) and x.decl() in defns


def fresh_const(q: smt.QuantifierRef, prefixes=None) -> list[smt.ExprRef]:
    """Generate fresh constants of same sort as quantifier."""
    # .split("!") is to remove ugly multiple freshness from names
    if prefixes is None:
        return [
            smt.FreshConst(q.var_sort(i), prefix=q.var_name(i).split("!")[0])
            for i in range(q.num_vars())
        ]
    else:
        prefixes = prefixes.split()
        assert len(prefixes) == q.num_vars()
        return [
            smt.FreshConst(q.var_sort(i), prefix=prefixes[i])
            for i in range(q.num_vars())
        ]


# TODO: deduplicate open_binder vs fresh consts?
def open_binder(lam: smt.QuantifierRef) -> tuple[list[smt.ExprRef], smt.ExprRef]:
    """
    Open a quantifier with fresh variables. This achieves the locally nameless representation
    https://chargueraud.org/research/2009/ln/main.pdf
    where it is harder to go wrong.

    >>> x = smt.Int("x")
    >>> open_binder(smt.ForAll([x], x > 0))
    ([x!...], x!... > 0)
    """
    assert isinstance(lam, smt.QuantifierRef)
    vs = [
        smt.FreshConst(
            lam.var_sort(i),
            prefix=lam.var_name(i).split("!")[0],
        )
        for i in range(lam.num_vars())
    ]
    return vs, smt.substitute_body(lam, *vs)


def make_unfolding(pf: Proof) -> Unfolding:
    """
    Take an axiom of the form |= forall x0 x1 ..., xn, f(x0, x1, ..., xn) = body
    and return a Defn object for `f`.
    Unfolding judgments can be used with `unfold_defns`.

    >>> x,y,z = smt.Ints("x y z")
    >>> pf = kd.prove(smt.ForAll([x,y], x + y == y + x + 0)) # has shape of definition, but not "definitional"
    >>> defn = make_unfolding(pf)
    >>> unfold_defns(z + 42, [defn])
    (42 + z + 0, |= z + 42 == 42 + z + 0)
    """
    assert isinstance(pf, Proof)
    thm = pf.thm
    if isinstance(thm, smt.QuantifierRef) and thm.is_forall():
        vs, body = open_binder(thm)
    else:
        vs = []  # also support constant definitions x = body without forall
        body = thm
    assert smt.is_eq(body)
    lhs, rhs = body.children()
    f = lhs.decl()
    assert all(a.eq(v) for a, v in zip(lhs.children(), vs))

    return Unfolding(
        name=f.name(),
        decl=f,
        args=vs,
        body=rhs,
        ax=pf,
        _subst_fun_body=smt.substitute(
            rhs, *[(a, smt.Var(n, a.sort())) for n, a in enumerate(vs)]
        ),
    )


# TODO: move define out of kernel?
# declare + axiom of definition + make_defn.


def define(
    name: str, args: smt.ExprRef | list[smt.ExprRef], body: smt.ExprRef
) -> smt.FuncDeclRef:
    """
    Define a non recursive definition. Useful for shorthand and abstraction. Does not currently defend against ill formed definitions.
    TODO: Check for bad circularity, record dependencies

    Args:
        name: The name of the term to define.
        args: A single argument or a list of arguments (empty for a constant).
        body: The definition of the term.

    Returns:
        smt.FuncDeclRef: The function declaration, including for zero arguments.
            Apply it with `()` to obtain a constant expression.
    """
    if isinstance(args, smt.ExprRef):
        args = [args]
    sorts = [arg.sort() for arg in args] + [body.sort()]
    if name in _choice_names:
        raise ValueError("Cannot redefine a choice declaration", name)
    f = smt.Function(name, *sorts)
    # TODO: enable this. Currently it causes to many libraries to break
    # f = declare(name, *sorts)
    # TODO: Check body only contain fresh_vars in args
    if len(args) == 0:
        def_ax = axiom(smt.Eq(f(), body), by="definition")
    else:
        def_ax = axiom(
            smt.RawForAll(args, smt.Eq(f(*args), body), patterns=[f(*args)]),
            by="definition",
        )
    defn = make_unfolding(def_ax)
    if f not in defns or defns[f].ax.thm.eq(def_ax.thm):
        defns[f] = defn
    else:
        if config.strict_define:
            raise ValueError(
                "Redefining function",
                f,
                "from",
                defns[f].ax,
                "to",
                def_ax.thm,
            )
        print("WARNING: Redefining function", f, "from", defns[f].ax, "to", def_ax.thm)
        defns[f] = defn
    return f


def decl_occurs(f: smt.FuncDeclRef, body: smt.ExprRef) -> bool:
    """
    Check if symbol f appears in body.

    >>> x = smt.Int("x")
    >>> y = smt.Bool("y")
    >>> f = smt.Function("f", smt.IntSort(), smt.BoolSort(), smt.IntSort())
    >>> assert decl_occurs(f, 1 + f(x, y))
    >>> assert not decl_occurs(f, x + y + 1)
    """
    f1 = smt.FreshFunction(*[f.domain(i) for i in range(f.arity())], f.range())
    t = f1(*[smt.Var(i, f.domain(i)) for i in range(f.arity())])
    return not smt.substitute_funs(body, (f, t)).eq(body)


def define_simple(
    name: str, args: list[smt.ExprRef], body: smt.ExprRef
) -> smt.FuncDeclRef:
    """
    A simple non recursive definition is a conservative extension
    https://en.wikipedia.org/wiki/Conservative_extension

    >>> x = smt.Int("x")
    >>> define_simple("mysucc9034", [x], x + 1)
    mysucc9034
    >>> f = smt.Function("f102", smt.IntSort(), smt.IntSort())
    >>> define_simple("f102", [x], f(x))
    Traceback (most recent call last):
        ...
    ValueError: ('Symbol appears in it's own definition. This is not a simple definition and requires further checks for consistency', f102, f102(x))
    """
    sorts = [arg.sort() for arg in args] + [body.sort()]
    f = declare(name, *sorts)
    if decl_occurs(f, body):
        raise ValueError(
            "Symbol appears in it's own definition. This is not a simple definition and requires further checks for consistency",
            f,
            body,
        )
    return define(name, args, body)


def define_fix(name: str, args: list[smt.ExprRef], retsort, fix_lam) -> smt.FuncDeclRef:
    """
    Define a recursive definition.
    """
    sorts = [arg.sort() for arg in args]
    sorts.append(retsort)
    f = smt.Function(name, *sorts)

    # wrapper to record calls
    calls = set()

    def record_f(*args):
        calls.add(args)
        return f(*args)

    defn = define(name, args, fix_lam(record_f))
    # TODO: check for well foundedness/termination, custom induction principle.
    return defn


def weaken(pf: Proof, fvs: Sequence[smt.ExprRef]) -> Proof:
    if not smt.Lambda(fvs, pf.thm).body().eq(pf.thm):
        raise ValueError(
            "Variables appear in proof. Cannot weaken", pf, "with fvs", fvs
        )
    return Proof(pf.fvs | frozenset(fvs), pf.thm, ["weaken", pf, fvs])


def unfold_defns(
    e: smt.ExprRef, defns: Sequence[Unfolding]
) -> tuple[smt.ExprRef, Proof]:
    """
    Unfold definitions in an expression.
    """
    assert all(isinstance(d, Unfolding) for d in defns)
    t = smt.substitute_funs(e, *[(d.decl, d._subst_fun_body) for d in defns])
    return t, kd.axiom(smt.Eq(e, t), by=["unfold_defns", defns])


# TODO: move out of kernel.
def unfold(
    e: smt.ExprRef, decls: Sequence[smt.FuncDeclRef]
) -> tuple[smt.ExprRef, Proof]:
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
    return unfold_defns(e, [defns[d] for d in decls])


def subst(t: smt.ExprRef, eqs: Sequence[Proof]) -> tuple[smt.ExprRef, Proof]:
    """
    Substitute using equality proofs

    >>> x, y = smt.Ints("x y")
    >>> eq = kd.prove(x == ((x + 1) - 1))
    >>> subst(x + 3, [eq])
    (x + 1 - 1 + 3, |= x + 3 == x + 1 - 1 + 3)
    """
    assert all(isinstance(eq, kd.Proof) and smt.is_eq(eq.thm) for eq in eqs)
    subst = [(eq.thm.arg(0), eq.thm.arg(1)) for eq in eqs]
    t1 = smt.substitute(t, *subst)
    return t1, kd.axiom(smt.Eq(t, t1), by=["subst", t, eqs])


def trans(ab: Proof, bc: Proof) -> Proof:
    """
    Transitivity of equality.

    >>> x, y, z = smt.Ints("x y z")
    >>> trans(axiom(x == y), axiom(y == z))
    |= x == z
    """
    assert isinstance(ab, Proof) and isinstance(bc, Proof)
    assert smt.is_eq(ab.thm) and smt.is_eq(bc.thm)
    assert ab.thm.arg(1).eq(bc.thm.arg(0))
    return axiom(smt.Eq(ab.thm.arg(0), bc.thm.arg(1)), by=["trans", ab, bc])


def cong_binder(q: smt.QuantifierRef, pf: Proof) -> Proof:
    """
    Congruence through a binder. From `|= ForAll(vs, body == body2)`, where `body` is
    `q`'s body opened at `vs`, derive `|= q == q2`. `q2` keeps `q`'s binder names and patterns.
    For a Lambda this is function extensionality.

    >>> x, y = smt.Ints("x y")
    >>> pf = prove(smt.ForAll([x], x + 0 == x))
    >>> cong_binder(smt.Lambda([y], y + 0), pf)
    |= (Lambda(y, y + 0)) == (Lambda(y, y))
    >>> pf = prove(smt.ForAll([x], (x + 0 > 0) == (x > 0)))
    >>> cong_binder(smt.Exists([y], y + 0 > 0), pf)
    |= (Exists(y, y + 0 > 0)) == (Exists(y, y > 0))
    """
    assert isinstance(q, smt.QuantifierRef) and isinstance(pf, Proof)
    thm = pf.thm
    assert isinstance(thm, smt.QuantifierRef) and thm.is_forall()
    assert thm.num_vars() == q.num_vars()
    assert all(thm.var_sort(i).eq(q.var_sort(i)) for i in range(q.num_vars()))
    eq = thm.body()
    # Bodies are de Bruijn, so names don't matter; the lhs must be q's own body
    assert smt.is_eq(eq) and eq.arg(0).eq(q.body())
    return axiom(smt.Eq(q, smt.update_body(q, eq.arg(1))), by=["cong_binder", q, pf])


def instan(ts: Sequence[smt.ExprRef], pf: Proof) -> Proof:
    """
    Instantiate a universally quantified formula.
    This is forall elimination
    """
    # Note: modus + specialize easily derive this rule, but it is nice to have it directly.
    assert is_proof(pf) and isinstance(pf.thm, smt.QuantifierRef) and pf.thm.is_forall()

    body = smt.substitute_body(pf.thm, *ts)
    assert isinstance(body, smt.BoolRef)
    return axiom(body, by=[pf])


def specialize(ts: Sequence[smt.ExprRef], thm: smt.BoolRef) -> Proof:
    """
    Instantiate a universally quantified formula
    `forall xs, P(xs) -> P(ts)`
    This is forall elimination
    """
    assert isinstance(thm, smt.QuantifierRef) and thm.is_forall()

    return axiom(
        smt.Implies(thm, smt.substitute_body(thm, *ts)),
        by=["forall_elim"],
    )


def forget(ts: Sequence[smt.ExprRef], thm: smt.QuantifierRef) -> Proof:
    """
    "Forget" a term using existentials. This is existential introduction.
    `P(ts) -> exists xs, P(xs)`
    `thm` is an existential formula, and `ts` are terms to substitute those variables with.
    forget easily follows.
    https://en.wikipedia.org/wiki/Existential_generalization
    """
    assert smt.is_quantifier(thm) and thm.is_exists()
    return axiom(
        smt.Implies(smt.substitute_body(thm, *ts), thm),
        by=["exists_intro"],
    )


def forall_dual(universal: smt.QuantifierRef) -> Proof:
    """The existential of the negated body is the negation of the universal."""
    if not isinstance(universal, smt.QuantifierRef) or not universal.is_forall():
        raise ValueError("Expected a universal formula", universal)
    args = [
        smt.Const(f"x{i}", universal.var_sort(i))
        for i in range(universal.num_vars())
    ]
    existential = smt.update_body(
        smt.RawExists(args, smt.BoolVal(True, ctx=universal.ctx)),
        smt.Not(universal.body()),
    )
    return axiom(smt.Eq(existential, smt.Not(universal)), by=["forall_dual"])


def alpha_convert(pf: Proof, thm: smt.BoolRef) -> Proof:
    """Change binder names in a theorem, preserving its proof context."""
    if pf.thm.eq(thm):
        return pf
    if not kd.utils.alpha_eq(pf.thm, thm):
        raise ValueError("Expected an alpha-equivalent theorem", pf.thm, thm)
    return Proof(pf.fvs, thm, ["alpha_convert", pf])


class ChoiceNameError(ValueError):
    """A proposed choice name would alias a symbol."""


def define_choice(
    names: str | Sequence[str],
    args: Sequence[smt.ExprRef],
    ex: smt.QuantifierRef,
) -> tuple[list[smt.FuncDeclRef], Proof]:
    """Introduce one named function per existential binder, picking a joint witness.

    The specification is `ForAll(args, ex -> P(f0(args), ...))`. For inputs
    where no witness exists the choice is unconstrained. An empty parameter
    list introduces constants. A string names a single witness.

    >>> x, y = smt.Ints("x y")
    >>> fs, spec = define_choice("choice.sqrt", [x], smt.Exists(y, y*y == x))
    >>> spec
    |= ForAll(x, Implies(Exists(y, y*y == x),
                         choice.sqrt(x)*choice.sqrt(x) == x))
    """
    if not isinstance(ex, smt.QuantifierRef) or not ex.is_exists():
        raise ValueError("Expected an existential formula", ex)
    names = (names,) if isinstance(names, str) else tuple(names)
    if any(not isinstance(name, str) or not name for name in names):
        raise ValueError("Expected nonempty choice names", names)
    if len(names) != ex.num_vars() or len(set(names)) != len(names):
        raise ValueError("Expected one distinct name per existential binder", names)
    for name in names:
        if name in __reserved_decls or name in _used_names:
            raise ChoiceNameError("Choice name is already in use", name)

    args = tuple(args)
    if not all(
        smt.is_const(arg) and arg.decl().kind() == smt.Z3_OP_UNINTERPRETED
        for arg in args
    ) or len(set(args)) != len(args):
        raise ValueError("Expected distinct constant parameters", args)

    # Loose de Bruijn variables would introduce dependencies outside args.
    todo = [(ex, 0), *((arg, 0) for arg in args)]
    seen = set()
    while todo:
        term, depth = todo.pop()
        key = (term.get_id(), depth)
        if key in seen:
            continue
        seen.add(key)
        if smt.is_var(term) and smt.get_var_index(term) >= depth:
            raise ValueError("Loose bound variable in choice formula", ex)
        if smt.is_quantifier(term):
            todo.append((term.body(), depth + term.num_vars()))
        elif smt.is_app(term):
            name = _uninterpreted_name(term.decl())
            if name in names:
                raise ChoiceNameError("Choice name occurs in its specification", name)
            todo.extend((arg, depth) for arg in term.children())

    domains = [arg.sort() for arg in args]
    decls = [
        smt.Function(name, *domains, ex.var_sort(i)) for i, name in enumerate(names)
    ]
    selected = smt.substitute_body(ex, *(decl(*args) for decl in decls))
    guard = smt.Implies(ex, selected)
    thm = smt.RawForAll(list(args), guard) if args else guard
    spec = axiom(thm, by=["define_choice", tuple(decls), args, ex])
    __reserved_decls.update(zip(names, decls))
    _choice_names.update(names)
    return decls, spec


# Compatibility entry points. The implementations only compose kernel rules.
def obtain(thm: smt.QuantifierRef) -> tuple[list[smt.ExprRef], Proof]:
    return kd.tactics.obtain(thm)


def choose(pf: Proof) -> tuple[list[smt.FuncDeclRef], Proof]:
    return kd.tactics.choose(pf)


def herb(
    thm: smt.QuantifierRef, prefixes: str | None = None
) -> tuple[list[smt.ExprRef], Proof]:
    return kd.tactics.herb(thm, prefixes)


def ext(domain: Sequence[smt.SortRef], range_: smt.SortRef) -> Proof:
    """
    >>> ext([smt.IntSort()], smt.IntSort())
    |= ForAll([f, g], (f == g) == (ForAll(x0, f[x0] == g[x0])))
    >>> ext([smt.IntSort(), smt.RealSort()], smt.IntSort())
    |= ForAll([f, g],
           (f == g) ==
           (ForAll([x0, x1],
                   Select(f, x0, x1) == Select(g, x0, x1))))
    """
    assert len(domain) >= 1
    T = smt.ArraySort(*domain, range_)
    f, g = smt.Consts("f g", T)
    xs = [smt.Const(f"x{n}", sort) for n, sort in enumerate(domain)]
    return kd.axiom(
        smt.RawForAll([f, g], smt.Eq((f == g), smt.RawForAll(xs, f[*xs] == g[*xs]))),
        by=["ext"],
    )


def modus(ab: Proof, a: Proof) -> Proof:
    """
    Modus ponens for implies and equality.

    >>> a,b = smt.Bools("a b")
    >>> ab = axiom(smt.Implies(a, b))
    >>> a = axiom(a)
    >>> modus(ab, a)
    |= b
    >>> ab1 = axiom(smt.Eq(a.thm, b))
    >>> modus(ab1, a)
    |= b
    """
    assert isinstance(ab, Proof) and isinstance(a, Proof)
    assert smt.is_implies(ab.thm) or smt.is_eq(ab.thm)
    assert ab.thm.arg(0).eq(a.thm)
    return axiom(ab.thm.arg(1), by=["modus", ab, a])


def andI(pfs: Sequence[Proof]) -> Proof:
    """
    Prove an and from two kd.Proofs of its conjuncts.

    >>> a, b = smt.Bools("a b")
    >>> pa = kd.axiom(smt.Implies(True, a))
    >>> pb = kd.axiom(smt.Implies(True, b))
    >>> andI([pa, pb, pb])
    |= Implies(True, And(a, b, b))
    """
    assert all(isinstance(pf, Proof) for pf in pfs)
    ctx = pfs[0].thm.arg(0)
    assert all(smt.is_implies(pf.thm) and pf.thm.arg(0).eq(ctx) for pf in pfs)
    return kd.axiom(
        smt.Implies(ctx, smt.And([pf.thm.arg(1) for pf in pfs])), by=["andI", pfs]
    )


def compose(ab: Proof, bc: Proof) -> Proof:
    """
    Compose two implications. Useful for chaining implications.

    >>> a,b,c = smt.Bools("a b c")
    >>> ab = axiom(smt.Implies(a, b))
    >>> bc = axiom(smt.Implies(b, c))
    >>> compose(ab, bc)
    |= Implies(a, c)
    """
    assert isinstance(ab, Proof) and isinstance(bc, Proof)
    assert smt.is_implies(ab.thm) and smt.is_implies(bc.thm)
    assert ab.thm.arg(1).eq(bc.thm.arg(0))
    return axiom(smt.Implies(ab.thm.arg(0), bc.thm.arg(1)), by=["compose", ab, bc])


def induct_inductive(x: smt.DatatypeRef, P: smt.QuantifierRef) -> Proof:
    """Build a basic induction principle for an algebraic datatype"""
    DT = x.sort()
    assert isinstance(DT, smt.DatatypeSortRef)
    """assert (
        isisntance(P,QuantififerRef) and P.is_lambda()
    )  # TODO: Hmm. Actually it should just be arraysort"""
    hyps = []
    for i in range(DT.num_constructors()):
        constructor = DT.constructor(i)
        args = [
            smt.FreshConst(constructor.domain(j), prefix=DT.accessor(i, j).name())
            for j in range(constructor.arity())
        ]
        head = P(constructor(*args))
        body = [P(arg) for arg in args if arg.sort() == DT]
        if len(args) == 0:
            hyps.append(head)
        else:
            hyps.append(kd.QForAll(args, *body, head))
    conc = P(x)
    return axiom(smt.Implies(smt.And(hyps), conc), by="induction_axiom_schema")


_datatypes: dict[str, smt.DatatypeSortRef] = {}
"""Registry of existing Inductives. Disallows duplicates"""


# TODO. Make this a subclass
def Inductive(name: str, ctx=None, auto_fresh=False) -> smt.Datatype:
    """
    Declare datatypes with auto generated induction principles. Wrapper around z3.Datatype

    >>> Nat = Inductive("Nat909")
    >>> Nat.declare("zero")
    >>> Nat.declare("succ", ("pred", Nat))
    >>> Nat = Nat.create()
    >>> Nat.succ(Nat.zero)
    succ(zero)
    """
    counter = 0
    n = name
    if not auto_fresh and n in _datatypes:
        if config.strict_define:
            raise ValueError("Duplicate Inductive name", name)
        else:
            print(
                "WARNING: Duplicate Inductive name", name, "with auto_fresh", auto_fresh
            )
    while n in _datatypes:
        counter += 1
        n = name + "!" + str(counter)
    name = n
    assert name not in _datatypes
    dt = smt.Datatype(name, ctx=ctx)
    oldcreate = dt.create

    def create() -> smt.DatatypeSortRef:
        dt = oldcreate()
        # Sanity check no duplicate names. Causes confusion.
        names = set()
        for i in range(dt.num_constructors()):
            cons = dt.constructor(i)
            n = cons.name()
            if n in names:
                raise Exception("Duplicate constructor name", n)
            names.add(n)
            for j in range(cons.arity()):
                n = dt.accessor(i, j).name()
                if n in names:
                    raise Exception("Duplicate field name", n)
                names.add(n)
        kd.notation.induct.register(dt, induct_inductive)
        _datatypes[name] = dt
        return dt

    old_declare = dt.declare

    def declare(name, *args):
        old_declare(
            name,
            *[
                a if isinstance(a, tuple) else (name + str(n), a)
                for n, a in enumerate(args)
            ],
        )

    dt.create = create
    dt.declare = declare
    return dt


def rename_vars2(
    pf: Proof, vs: list[smt.ExprRef], patterns=[], no_patterns=[]
) -> Proof:
    """
    Rename bound variables and also attach triggers

    >>> x,y = smt.Ints("x y")
    >>> f = smt.Function("f", smt.IntSort(), smt.IntSort())
    >>> rename_vars2(kd.prove(smt.ForAll([x, y], x + 1 > x)), [y,x], patterns=[x+y])
    |= ForAll([y, x], y + 1 > y)
    >>> rename_vars2(kd.prove(smt.Exists([x], x + 1 > y)), [y])
    Traceback (most recent call last):
        ...
    ValueError: ('Cannot rename vars to ones that already occur in term', [y], Exists(x, x + 1 > y))
    """
    assert isinstance(pf, Proof)
    thm = pf.thm
    assert isinstance(thm, smt.QuantifierRef)
    t_body = thm.body()
    body = smt.substitute_body(thm, *vs)
    if thm.is_forall():
        t2 = smt.ForAll(vs, body, patterns=patterns, no_patterns=no_patterns)
    elif thm.is_exists():
        t2 = smt.Exists(vs, body, patterns=patterns, no_patterns=no_patterns)
    else:
        raise Exception("Unknown quantifier type", thm)
    if not t2.body().eq(t_body):
        raise ValueError(
            "Cannot rename vars to ones that already occur in term", vs, thm
        )
    return axiom(t2, by=["rename", pf, vs])


def trigger(
    pf: Proof, patterns: list[smt.ExprRef] = [], no_patterns: list[smt.ExprRef] = []
) -> Proof:
    """
    Add e-matching triggers to a quantified proof. Logically speaking, does nothing.

    >>> x,y = smt.Ints("x y")
    >>> p = kd.prove(smt.ForAll([x,y], y > 0, x + y > x))
    >>> p.thm.num_patterns()
    0
    >>> p2 = trigger(p, patterns=[x + y])
    >>> p2
    |= ForAll([x, y], Implies(y > 0, x + y > x))
    >>> p2.thm.pattern(0)
    Var(1) + Var(0)
    """
    assert isinstance(pf, Proof)
    thm = pf.thm
    assert isinstance(thm, smt.QuantifierRef)
    # unhygienic open_binder. Later assert keeps hygiene
    vs = [smt.Const(thm.var_name(i), thm.var_sort(i)) for i in range(thm.num_vars())]
    body0 = thm.body()
    body = smt.substitute_body(thm, *vs)
    if thm.is_forall():
        t2 = smt.ForAll(
            vs,
            body,
            patterns=patterns,
            no_patterns=no_patterns,
        )
    elif thm.is_exists():
        t2 = smt.Exists(
            vs,
            body,
            patterns=patterns,
            no_patterns=no_patterns,
        )
    else:
        raise Exception("Unknown quantifier type", thm)
    assert t2.body().eq(
        body0
    )  # It is possible to accidentally capture variables. This check prevents that.
    return axiom(t2, by=["trigger", pf, patterns, no_patterns])
