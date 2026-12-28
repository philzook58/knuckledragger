"""
The kernel hold core proof datatypes and core inference rules. By and large, all proofs must flow through this module.
"""

import kdrag as kd
import kdrag.smt as smt
from dataclasses import dataclass
from typing import Any, Callable, Iterable, Sequence
from . import config
import itertools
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


@dataclass(frozen=True, init=False)
class Proof(Judgement):
    """
    A proven theorem. Never construct ``Proof`` directly — use ``kd.prove`` or
    ``@kd.Theorem`` instead.
    """

    thm: smt.BoolRef
    reason: list[Any]
    admit: bool = False

    def __init__(self, *args: Any, **kwargs: Any):
        raise TypeError(
            "Never construct Proof(...) directly. "
            "Use kd.prove(thm, by=[...]) or @kd.Theorem(thm) to produce a Proof."
        )

    @classmethod
    def _create(cls, thm: smt.BoolRef, reason: list[Any], admit: bool = False) -> "Proof":
        if admit and not config.admit_enabled:
            raise ValueError(
                thm, "was called with admit=True but config.admit_enabled=False"
            )
        obj = object.__new__(cls)
        object.__setattr__(obj, "thm", thm)
        object.__setattr__(obj, "reason", reason)
        object.__setattr__(obj, "admit", admit)
        return obj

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
                if not isinstance(x, kd.Proof):
                    if isinstance(x, smt.BoolRef):
                        raise AssertionError(
                            f"Can only apply implication to kd.Proof, got BoolRef {x!r}. "
                            "Context hypotheses from l.intro()/l.have() are already in context — "
                            "pass this theorem in by=[...] instead of applying it to a BoolRef."
                        )
                    raise AssertionError("Can only apply implication to kd.Proof")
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
        return Proof._create(thm, list(by), admit=True)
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
            return Proof._create(thm, reason)


def axiom(thm: smt.BoolRef, by=["axiom"]) -> Proof:
    """Assert an axiom.

    Axioms are necessary and useful. But you must use great care.

    Args:
        thm: The axiom to assert.
        by: A python object explaining why the axiom should exist. Often a string explaining the axiom.
    """
    if not isinstance(thm, smt.BoolRef):
        raise TypeError(f"axiom: {thm} is not a Bool")
    return Proof._create(thm, by)


# __predefined_decls # TODO: Actually put list of predefined stuff here.

__reserved_decls: dict[str, smt.FuncDeclRef] = {}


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
    return __reserved_decls.get(decl.name()) == decl


@dataclass(frozen=True, init=False)
class Unfolding(Judgement):
    """
    A record storing definition. It is useful to record definitions as special axioms because we often must unfold them.
    It's more a recognition of a fact in unfoldable form. `make_unfolding` makes one from a proof.
    """

    name: str
    decl: smt.FuncDeclRef
    args: list[smt.ExprRef]
    body: smt.ExprRef
    ax: Proof
    _subst_fun_body: (
        smt.ExprRef
    )  # Body with Vars for args. Used for unfolding by z3.substitute_funs

    def __init__(self, *args: Any, **kwargs: Any):
        raise TypeError(
            "Never construct Unfolding(...) directly. Use make_unfolding(pf)."
        )

    @classmethod
    def _create(cls, **fields: Any) -> "Unfolding":
        obj = object.__new__(cls)
        for name, value in fields.items():
            object.__setattr__(obj, name, value)
        return obj

    # def __call__(self, *args) -> smt.ExprRef:
    #    return self.decl(*args)


def _fresh(
    names: Iterable[str], sorts: Iterable[smt.SortRef], *avoid: smt.ExprRef
) -> list[smt.ExprRef]:
    """
    Fresh constants that are not in the terms `avoid`, which must be closed.
    z3 numbers them, but `FreshConst` can return the same `x!7` as `Const("x!7", ...)`.
    """
    # .split("!") is to remove ugly multiple freshness from names
    vs = [smt.FreshConst(s, prefix=x.split("!")[0]) for x, s in zip(names, sorts)]
    # Binding `vs` changes `t` if they occur in it, and also if it has loose `Var`s
    if vs and not all(
        smt.RawForAll(vs, smt.Eq(t, t)).body().arg(0).eq(t) for t in avoid
    ):
        raise ValueError("Term has a loose Var or already uses fresh constants", vs)
    return vs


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


_hashed_consts: dict[str, tuple[smt.QuantifierRef, int]] = {}
"""
Name of each constant made by `hashed_const`, with the formula and binder it was made for.
Reusing a name for a formula that is not alpha equivalent is a hash collision.
"""


def hashed_const(
    q: smt.QuantifierRef, tag: str, prefixes=None
) -> list[smt.ExprRef]:
    """
    Constants for the binders of `q`, named `x!{tag}{hash}` by z3's structural hash of `q`.
    The hash ignores binder names and AST ids, so the same formula gets the same
    constants in every run, and alpha equivalent formulas share them.
    Raise on a hash collision between formulas that are not alpha equivalent.

    >>> x, y = smt.Ints("x y")
    >>> cs = hashed_const(smt.ForAll([x], x > 0), "herb")
    >>> cs
    [x!herb...]
    >>> hashed_const(smt.ForAll([y], y > 0), "herb", "x")[0].eq(cs[0])
    True
    """
    names = (
        [q.var_name(i).split("!")[0] for i in range(q.num_vars())]
        if prefixes is None
        else prefixes.split()
    )
    assert len(names) == q.num_vars()
    # z3's structural hash: names, sorts and structure, but not binder names or AST ids
    h = format(q.hash(), "08x")
    cs = []
    for i, base in enumerate(names):
        name = f"{base}!{tag}{h}" if q.num_vars() == 1 else f"{base}!{tag}{h}_{i}"
        prev = _hashed_consts.setdefault(name, (q, i))
        if prev[1] != i or not (prev[0].eq(q) or kd.utils.alpha_eq(prev[0], q)):
            raise ValueError("Hash collision for fresh constant", name, prev[0], q)
        cs.append(smt.Const(name, q.var_sort(i)))
    return cs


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
    n = range(lam.num_vars())
    vs = _fresh([lam.var_name(i) for i in n], [lam.var_sort(i) for i in n], lam)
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
    assert lhs.num_args() == len(vs)
    assert all(a.eq(v) for a, v in zip(lhs.children(), vs))

    return Unfolding._create(
        name=f.name(),
        decl=f,
        args=vs,
        body=rhs,
        ax=pf,
        _subst_fun_body=smt.substitute(
            rhs, *[(a, smt.Var(n, a.sort())) for n, a in enumerate(vs)]
        ),
    )


def _symbols(t: smt.ExprRef) -> set[smt.FuncDeclRef]:
    """
    Every function symbol in `t`, including those inside other symbols like the `f` of `Map(f, a)`.
    Refuses RecFunctions: their bodies can hide a cycle, and z3 trusts them.

    >>> x, f = smt.Int("x"), smt.Function("f", smt.IntSort(), smt.IntSort())
    >>> f in _symbols(smt.Map(f, smt.K(smt.IntSort(), x))[0])
    True
    """
    todo = {e.decl() for e in kd.utils.subterms(t, into_binder=True) if smt.is_app(e)}
    seen = set()
    while todo:
        decl = todo.pop()
        if smt.is_recfunction(decl):
            raise ValueError(f"`{decl}` is a RecFunction. Use `kd.define`")
        seen.add(decl)
        for p in decl.params():
            if isinstance(p, smt.FuncDeclRef):
                todo.add(p)
            elif isinstance(p, smt.ExprRef):
                todo |= _symbols(p)
        todo -= seen
    return seen


_created_with: dict[smt.SortRef, list[smt.DatatypeSortRef]] = {}
"""The other datatypes that were created together with one by `create_inductives`"""


def _parts(
    t: smt.ExprRef, S: smt.SortRef, seen: tuple[smt.SortRef, ...] = ()
) -> list[tuple[list[smt.BoolRef], smt.ExprRef]]:
    """
    The values of sort `S` in a field `t` of `S`, each with the conditions that it is there: `t` itself,
    or what is inside `t` if it is a wrapper, like `val(t)` if `is_Some(t)`.

    Only for wrappers created together with `S`. z3 checked that those are well-founded, but it does
    not look inside a datatype that was created earlier from a forward reference to `S`.
    """
    T = t.sort()
    if T == S:
        return [([], t)]
    if T in seen or T not in _created_with.get(S, []):
        return []
    assert isinstance(T, smt.DatatypeSortRef)
    return [
        ([T.recognizer(i)(t), *conds], y)
        for i in range(T.num_constructors())
        for j in range(T.constructor(i).arity())
        for conds, y in _parts(T.accessor(i, j)(t), S, (*seen, T))
    ]


def _below(y: smt.ExprRef, x: smt.ExprRef) -> smt.BoolRef:
    """
    `y` is below `x` in a well-founded order: nothing descends forever.
    An Int must be nonnegative to go down, but it may step below 0.
    """
    if isinstance(x, smt.ArithRef) and x.is_int():
        return smt.And(0 <= x, y < x)
    elif isinstance(x, smt.BitVecRef):
        return smt.ULT(y, x)
    elif isinstance(x, smt.SeqRef):
        return smt.Length(y) < smt.Length(x)
    elif isinstance(x, smt.DatatypeRef):
        # z3 has a subterm predicate, but only for datatypes declared in SMT-LIB with `:subterm`
        S = x.sort()
        fields = [
            # not `==`, which can be overloaded
            smt.And(S.recognizer(i)(x), *conds, smt.Eq(y, part))
            for i in range(S.num_constructors())
            for j in range(S.constructor(i).arity())
            for conds, part in _parts(S.accessor(i, j)(x), S)
        ]
        if fields:
            return smt.Or(fields)
    raise ValueError(f"Cannot recurse on {x} of sort {x.sort()}. Pass `decreases=`")


def _is_tail_recursive(f: smt.FuncDeclRef, t: smt.ExprRef) -> bool:
    if smt.is_if(t):
        c, a, b = t.children()
        return (
            f not in _symbols(c)
            and _is_tail_recursive(f, a)
            and _is_tail_recursive(f, b)
        )
    ts = t.children() if smt.is_app(t) and t.decl() == f else [t]
    return not any(f in _symbols(t) for t in ts)


def check_recursion(
    f: smt.FuncDeclRef,
    args: list[smt.ExprRef],
    body: smt.ExprRef,
    decreases: smt.ExprRef | Sequence[smt.ExprRef] | None = None,
    by: Proof | Iterable[Proof] = [],
) -> Proof | str:
    """
    Check that some function satisfies `f(*args) == body`, where `body` calls `f`. Return the reason.

    The first argument must decrease in recursive calls (see `_below`). To check that, suppose that
    every other call returns junk. If z3 proves that `body` is still the same, then it only depends
    on the calls that decrease, so there is such an `f` by well-founded recursion.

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

    `by` are lemmas for the proof, for example that `half(n)` is less than `n`.

    If every call is a tail call, some function satisfies the equation even if the calls never end.
    So this does not show that they do. Pass `decreases` to check it.

    >>> check_recursion(fact, [n], smt.If(n == 0, 1, fact(n - 1)))
    'tail recursive'
    """
    if decreases is None:
        if _is_tail_recursive(f, body):
            return "tail recursive"
        if not args:
            raise ValueError(f"Constant `{f}` appears in its own definition", body)
        decreases = args[0]
    measures = [decreases] if isinstance(decreases, smt.ExprRef) else list(decreases)
    if any(f in _symbols(t) for t in measures):
        raise ValueError(f"What decreases cannot depend on `{f}`", decreases)

    def fresh(sorts) -> list[smt.ExprRef]:
        return _fresh(itertools.repeat("c"), sorts, f(*args), body, *measures)

    ks: list[smt.ExprRef] = []
    if isinstance(body, smt.QuantifierRef) and body.is_lambda():
        ks = fresh(body.var_sort(i) for i in range(body.num_vars()))
        body = smt.substitute_body(body, *ks)
    # The arguments of a call `f(*ys)[*js]` in the body
    ys, js = fresh(a.sort() for a in args), fresh(k.sort() for k in ks)
    decreasing = smt.BoolVal(False)
    for t in reversed(measures):
        if isinstance(t, smt.QuantifierRef) and t.is_lambda():
            t = smt.substitute_body(t, *ks)
        t1 = smt.substitute(t, *zip([*args, *ks], [*ys, *js]))
        # not `==`, which can be overloaded
        decreasing = smt.Or(_below(t1, t), smt.And(smt.Eq(t1, t), decreasing))

    def replace_calls(call: smt.ExprRef) -> smt.ExprRef:
        """The body with `call` for each call `f(*ys)[*js]`"""
        call = smt.Lambda(js, call) if js else call
        # substitute_funs wants Var(0) to be the first argument, but that is the last binder
        call = smt.Lambda(ys[::-1], call).body() if ys else call
        return smt.substitute_funs(body, (f, call))

    def call_f(ys, js) -> smt.ExprRef:
        return smt.Select(f(*ys), *js) if js else f(*ys)

    good = call_f(ys, js)
    (junk,) = fresh([good.sort()])
    if f in _symbols(replace_calls(junk)):
        raise ValueError(f"`{f}` is used other than by calling it", body)
    try:
        return prove(smt.Eq(body, replace_calls(smt.If(decreasing, good, junk))), by=by)
    except SolverFailure as e:
        model = e.args[-1]
        why = "z3 could not decide"
        if isinstance(model, smt.ModelRef):
            at = [[model.eval(x, model_completion=True) for x in xs] for xs in (args, ks)]
            why = f"those in {call_f(*at)} may not"
        raise LemmaError(
            f"Recursive calls of `{f}` must decrease {', '.join(map(str, measures))}, but {why}.\n"
            "Fix the base case, or pass what decreases as `decreases=`, or lemmas as `by=`."
        ) from e


_used: dict[smt.FuncDeclRef, str] = {}
"""The symbols in the bodies of definitions, and the name of a definition that uses each."""

_defined: dict[smt.FuncDeclRef, Proof] = {}
"""The first definitional axiom for each symbol, upgraded if the same equation is checked later."""


def define(
    name: str,
    args: smt.ExprRef | list[smt.ExprRef],
    body: smt.ExprRef,
    decreases: smt.ExprRef | Sequence[smt.ExprRef] | None = None,
    admit=False,
    by: Proof | Iterable[Proof] = [],
) -> Unfolding:
    """
    Define a function. The body may call the function, if `check_recursion` accepts it.
    A symbol cannot be defined after another definition used it, since that could hide a cycle.

    Args:
        name: The name of the term to define.
        args: A single argument or a list of arguments (empty for a constant).
        body: The definition of the term.
        decreases: What decreases in recursive calls. By default, the first argument.
        admit: If True, skip these checks. Then the definition is as risky as an axiom,
            and `config.admit_enabled` must be on.
        by: Lemmas for the proof that the recursive calls decrease.

    Returns:
        Unfolding: The definitional axiom in unfoldable form.
            `kd.define` also records it in `kd.definitions.defns`.
    """
    if isinstance(args, smt.ExprRef):
        args = [args]
    if "!" in name:
        raise ValueError("Names with `!` are reserved for fresh symbols", name)
    sorts = [arg.sort() for arg in args] + [body.sort()]
    f = smt.Function(name, *sorts)
    # TODO: enable this. Currently it causes to many libraries to break
    # f = declare(name, *sorts)
    # TODO: Check body only contain fresh_vars in args
    previous = _defined.get(f)
    if not admit and (previous is None or previous.admit) and f in _used:
        raise ValueError(
            f"`{f}` is already used by `{_used[f]}`. Define it before that"
        )
    lhs = f(*args)
    thm = smt.Eq(lhs, body)
    if args:
        thm = smt.RawForAll(args, thm, patterns=[lhs])
    if previous is not None:
        if previous.thm.eq(thm):
            if admit or not previous.admit:
                return make_unfolding(previous)
        else:
            if config.strict_define:
                raise ValueError("Redefining function", f, "from", previous, "to", thm)
            # The previous axiom still holds, so admitting the new equation is required.
            print("WARNING: Redefining function", f, "from", previous, "to", thm)
            admit = True
    symbols = _symbols(body)
    reason: list[Any] = ["definition"]
    if f in symbols and not admit:
        reason.append(check_recursion(f, args, body, decreases, by))
        if decreases is not None:
            reason.append(decreases)
    def_ax = Proof._create(thm, reason, admit=admit)
    defn = make_unfolding(def_ax)
    if previous is None or not admit:
        _defined[f] = def_ax
    for decl in symbols - {f, *(a.decl() for a in args)}:
        if smt.is_uninterp(decl):
            _used.setdefault(decl, name)
    return defn


def unfold_defns(
    e: smt.ExprRef, defns: Sequence[Unfolding]
) -> tuple[smt.ExprRef, Proof]:
    """
    Unfold definitions in an expression.
    """
    assert all(isinstance(d, Unfolding) for d in defns)
    t = smt.substitute_funs(e, *[(d.decl, d._subst_fun_body) for d in defns])
    return t, kd.axiom(smt.Eq(e, t), by=["unfold_defns", defns])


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


def obtain(thm: smt.QuantifierRef) -> tuple[list[smt.ExprRef], Proof]:
    """
    Skolemize an existential quantifier.
    `exists xs, P(xs) -> P(cs)` for fresh cs
    https://en.wikipedia.org/wiki/Existential_instantiation

    >>> x = smt.Int("x")
    >>> obtain(smt.Exists([x], x >= 0))
    ([x!...], |=  Implies(Exists(x, x >= 0), x!... >= 0))
    """
    # TODO: Hmm. Maybe we don't need to have a Proof? Lessen this to thm.
    assert smt.is_quantifier(thm) and thm.is_exists()
    # Named by the formula: reusing one for an identical formula repeats the same lemma
    skolems = hashed_const(thm, "obtain")
    return skolems, axiom(
        smt.Implies(thm, smt.substitute_body(thm, *skolems)),
        by=["obtain"],
    )


def choose(pf: Proof) -> tuple[list[smt.FuncDeclRef], Proof]:
    """
    Convert a theorem of the form `|= forall xs, exists y0 y1... , P(xs, y0, y1, ...)` to `|= forall xs, P(xs, f0(xs), f1(xs), ...)`.

    >>> x,y,z = smt.Ints("x y z")
    >>> pf = kd.prove(smt.ForAll([x], smt.Exists([y], y >= x)))
    >>> choose(pf)
    ([f!...], |= ForAll(x!..., f!...(x!...) >= x!...))
    """
    assert isinstance(pf, Proof)
    thm = pf.thm
    assert (
        isinstance(thm, smt.QuantifierRef) and thm.is_forall()
    ), "Only support forall exists theorems"
    avs, body = open_binder(thm)
    assert (
        isinstance(body, smt.QuantifierRef) and body.is_exists()
    ), "Only support forall exists theorems"
    evs, inner = open_binder(body)
    skolems = [smt.FreshFunction(*[v.sort() for v in avs], ev.sort()) for ev in evs]
    if not _symbols(thm).isdisjoint(skolems):
        raise ValueError("Fresh functions are already in use. Rename yours", skolems)
    ts = [skolem(*avs) for skolem in skolems]
    return skolems, axiom(
        smt.ForAll(avs, smt.substitute(inner, *zip(evs, ts))),
        by=["skolemize", skolems, pf],
    )


def herb(thm: smt.QuantifierRef, prefixes=None) -> tuple[list[smt.ExprRef], Proof]:
    """
    Herbrandize a theorem.
    It is sufficient to prove a theorem for fresh consts to prove a universal.
    Note: Perhaps lambdaized form is better? Return vars and lamda that could receive `|= P[vars]`

    >>> x = smt.Int("x")
    >>> herb(smt.ForAll([x], x >= x))
    ([x!...], |=  Implies(x!... >= x!..., ForAll(x, x >= x)))
    """
    assert smt.is_quantifier(thm) and thm.is_forall()
    # Named by the formula, like ε x. ¬P(x): the lemma for a formula is always the same lemma
    herbs = hashed_const(thm, "herb", prefixes)
    return herbs, axiom(
        smt.Implies(smt.substitute_body(thm, *herbs), thm),
        by=["herbrand"],
    )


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
        smt.RawForAll(
            [f, g],
            # not `==`, which can be overloaded
            smt.Eq(smt.Eq(f, g), smt.RawForAll(xs, smt.Eq(f[*xs], g[*xs]))),
        ),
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
    """
    Build a basic induction principle for an algebraic datatype.

    There is also a hypothesis for a value inside a wrapper that was created with it, like an option.

    >>> T, O = Inductive("Chain907"), Inductive("OptChain907")
    >>> O.declare("None_")
    >>> O.declare("Some", ("val", T))
    >>> T.declare("Link", ("next", O))
    >>> T, O = create_inductives([T, O])
    >>> t, P = smt.Const("t", T), smt.Function("P", T, smt.BoolSort())
    >>> induct_inductive(t, smt.Lambda([t], P(t)))
    |= Implies(ForAll(next!...,
                   Implies(Implies(is(Some, next!...),
                                   P(val(next!...))),
                           P(Link(next!...)))),
            P(t))
    """
    DT = x.sort()
    assert isinstance(DT, smt.DatatypeSortRef)
    """assert (
        isisntance(P,QuantififerRef) and P.is_lambda()
    )  # TODO: Hmm. Actually it should just be arraysort"""
    hyps = []
    for i in range(DT.num_constructors()):
        constructor = DT.constructor(i)
        n = range(constructor.arity())
        args = _fresh(
            [DT.accessor(i, j).name() for j in n], [constructor.domain(j) for j in n], P
        )
        head = P(constructor(*args))
        for arg in reversed(args):
            for conds, part in reversed(_parts(arg, DT)):
                hyp = smt.Implies(smt.And(conds), P(part)) if conds else P(part)
                head = smt.Implies(hyp, head)
        # Raw, because a hypothesis added about `args` may not hold in `x`
        hyps.append(smt.RawForAll(args, head) if args else head)
    conc = P(x)
    return axiom(smt.Implies(smt.And(hyps), conc), by="induction_axiom_schema")


_datatypes: dict[str, smt.DatatypeSortRef] = {}
"""Registry of existing Inductives. Disallows duplicates"""


def create_inductives(dts: Sequence[smt.Datatype]) -> list[smt.DatatypeSortRef]:
    """
    Create `Inductive`s that can have each other as fields.

    `induct` is not mutual induction. It has hypotheses for the values of its own sort, also inside of
    fields that are the other datatypes, but only one layer of those (see `_parts`).

    >>> Tree, Forest = Inductive("Tree908"), Inductive("Forest908")
    >>> Tree.declare("Node", ("kids", Forest))
    >>> Forest.declare("Nil")
    >>> Forest.declare("Cons", ("head", Tree), ("tail", Forest))
    >>> Tree, Forest = create_inductives([Tree, Forest])
    >>> Tree.Node(Forest.Nil)
    Node(Nil)
    """
    names = [dt.name for dt in dts]  # type: ignore
    # z3 makes datatypes of the same name the same sort, silently
    if len(set(names)) != len(names):
        raise ValueError("Duplicate Inductive names", names)
    sorts = list(smt.CreateDatatypes(*dts))
    for sort in sorts:
        # Sanity check no duplicate names. Causes confusion.
        names = set()
        for i in range(sort.num_constructors()):
            cons = sort.constructor(i)
            n = cons.name()
            if n in names:
                raise Exception("Duplicate constructor name", n)
            names.add(n)
            for j in range(cons.arity()):
                n = sort.accessor(i, j).name()
                if n in names:
                    raise Exception("Duplicate field name", n)
                names.add(n)
    for sort in sorts:
        kd.notation.induct.register(sort, induct_inductive)
        _datatypes[sort.name()] = sort
        _created_with[sort] = [s for s in sorts if s != sort]
    return sorts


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

    def create() -> smt.DatatypeSortRef:
        return create_inductives([dt])[0]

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
