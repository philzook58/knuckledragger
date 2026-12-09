"""
Tactics are helpers that organize calls to the kernel. The code of these helpers don't have to be trusted.
"""

import kdrag as kd
import kdrag.smt as smt
import kdrag.config
import kdrag.rewrite
import kdrag.solvers as solvers
from enum import IntEnum
import operator as op
from typing import TYPE_CHECKING, NamedTuple, Optional, Sequence, Callable, Any, cast
import pprint
from functools import cache, partial
import traceback
import linecache
import inspect
import time
from dataclasses import dataclass, field
import kdrag.parsers.microlean as microlean
import kdrag.solvers.egraph as egraph
from kdrag.printers.pretty import pretty_goal
import kdrag.diagnose as diagnose

if TYPE_CHECKING:
    import sympy  # imported lazily: it is slow to import


def Fun(thm: smt.BoolRef, cb: Callable[..., kd.kernel.Proof]) -> kd.kernel.Proof:
    """
    Prove `∀xs. P(xs)` from `cb(*xs, goal)`, like Lean's `fun xs => ...`.

    Each parameter of `cb` but the last opens one ∀ binder, named by the
    parameter. The last receives the remaining goal, hypotheses included, and
    `cb` returns its proof.

    >>> x, y = smt.Ints("x y")
    >>> Fun(smt.ForAll([x, y], y > 0, x + y > x), lambda x, y, goal: kd.prove(goal))
    |= ForAll([x, y], Implies(y > 0, x + y > x))
    """
    params = list(inspect.signature(cb).parameters.values())
    if not params or any(
        p.kind != p.POSITIONAL_OR_KEYWORD or p.default is not p.empty for p in params
    ):
        raise ValueError("Fun needs plain positional parameters ending in the goal")
    vs: list[smt.ExprRef] = []

    def worker(goal: smt.BoolRef, names: list[str]) -> kd.kernel.Proof:
        if not names:
            pf = cb(*vs, goal)
            if not (isinstance(pf, kd.kernel.Proof) and pf.thm.eq(goal)):
                raise ValueError("Fun body must return a proof of its goal", goal, pf)
            return pf
        if not (isinstance(goal, smt.QuantifierRef) and goal.is_forall()):
            raise ValueError(f"No ∀ left to bind {names}", goal)
        k = goal.num_vars()
        if k > len(names):
            raise ValueError(f"Need {k} names for the binders of {goal}, got {names}")
        # xs fresh, and |= P(xs) → ∀x. P(x)
        xs, ab = kd.kernel.herb(goal, " ".join(names[:k]))
        vs.extend(xs)
        return kd.kernel.modus(ab, worker(ab.thm.arg(0), names[k:]))

    return worker(thm, [p.name for p in params[:-1]])


def choose_fun(
    vs: list[smt.ExprRef], ex: smt.QuantifierRef
) -> tuple[list[smt.FuncDeclRef], kd.kernel.Proof]:
    """
    Choice functions of `vs` that pick a witness of `ex` whenever one exists.
    Returns `fs` and `|= ForAll(vs, Implies(ex, body[fs(vs)]))`.

    >>> x, y = smt.Ints("x y")
    >>> choose_fun([x], smt.Exists([y], y * y == x))
    ([f!...], |= ForAll(x!..., ...))
    """
    assert isinstance(ex, smt.QuantifierRef) and ex.is_exists()
    ys = [smt.FreshConst(ex.var_sort(i), prefix=ex.var_name(i)) for i in range(ex.num_vars())]
    # ∀vs ∃ys. (∃ys. P) → P holds by kernel rules alone: open the ∀ (herb),
    # take witnesses of the ∃ (obtain), and reintroduce the outer ∃ (forget).
    goal = smt.ForAll(vs, smt.Exists(ys, smt.Implies(ex, smt.substitute_body(ex, *ys))))
    _, herb_lemma = kd.kernel.herb(goal)
    inner = herb_lemma.thm.arg(0)
    assert isinstance(inner, smt.QuantifierRef)
    ex_c = inner.body().arg(0)
    assert isinstance(ex_c, smt.QuantifierRef)
    ws, obtain_lemma = kd.kernel.obtain(ex_c)
    witnessed = kd.kernel.modus(kd.kernel.forget(ws, inner), obtain_lemma)
    return kd.kernel.choose(kd.kernel.modus(herb_lemma, witnessed))


def skolem(pf: kd.kernel.Proof) -> tuple[list[smt.ExprRef], kd.kernel.Proof]:
    """
    Skolemize an existential quantifier.

    >>> x = smt.Int("x")
    >>> pf = kd.prove(smt.Exists([x], x > 0))
    >>> skolem(pf)
    ([x!...], |= x!... > 0)
    """
    thm = pf.thm
    assert isinstance(thm, smt.QuantifierRef)
    skolems, pfab = kd.kernel.obtain(thm)
    return skolems, kd.kernel.modus(pfab, pf)


class Calc:
    """
    Calc is for equational reasoning.
    One can write a sequence of formulas interspersed with useful lemmas.
    """

    class _Mode(IntEnum):
        EQ = 0
        LE = 1
        LT = 2
        GT = 3
        GE = 4

        def __str__(self):
            names = ["==", "<=", "<", ">", ">="]
            return names[self]

        @property
        def op(self):
            ops = [op.eq, op.le, op.lt, op.gt, op.ge]
            return ops[self]

        def trans(self, y):
            """Allowed transitions"""
            if self == y or self == self.EQ:
                return True
            else:
                if self == self.LE and y == self.LT or self == self.GE and y == self.GT:
                    return True
                else:
                    return False

    def __init__(self, vars: list[smt.ExprRef], lhs: smt.ExprRef, assume=[]):
        self.start_time = time.perf_counter()
        self.vars = vars
        self.lhs = lhs
        self.iterm = lhs  # intermediate term
        self.assume = assume
        self.lemma = kd.kernel.prove(self._forall(smt.Eq(lhs, lhs)))
        self.mode = self._Mode.EQ

    def _forall(
        self, body: smt.BoolRef | smt.QuantifierRef
    ) -> smt.BoolRef | smt.QuantifierRef:
        if len(self.assume) == 1:
            body = smt.Implies(self.assume[0], body)
        elif len(self.assume) > 1:
            body = smt.Implies(smt.And(self.assume), body)
        if len(self.vars) == 0:
            return body
        else:
            return smt.ForAll(self.vars, body)

    def _lemma(self, rhs, by, **kwargs):
        op = self.mode.op
        l = kd.kernel.prove(self._forall(op(self.iterm, rhs)), by=by, **kwargs)
        self.lemma = kd.prove(
            self._forall(op(self.lhs, rhs)), by=[l, self.lemma], **kwargs
        )
        self.iterm = rhs

    def eq(self, rhs, by=[], **kwargs):
        self._lemma(rhs, by, **kwargs)
        return self

    def _set_mode(self, newmode):
        if not self.mode.trans(newmode):
            raise kd.kernel.LemmaError(
                "Cannot change from", self.mode, "to", newmode, "in Calc"
            )
        self.mode = newmode

    def le(self, rhs, by=[]):
        self._set_mode(Calc._Mode.LE)
        self._lemma(rhs, by)
        return self

    def lt(self, rhs, by=[]):
        self._set_mode(Calc._Mode.LT)
        self._lemma(rhs, by)
        return self

    def ge(self, rhs, by=[]):
        self._set_mode(Calc._Mode.GE)
        self._lemma(rhs, by)
        return self

    def gt(self, rhs, by=[]):
        self._set_mode(Calc._Mode.GT)
        self._lemma(rhs, by)
        return self

    def __repr__(self):
        return "... " + str(self.mode) + " " + repr(self.iterm)

    def qed(self, **kwargs):
        kdrag.config.perf_event(
            "Calc", self.lemma, time.perf_counter() - self.start_time
        )
        return self.lemma


def simp_tac(e: smt.ExprRef) -> kd.kernel.Proof:
    """
    Simplify an expression using simp and return the resulting equality as a proof.

    >>> import kdrag.theories.nat as nat
    >>> simp_tac(nat.Z + nat.S(nat.Z))
    |= Nat.add(Z, S(Z)) == S(Z)
    """
    trace = []
    e1 = kd.simp(e, trace=trace)
    return kd.kernel.prove(smt.Eq(e, e1), by=trace)


simps = {}


def auto(shows=None, **kwargs) -> kd.kernel.Proof:
    # enables shows parameter. Should I just put this in prove? Makes it a bit weird
    assert shows is not None
    return kd.prove(shows, **kwargs)


def prove(
    thm: smt.BoolRef,
    fixes: list[smt.ExprRef] = [],
    assumes: list[smt.BoolRef] = [],
    by: Optional[kd.kernel.Proof | Sequence[kd.kernel.Proof]] = None,
    admit=False,
    timeout=1000,
    dump=False,
    solver=None,
    # defns=True,
    # induct=False,
    # simps=simps,
    # intros / fix / herb = False
    unfold: Optional[int | list[smt.FuncDeclRef]] = None,
    *,
    _goal: Optional["Goal"] = None,
) -> kd.kernel.Proof:
    """Prove a theorem using a list of previously proved lemmas.

    In essence `prove(Implies(by, thm))`.

    Solver failures report the goal and any verified change to `by`.

    ``solver`` accepts a solver factory or "z3", "cvc5", "vampire", "eprover".

    :param thm: The theorem to prove.
    Args:
        thm (smt.BoolRef): The theorem to prove.
        by (list[Proof]): A list of previously proved lemmas.
        admit     (bool): If True, admit the theorem without proof.

    Returns:
        Proof: A proof object of thm

    >>> prove(smt.BoolVal(True))
    |= True

    >>> prove(smt.RealVal(1) >= smt.RealVal(0))
    |= 1 >= 0

    >>> x = smt.Int("x")
    >>> succ = kd.define("succ", [x], x + 1)
    >>> prove(succ(x) == x + 1, unfold=1)
    |= succ(x) == x + 1
    >>> succ2 = kd.define("succ2", [x], succ(succ(x)))
    >>> prove(succ2(x) == x + 2, unfold=2)
    |= succ2(x) == x + 2
    >>> prove(succ(x) == x + 1, unfold=[succ])
    |= succ(x) == x + 1
    """
    start_time = time.perf_counter()

    if assumes:
        thm = smt.Implies(smt.And(assumes), thm)
    if fixes:
        thm = smt.ForAll(fixes, thm)

    if by is None:
        by_list: list[kd.kernel.Proof] = []
    elif isinstance(by, kd.Proof):
        by_list = [by]
    else:
        by_list = list(by)

    if unfold is None:
        pass
    elif isinstance(unfold, int):
        trace = []
        thm1 = thm
        for i in range(unfold):
            thm1 = kd.rewrite.unfold(thm1, trace=trace)
        # It is arguable if we're better off dumping trace into by or hiding trace
        if not thm.eq(thm1):
            by_list.extend(cast(list[kd.kernel.Proof], trace))
    elif isinstance(unfold, list):
        trace = []
        thm1 = kd.rewrite.unfold(thm, decls=unfold, trace=trace)
        if not thm.eq(thm1):
            by_list.extend(cast(list[kd.kernel.Proof], trace))

    try:
        pf = kd.kernel.prove(
            thm, by=by_list, timeout=timeout, dump=dump, solver=solver, admit=admit
        )
        kdrag.config.perf_event("prove", thm, time.perf_counter() - start_time)
        return pf
    except (kd.kernel.SolverFailure, TimeoutError) as error:
        if (
            isinstance(error, kd.kernel.SolverFailure)
            and len(error.args) == 4
            and time.perf_counter() - start_time > timeout / 1000
        ):
            error = TimeoutError()
        if _goal is not None:
            raise _AutoFailure(_goal, error, by_list, timeout) from None
        # Keep the diagnostic independent of the exception that owns it.
        error_info = type(error)(*error.args)
        explain = partial(
            diagnose.explain,
            Goal([], [], thm),
            error_info,
            by_list,
            timeout,
            source="prove",
            solver=solver,
        )
        if isinstance(error, kd.kernel.SolverFailure):
            error.diagnostic = explain
            raise
        raise TimeoutError("\n" + explain()) from None


def exact(thm: smt.BoolRef, pf: kd.kernel.Proof) -> kd.kernel.Proof:
    """Check a proof against a statement without calling a solver.

    Infer arguments of outer universal quantifiers by one-way matching.
    All arguments must be determined; premises are not discharged. Bound
    variable names may differ, and the returned proof keeps its binder names.

    >>> x = smt.Int("x")
    >>> pf = kd.prove(smt.ForAll([x], x + 0 == x))
    >>> exact(smt.IntVal(3) + 0 == 3, pf)
    |= 3 + 0 == 3
    """
    if not isinstance(thm, smt.BoolRef) or not isinstance(pf, kd.Proof):
        raise TypeError("exact expects a statement and a Proof")
    if kd.utils.alpha_eq(pf.thm, thm):
        return pf
    vs = []
    body = pf.thm
    while isinstance(body, smt.QuantifierRef) and body.is_forall():
        binders, body = kd.utils.open_binder(body)
        vs.extend(binders)
        subst = kd.utils.pmatch(vs, body, thm)
        if subst is not None and all(v in subst for v in vs):
            result = pf(*(subst[v] for v in vs))
            if kd.utils.alpha_eq(result.thm, thm):
                return result
    raise ValueError("Exact theorem mismatch. Expected:", thm, "Given:", pf.thm)



def _by(thm: smt.BoolRef, *by: kd.kernel.Proof, **kwargs) -> kd.kernel.Proof:
    """
    Term-style proofs as methods on statements: `thm.by(l1, l2)` is
    `prove(thm, by=[l1, l2])`, `thm.exact(pf)` is `exact(thm, pf)`, and
    `thm.fun(cb)` is `Fun(thm, cb)`.

    >>> x, y = smt.Ints("x y")
    >>> add_comm = smt.ForAll([x, y], x + y == y + x).by()
    >>> (smt.IntVal(3) + y == y + 3).exact(add_comm)
    |= 3 + y == y + 3
    >>> smt.ForAll([x], x + 1 > x).fun(lambda x, goal: goal.by(add_comm(x, 1)))
    |= ForAll(x, x + 1 > x)
    """
    return prove(thm, by=list(by), **kwargs)


smt.BoolRef.by = _by  # type: ignore[ty:missing-attribute]
smt.BoolRef.exact = exact  # type: ignore[ty:missing-attribute]
smt.QuantifierRef.fun = Fun  # type: ignore[ty:missing-attribute]

def vprove(thm: smt.BoolRef, **kwargs) -> kd.kernel.Proof:
    """
    Prove a theorem using an egraph-based solver.

    >>> x = smt.Int("x")
    >>> vprove(x + 1 > x)
    |= x + 1 > x
    """
    return prove(thm, solver=solvers.VampireSolver, **kwargs)


def simp(t: smt.ExprRef, by: list[kd.kernel.Proof] = [], **kwargs) -> kd.kernel.Proof:
    rules = [kd.rewrite.rewrite_of_expr(lem.thm) for lem in by]
    t1 = kd.rewrite.rewrite_once(t, rules)
    return prove(smt.Eq(t, t1), by=by, **kwargs)


def cong(t: smt.ExprRef, a: smt.ExprRef, b: smt.ExprRef) -> kd.kernel.Proof:
    """
    Congruence: prove `a == b -> t == t[a := b]`, replacing every occurrence of `a`.

    The solver only sees fresh constants in place of `a` and `b`. Asking it directly
    is unreliable when `a` and `b` are lambdas (#129).

    >>> x = smt.Int("x")
    >>> F, G = smt.Lambda([x], x + 1), smt.Lambda([x], 1 + x)
    >>> f = smt.Function("f", F.sort(), smt.IntSort())
    >>> cong(f(F) + 2, F, G)
    |= Implies((Lambda(x, x + 1)) == (Lambda(x, 1 + x)),
            f(Lambda(x, x + 1)) + 2 == f(Lambda(x, 1 + x)) + 2)
    """
    x, y = smt.FreshConst(a.sort(), prefix="a"), smt.FreshConst(a.sort(), prefix="b")
    ctx = smt.substitute(t, (a, x))
    q = smt.ForAll(
        [x, y], smt.Implies(x == y, smt.Eq(ctx, smt.substitute(ctx, (x, y))))
    )
    cs, herb = kd.kernel.herb(q)
    body = smt.substitute_body(q, *cs)
    assert isinstance(body, smt.BoolRef)
    pf = kd.kernel.modus(herb, kd.kernel.prove(body))
    return kd.kernel.instan([a, b], pf)


def _rw_step(
    t: smt.BoolRef,
    old: smt.ExprRef,
    new: smt.ExprRef,
    hyps: list[smt.BoolRef],
    by: list[kd.kernel.Proof],
) -> tuple[smt.ExprRef, kd.kernel.Proof]:
    """
    Rewrite `old` to `new` in `t` and prove `hyps -> t == t[old := new]`, like `kernel.subst`. The solver proves only `hyps -> old == new`,
    which is small; substitution, or `cong` under hypotheses, puts it back into `t`.
    Asking the solver for `t == t[old := new]` directly timed out on large goals.
    """
    eq = smt.Eq(old, new)
    if not hyps:
        local = by[0] if by and by[0].thm.eq(eq) else kd.kernel.prove(eq, by=by)
        return kd.kernel.subst(t, [local])
    hyp = hyps[0] if len(hyps) == 1 else smt.And(hyps)
    local = kd.kernel.prove(smt.Implies(hyp, eq), by=by)
    step = kd.kernel.compose(local, cong(t, old, new))
    return step.thm.arg(1).arg(1), step


def _forall_named(xs: list[smt.ExprRef], body: smt.BoolRef) -> smt.QuantifierRef:
    """`ForAll(xs, body)` over fresh constants, binding `x!12` as `x` when that can't capture."""
    names = [smt.Const(x.decl().name().split("!")[0], x.sort()) for x in xs]
    distinct = len({n.decl().name() for n in names}) == len(names)
    if distinct and kd.utils.free_in(names, body):
        return smt.ForAll(names, smt.substitute(body, *zip(xs, names)))
    return smt.ForAll(xs, body)


def subst(
    pf: kd.kernel.Proof, vs: list[smt.ExprRef], subst: list[smt.ExprRef]
) -> kd.kernel.Proof:
    """
    Perform substitution into a forall quantified proof, instantiating into a new context vs

    >>> x,y,z = smt.Reals("x y z")
    >>> p = kd.prove(smt.ForAll([x,z], smt.And(z == z, x == x)))
    >>> subst(p, [y, z], [y + 1, z])
    |= ForAll([y, z], And(z == z, y + 1 == y + 1))
    """
    assert isinstance(pf.thm, smt.QuantifierRef)
    vs1, ab = kd.kernel.herb(
        smt.ForAll(vs, smt.substitute_body(pf.thm, *subst))
    )
    a = kd.kernel.instan([smt.substitute(t, *zip(vs, vs1)) for t in subst], pf)
    return kd.kernel.modus(ab, a)


class Goal(NamedTuple):
    # TODO: also put eigenvariables, unification variables in here
    sig: list[smt.ExprRef]
    ctx: list[smt.BoolRef]
    goal: smt.BoolRef | smt.QuantifierRef

    def __repr__(self):
        if self.is_empty():
            return "Nothing to do!"
        ctxrepr = pprint.pformat(self.ctx)
        goalrepr = repr(self.goal)
        totlen = len(ctxrepr) + len(goalrepr)
        if totlen <= 75:
            goalctx = ctxrepr + " ?|= " + repr(self.goal)
        elif totlen <= 1000:
            goalctx = ctxrepr + "\n?|= " + repr(self.goal)
        else:
            kdgoal = smt.Function("KDGOAL", smt.BoolSort(), smt.BoolSort())
            kdctx = smt.Function("KDCTX", smt.BoolSort(), smt.BoolSort())
            if len(self.ctx) == 0:
                return "?|= " + kdgoal(self.goal).sexpr()
            else:
                return (
                    "?= "
                    + smt.Implies(kdctx(smt.And(self.ctx)), kdgoal(self.goal)).sexpr()
                )
        if len(self.sig) == 0:
            return goalctx
        else:
            sigrepr = pprint.pformat(self.sig)
            if len(sigrepr) + len(goalctx) >= 80:
                return repr(self.sig) + ";\n" + goalctx
            else:
                return repr(self.sig) + " ; " + goalctx

    # def formula(self) -> smt.BoolRef:
    #   return kd.QForAll(self.sig, *self.ctx, self.goal)

    @classmethod
    def empty(cls) -> "Goal":
        return Goal(
            [],
            [],
            smt.Or(
                smt.BoolVal(True), smt.Bool("KNUCKLEDRAGGER_EMPTYGOAL")
            ),  # trivial _and_ specially marked
        )

    def to_expr(self):
        """
        Convert goal into formula it represents

        >>> x = smt.Int("x")
        >>> Goal(sig=[x], ctx=[x > 0], goal=x > -1).to_expr()
        Implies(x > 0, x > -1)
        >>> Goal(sig=[], ctx=[], goal=x > 0).to_expr()
        x > 0
        >>> Goal(sig=[], ctx=[x > 0], goal=x > -1).to_expr()
        Implies(x > 0, x > -1)
        """
        if self.ctx:
            return kd.QImplies(*self.ctx, self.goal)
        else:
            return self.goal

    def ctx_find(self, n: int | smt.BoolRef) -> tuple[int, smt.BoolRef]:
        """
        Find a hypothesis in the context by index or by matching expression.

        >>> x = smt.Int("x")
        >>> g = Goal(sig=[], ctx=[x > 0, x < 10], goal=x == 5)
        >>> g.ctx_find(0)
        (0, x > 0)
        >>> g.ctx_find(x < 10)
        (1, x < 10)
        """
        if isinstance(n, int):
            if n < 0:
                n += len(self.ctx)
            return n, self.ctx[n]
        else:
            for i, h in enumerate(self.ctx):
                if h.eq(n):
                    return i, h
            raise KeyError(f"Hypothesis {n} not found in context")

    def proof(self) -> "ProofState":
        return ProofState(self)

    def is_empty(self) -> bool:
        return self == Goal.empty()


@dataclass
class LemmaCallback:
    cb: Callable[[], None]
    annot: object = None


@dataclass
class _ProofScope:
    """The pending goals, reconstruction callbacks, and lemmas for one target goal."""

    target_goal: Goal
    goals: list[Goal | LemmaCallback] = field(init=False)
    lemmas: list[dict[int, kd.kernel.Proof]] = field(default_factory=lambda: [{}])
    start_time: float = field(default_factory=time.perf_counter)

    def __post_init__(self):
        self.goals = [self.target_goal]

    def build_proof(self, **kwargs) -> kd.kernel.Proof:
        """Get the target proof, reconstructing it from the recorded lemmas on a miss."""
        target = self.target_goal.to_expr()
        proof = self.lemmas[-1].get(target.get_id())
        if proof is not None:
            return proof
        by = [*kwargs.pop("by", ()), *self.lemmas[-1].values()]
        return kd.kernel.prove(target, by=by, **kwargs)


def Lemma(goal: smt.BoolRef, fixes=None, assumes=None) -> "ProofState":
    return Goal(
        sig=[] if fixes is None else fixes,
        ctx=[] if assumes is None else assumes,
        goal=goal,
    ).proof()


@cache
def _modus_ponens() -> kd.kernel.Proof:
    """Prove the propositional helper once, then instantiate it without search."""
    a, b = smt.Bools("a b")
    return kd.kernel.prove(
        smt.RawForAll([a, b], smt.Implies(smt.And(a, smt.Implies(a, b)), b)),
        solver=smt.Z3Solver,
    )


class _AutoFailure(ValueError):
    """An open goal that auto could not discharge."""

    def __init__(
        self,
        goal: Goal,
        error: kd.kernel.SolverFailure | TimeoutError,
        by=(),
        timeout: int = 1000,
    ):
        super().__init__("auto failed on goal", goal)
        self.goal = goal
        self.error = error
        self.by = by
        self.timeout = timeout

    def __str__(self) -> str:
        # Computed only when shown, since failures are also used for control flow.
        # Leading newline so the goal starts on its own line after "_AutoFailure:".
        return "\n" + diagnose.explain(
            self.goal, self.error, self.by, self.timeout
        )


class _UnfinishedFocus(ValueError):
    """A `with l:` block that ended with its goal still open."""

    def __init__(self, goal: Goal):
        super().__init__("Unfinished focused proof", goal)
        self.goal = goal


@cache
def _iff_intro() -> kd.kernel.Proof:
    """Assemble an equivalence without searching inside its quantified operands."""
    ctx, p, q = smt.Bools("ctx p q")
    return kd.kernel.prove(
        smt.RawForAll(
            [ctx, p, q],
            smt.Implies(
                smt.Implies(ctx, smt.Implies(p, q)),
                smt.Implies(
                    smt.Implies(ctx, smt.Implies(q, p)),
                    smt.Implies(ctx, smt.Eq(p, q)),
                ),
            ),
        ),
    )


class ProofState:
    """
    A tactic class for interactive proofs.
    `ProofState` stores a mutational partial proof state that can be changed via tactic methods.
    Once proof is completed, an actual `kd.Proof` object is constructed by the `Lemma.qed` method.
    `ProofState` is not part of the trusted code base and bugs in its implementation are not a soundness concern.
    `ProofState` "merely" orchestrates and infers info for calls to the kernel.
    In my experience it is best to run the entire Lemma mutation in a single Jupyter cell while experimenting.

    ProofState can be seen as
    - A Builder or Factory for kd.Proof objects. `l.qed()` is the analog of a `build` function which calls the constructor `kd.prove` under the hood
    - A node of a Zipper-like context for a proof tree. In other words a partially complete proof.

    """

    def __init__(self, goal: Goal):
        # The root scope is at the bottom. Each `with l:` pushes a scope for
        # the current goal, and tactics work on the scope at the top.
        self._scopes = [_ProofScope(goal)]

    @property
    def lemmas(self) -> list[dict[int, kd.kernel.Proof]]:
        return self._scopes[-1].lemmas

    def add_lemma(self, lemma: kd.kernel.Proof):
        """
        Record a lemma in the current ProofState state.
        """
        self.lemmas[-1][lemma.thm.get_id()] = lemma

    def get_lemma(self, thm: smt.BoolRef) -> kd.kernel.Proof:
        l = self.lemmas[-1].get(thm.get_id())
        if l is None:
            return kdrag.kernel.prove(thm, by=list(self.lemmas[-1].values()))
        else:
            return l

    def push_lemmas(self):
        self.lemmas.append({})

    def pop_lemmas(self):
        self.lemmas.pop()

    def search(self, *args, at=None, db={}, quiet=False):
        """
        Print and return matching lemmas for the goal, a hypothesis, or explicit terms.

        Pass a function symbol such as `real.sin` to find lemmas mentioning it.
        Set `quiet=True` to use the returned dictionary without printing.

        >>> import kdrag.theories.nat as nat
        >>> n = smt.Const("n", nat.Nat)
        >>> l = Lemma(smt.ForAll([n], nat.Z + n == n))
        >>> db = kd.utils.lemma_db()
        >>> res = l.search(db={"kdrag.theories.nat.add_Z": nat.add_Z})
        Search results:
          -  nat.add_Z: ...
        >>> ("kdrag.theories.nat.add_Z", nat.add_Z) in res
        True
        >>> ("kdrag.theories.nat.add_S", nat.add_S) in res
        False
        >>> ("kdrag.theories.nat.add_S", nat.add_S) in l.search(nat.add, db=db, quiet=True)
        True
        """
        if at is not None:
            args = (self.top_goal().ctx[at],)
        elif not args:
            args = (self.top_goal().goal,)
        matches = kd.utils.search(*args, db=db)
        if not quiet:
            if matches:
                print("Search results:")
                for name, proof in matches:
                    print(kd.utils._format_lemma(name, proof))
            else:
                print("No matching lemmas.")
        return matches

    @property
    def ctx(self):
        return self.top_goal().ctx

    @property
    def goal(self):
        return self.top_goal().goal

    def fixes(self, prefixes=None) -> Sequence[smt.ExprRef]:
        """fixes opens a forall quantifier. ?|= forall x, p(x) becomes x ?|= p(x)

        >>> x,y = smt.Ints("x y")
        >>> l = Lemma(kd.QForAll([x,y], y >= 0, x + y >= x))
        >>> _x, _y = l.fixes()
        >>> l
        [x!..., y!...] ?|= Implies(y!... >= 0, x!... + y!... >= x!...)
        >>> _x, _y
        (x!..., y!...)
        >>> _x.eq(x)
        False
        >>> Lemma(kd.QForAll([x,y], x >= 0)).fixes("z w")
        [z!..., w!...]
        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        if isinstance(goal, smt.QuantifierRef) and goal.is_forall():
            self.pop_goal()
            vs, herb_lemma = kd.kernel.herb(goal, prefixes)
            # self.add_lemma(herb_lemma)
            newgoal = herb_lemma.thm.arg(0)

            def cb():
                if len(ctx) == 0:
                    l = self.get_lemma(newgoal)
                    self.add_lemma(kd.kernel.modus(herb_lemma, l))
                else:
                    l = self.get_lemma(smt.Implies(smt.And(ctx), newgoal))
                    self.add_lemma(kd.kernel.compose(l, herb_lemma))

            self.push_goals(LemmaCallback(cb, annot=("fixes", goal)))
            self.push_goals(goalctx._replace(sig=goalctx.sig + vs, goal=newgoal))
            return vs
        else:
            raise ValueError(f"fixes tactic failed. Not a forall {goal}")

    def fix(self, prefix=None) -> smt.ExprRef:
        """
        Open a single ForAll quantifier

        >>> x = smt.Int("x")
        >>> l = Lemma(smt.ForAll([x], x != x + 1))
        >>> _x = l.fix()
        >>> l
        [x!...] ; [] ?|= x!... != x!... + 1
        >>> _x.eq(x)
        False
        >>> Lemma(smt.ForAll([x], x != x + 1)).fix("w")
        w!...

        """
        vs = self.fixes(prefixes=prefix)
        if len(vs) > 1:
            raise ValueError("fix tactic failed. More than one variable in quantifier")
        return vs[0]

    def qfix(self, prefix=None) -> smt.ExprRef:
        n = self.fix(prefix=prefix)
        self.intro()
        return n

    def qfixes(self, prefixes=None) -> Sequence[smt.ExprRef]:
        vs = self.fixes(prefixes=prefixes)
        self.intro()
        return vs

    def intro(self) -> smt.BoolRef:
        """
        intro opens an implication. ?|= p -> q becomes p ?|= q

        >>> p,q,r = smt.Bools("p q r")
        >>> l = Lemma(smt.Implies(p, q))
        >>> l.intro()
        p
        >>> l
        [p] ?|= q
        >>> l = Lemma(smt.Not(q))
        >>> l.intro()
        q
        >>> l
        [q] ?|= False
        """
        goalctx = self.top_goal()
        goal = goalctx.goal
        ctx = goalctx.ctx
        if smt.is_implies(goal):
            self.pop_goal()
            hyp = goal.arg(0)
            self.push_goals(goalctx._replace(ctx=ctx + [hyp], goal=goal.arg(1)))
            return hyp  # TODO: should return hyp
        elif smt.is_not(goal):
            self.pop_goal()
            hyp = goal.arg(0)
            self.push_goals(goalctx._replace(ctx=ctx + [hyp], goal=smt.BoolVal(False)))
            return hyp
        elif smt.is_distinct(goal):
            self.pop_goal()
            if goal.num_args() != 2:
                raise NotImplementedError("Intro only implemented for two arguments")
            else:
                hyp = smt.Eq(goal.arg(0), goal.arg(1))
                self.push_goals(
                    goalctx._replace(ctx=ctx + [hyp], goal=smt.BoolVal(False))
                )
                return hyp
        elif (
            smt.is_or(goal) and smt.is_not(goal.arg(0))
        ):  # if implies a -> b gets classically unwound to Or(Not(a), b). TODO: Maybe I should remove this
            self.pop_goal()
            hyp = goal.arg(0).arg(0)
            if goal.num_args() == 2:
                self.push_goals(goalctx._replace(ctx=ctx + [hyp], goal=goal.arg(1)))
            else:
                self.push_goals(
                    goalctx._replace(ctx=ctx + [hyp], goal=smt.Or(goal.children()[1:]))
                )
            return hyp
        elif isinstance(goal, smt.QuantifierRef) and goal.is_forall():
            raise ValueError(
                "Intro failed on goal. Use fixes/fix to open forall quantifier", goal
            )
        else:
            raise ValueError("Intro failed on goal", goal)

    def intros(self) -> Sequence[smt.BoolRef]:
        """Introduce all leading implications and return their premises in order.

        Stop at a universal quantifier or any non-implication. Conjunctions
        remain grouped premises; no applicable implication returns an empty list.

        >>> p, q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(p, smt.Implies(q, p)))
        >>> l.intros()
        [p, q]
        >>> l
        [p, q] ?|= p
        """
        hypotheses = []
        while smt.is_implies(self.goal):
            hypotheses.append(self.intro())
        return hypotheses

    def splintro(self):
        """
        Split and intro on a conjunction in the goal.

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(smt.And(p, q), p))
        >>> l.splintro()
        [p, q] ?|= p
        """
        self.intro()
        return self.split(at=-1)

    def assumes(self, hyp: smt.BoolRef):
        """

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(p, q))
        >>> l.assumes(p)
        p
        >>> l
        [p] ?|= q
        """
        hyp1 = self.intro()
        if hyp1.eq(hyp):
            return hyp
        else:
            raise ValueError("hypotheses does not match", hyp, hyp1)

    def simp(self, at=None, unfold=False, path=None) -> "ProofState":
        """
        Use built in z3 simplifier. May be useful for boolean, arithmetic, lambda, and array simplifications.

        >>> x,y = smt.Ints("x y")
        >>> l = Lemma(x + y == y + x)
        >>> l.simp()
        [] ?|= True
        >>> l = Lemma(x == 3 + y + 7)
        >>> l.simp()
        [] ?|= x == 10 + y
        >>> l = Lemma(smt.Lambda([x], x + 1)[3] == y)
        >>> l.simp()
        [] ?|= 4 == y
        >>> l = Lemma(x == 1 + ((2 + smt.IntVal(4)) + 3))
        >>> l.simp(path=[1, 1,0])
        [] ?|= x == 1 + 6 + 3
        """
        goalctx = self.top_goal()
        if at is None:
            oldgoal = goalctx.goal
            if unfold:
                trace = []
                newgoal = kd.rewrite.simp(oldgoal, trace=trace)
                for l in trace:
                    self.add_lemma(l)
            else:
                newgoal = kd.utils.pathmap(smt.simplify, oldgoal, path)
                self.add_lemma(kd.kernel.prove(smt.Eq(oldgoal, newgoal)))
            # if newgoal.eq(oldgoal):
            #    raise ValueError(
            #        "Simplify failed. Goal is already simplified.", oldgoal
            #    )
            assert isinstance(newgoal, smt.BoolRef)
            self.replace_goal(goalctx._replace(goal=newgoal))
        else:
            oldctx = goalctx.ctx
            (at, old) = goalctx.ctx_find(at)
            new = kd.utils.pathmap(smt.simplify, old, path)
            assert isinstance(new, smt.BoolRef)
            if new.eq(old):
                raise ValueError("Simplify failed. Ctx is already simplified.")
            self.add_lemma(kd.kernel.prove(smt.Eq(old, new)))
            self.replace_goal(
                goalctx._replace(ctx=oldctx[:at] + [new] + oldctx[at + 1 :])
            )
        return self

    def boolsimp(self) -> "ProofState":
        """
        Simplify boolean expressions to true or false is possible. More for exploration that for leaving in a finished proof.

        >>> p,q,r = smt.Bools("p q r")
        >>> l = Lemma(smt.Implies(smt.And(p, smt.Not(q)), smt.And(q, p, r)))
        >>> l.intro()
        And(p, Not(q))
        >>> l.boolsimp()
        [And(p, Not(q)), p == True, And(q, p, r) == False, q == False] ?|= False
        >>> l = Lemma(smt.Implies(p, smt.If(smt.Not(p), p, q) == r))
        >>> l.intro()
        p
        >>> l.boolsimp()
        [p, p == True, Not(p) == False] ?|= If(False, True, q) == r
        """
        # perhaps I should just be using this
        # https://microsoft.github.io/z3guide/docs/strategies/summary#tactic-ctx-solver-simplify
        goalctx = self.top_goal()
        bools = [
            e
            for e in kd.utils.subterms(goalctx.goal)
            if isinstance(e, smt.BoolRef) and not isinstance(e, smt.QuantifierRef)
        ]
        trues = []
        falses = []
        ctx = smt.And(goalctx.ctx)
        for b in bools:
            try:
                kd.prove(smt.Implies(ctx, b), timeout=50)
                trues.append(b)
            except kd.kernel.LemmaError:
                try:
                    kd.prove(smt.Implies(ctx, smt.Not(b)))
                    falses.append(b)
                except kd.kernel.LemmaError:
                    pass
        if len(trues) == 0 and len(falses) == 0:
            raise ValueError("No boolean simplifications found")
        newctx = (
            goalctx.ctx
            + [smt.Eq(b, smt.BoolVal(True)) for b in trues]
            + [smt.Eq(b, smt.BoolVal(False)) for b in falses]
        )
        newgoal = smt.substitute(
            goalctx.goal,
            *zip(trues, [smt.BoolVal(True)] * len(trues)),
            *zip(falses, [smt.BoolVal(False)] * len(falses)),
        )
        self.replace_goal(goalctx._replace(ctx=newctx, goal=newgoal))
        return self

    def emt(self):
        """
        Use egraph based equality modulo theories to simplify the goal.
        >>> x, y, z, w = smt.Ints("x y z w")
        >>> l = Lemma(smt.Implies(x + y + 1 == z, x + y + 1 == w))
        >>> l.intro()
        x + y + 1 == z
        >>> l
        [x + y + 1 == z] ?|= x + y + 1 == w
        >>> l.emt()
        [x + y + 1 == z] ?|= z == w

        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        E = egraph.EGraph()
        E.solver.add(ctx)
        E.add_term(goal)
        for c in ctx:
            E.add_term(c)
        E.rebuild()
        newgoal = E.extract(goal)
        if newgoal.eq(goal):
            raise ValueError("EMT failed. Goal is already in simplest form.", goal)
        else:
            self.add_lemma(
                kd.kernel.prove(smt.Implies(smt.And(ctx), smt.Eq(goal, newgoal)))
            )
            self.replace_goal(goalctx._replace(goal=newgoal))
            return self

    def cases(self, t, *options, timeout=1000):
        """
        `cases` let's us consider an object by cases.
        We consider whether Bools are True or False
        We consider the different constructors for datatypes

        With multiple Boolean arguments, prove that they cover the current
        context, then open one branch per condition in argument order.
        Conditions may overlap. Failed coverage leaves the state unchanged.
        ``timeout`` bounds the coverage check in milliseconds.

        >>> n = smt.Int("n")
        >>> l = Lemma(smt.BoolVal(True))
        >>> _ = l.cases(n < 0, n == 0, n > 0)
        >>> l.auto()
        [n == 0] ?|= True
        >>> l.auto()
        [n > 0] ?|= True
        >>> _ = l.auto()

        >>> import kdrag.theories.nat as nat
        >>> x = smt.Const("x", nat.Nat)
        >>> l = Lemma(smt.BoolVal(True))
        >>> l.cases(x)
        [is(Z, x) == True] ?|= True
        >>> l.auto() # next case
        [is(S, x) == True] ?|= True
        """
        goalctx = self.top_goal()
        ctx = goalctx.ctx
        goal = goalctx.goal
        if options:
            conditions = (t, *options)
            if not all(isinstance(c, smt.BoolRef) for c in conditions):
                raise TypeError("Multiple cases require Boolean conditions")
            coverage = kd.prove(
                smt.Implies(smt.And(ctx), smt.Or(*conditions)), timeout=timeout
            )
            self.add_lemma(coverage)
            self.pop_goal()
            self.push_goals(
                *(
                    goalctx._replace(ctx=ctx + [condition], goal=goal)
                    for condition in reversed(conditions)
                )
            )
            return self.top_goal()
        if t.sort() == smt.BoolSort():
            self.pop_goal()
            self.push_goals(
                goalctx._replace(ctx=ctx + [t == smt.BoolVal(False)], goal=goal)
            )
            self.push_goals(
                goalctx._replace(ctx=ctx + [t == smt.BoolVal(True)], goal=goal)
            )
        elif isinstance(t, smt.DatatypeRef):
            self.pop_goal()
            dsort = t.sort()
            for i in reversed(range(dsort.num_constructors())):
                self.push_goals(
                    goalctx._replace(
                        ctx=ctx + [dsort.recognizer(i)(t) == smt.BoolVal(True)],
                        goal=goal,
                    )
                )
        else:
            raise ValueError("Cases failed. Not a bool or datatype")
        return self.top_goal()

    def autocases(self):
        """
        Find conditions inside if-then-else expression and case split on it, simplifying.

        >>> x = smt.Int("x")
        >>> l = Lemma(smt.If(x > 0, x, -x) >= 0)
        >>> l.autocases()
        [(x > 0) == True] ?|= x >= 0
        >>> l.auto()
        [(x > 0) == False] ?|= -x >= 0
        """
        # TODO add path parameter? path=None
        goalctx = self.top_goal()

        res = kd.utils.lift_ite(goalctx.goal)
        if res is None:
            raise Exception("No if-then-else found")
        else:
            cond, t, e = res
            assert (
                isinstance(cond, smt.BoolRef)
                and isinstance(t, smt.BoolRef)
                and isinstance(e, smt.BoolRef)
            )
            self.pop_goal()
            self.push_goals(
                goalctx._replace(
                    ctx=goalctx.ctx + [smt.Eq(cond, smt.BoolVal(False))], goal=e
                )
            )
            self.push_goals(
                goalctx._replace(
                    ctx=goalctx.ctx + [smt.Eq(cond, smt.BoolVal(True))], goal=t
                )
            )
            # Possibly add lemma about this refactoring?
            # We are kind of if lifting
            return self

    def auto(self, **kwargs) -> "ProofState":
        """
        `auto` discharges a goal using z3. It forwards all parameters to `kd.prove`
        """
        goalctx = self.top_goal()
        pf = kd.prove(goalctx.to_expr(), _goal=goalctx, **kwargs)
        self.add_lemma(pf)
        self.pop_goal()
        self.top_goal()  # TODO: This is clearing lemmacallbacks but why do I need to?
        return self

    def exfalso(self) -> "ProofState":
        """
        Prove False and use it to discharge the goal.

        >>> p = smt.Bool("p")
        >>> l = Lemma(p)
        >>> l.exfalso()
        [] ?|= False
        """
        self.replace_goal(self.top_goal()._replace(goal=smt.BoolVal(False)))
        return self

    def impossible(self, **kwargs) -> "ProofState":
        """
        Prove False to show that the current context is impossible.

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(smt.And(p, smt.Not(p)), q))
        >>> _ = l.intro()
        >>> l
        [And(p, Not(p))] ?|= q
        >>> _ = l.impossible().qed()
        """
        return self.exfalso().auto(**kwargs)

    def vampire(self, **kwargs) -> "ProofState":
        """
        Call vampire to see if the current goal is solvable.
        Currently a sanity check only.

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(p, p))
        >>> l.vampire()
        Nothing to do. Hooray!
        """
        return self.auto(solver=solvers.VampireSolver, **kwargs)

    def cvc5(self, by=[], admit=False):
        """
        Call cvc5 to see if the current goal is solvable.
        Currently a sanity check only.

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(p, p))
        >>> l.cvc5()
        cvc5 proved the goal
        [] ?|= Implies(p, p)
        """
        solver = solvers.CVC5Solver()
        solver.add(by)
        solver.add(smt.Not(self.top_goal().to_expr()))
        res = solver.check()
        if res == smt.sat:
            raise ValueError("cvc5 failed to prove the goal", self.top_goal())
        elif res == smt.unsat:
            print("cvc5 proved the goal")
            if admit:
                self.pop_goal()
                self.add_lemma(kd.kernel.prove(self.top_goal().to_expr(), admit=True))
            return self

    def symp(self) -> "sympy.Expr":
        """
        Use sympy to simplify the current goal.
        Does not mutate the goal. Returns the sympy expression.

        >>> x,y,z = smt.Reals("x y z")
        >>> l = Lemma(smt.ForAll([x,y], x**2 + 2*x*y + y**2 == (x + y)**2))
        >>> _ = l.fixes()
        >>> l.symp()
        True
        """
        import sympy

        import kdrag.solvers.sympy as kdsympy

        goalctx = self.top_goal()
        return sympy.simplify(
            kdsympy.sympify(
                goalctx.goal,
                locals={v.decl().name(): kdsympy.sympy_const(v) for v in goalctx.sig},
            )
        )

    def esolve(self) -> "dict[sympy.Expr, sympy.Expr]":
        """
        Solve an exists goal using sympy.
        Returns a dictionary mapping from variables to solutions.

        >>> x,y = smt.Reals("x y")
        >>> l = Lemma(smt.Exists([x], x + y**2 == 1))
        >>> l.esolve()
        {X!...: 1 - y**2}
        """
        import sympy

        import kdrag.solvers.sympy as kdsympy

        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        if not (isinstance(goal, smt.QuantifierRef) and goal.is_exists()):
            raise ValueError("solve tactic only works on exists goals", goal)
        vs, body = kd.utils.open_binder(goal)
        return sympy.solve(
            [
                kdsympy.sympify(
                    expr,
                    locals={
                        v.decl().name(): kdsympy.sympy_const(v)
                        for v in goalctx.sig + vs
                    },
                )
                for expr in ctx + [body]
            ],
            *[kdsympy.sympy_const(v) for v in vs],
        )

    def solve(self, *vs) -> "dict[sympy.Expr, sympy.Expr]":
        """
        Solve for variables using the context

        >>> x,y,z = smt.Reals("x y z")
        >>> l = Lemma(smt.Implies(smt.And(x + y == 10, y + z == 4), True))
        >>> _ = l.intro()
        >>> _ = l.split(at=0)
        >>> l.solve(x,z)
        {x: 10 - y, z: 4 - y}
        """
        import sympy

        import kdrag.solvers.sympy as kdsympy

        goalctx = self.top_goal()
        locals = {
            v.decl().name(): kdsympy.sympy_const(v) for v in goalctx.sig + list(vs)
        }
        return sympy.solve(
            [
                kdsympy.sympify(
                    expr,
                    locals=locals,
                )
                for expr in goalctx.ctx
            ],
            *[kdsympy.sympy_const(v) for v in vs],
        )

    def obtain(
        self, n: int | smt.BoolRef, **kwargs
    ) -> tuple[smt.ExprRef | list[smt.ExprRef], smt.BoolRef]:
        """
        Open an existential hypothesis and return the witnesses and property of witness.
        It's kind of like projecting apart a dependent pair in type theory.
        The formula given is replaced in the context with the one with the existential stripped
        `[exists x, p(x)] ?|= goal` becomes `p(x) ?|= goal`

        >>> x,y = smt.Ints("x y")
        >>> l = Lemma(smt.Implies(smt.Exists([x], x * x == y), y >= 0))
        >>> l.intro()
        Exists(x, x*x == y)
        >>> l
        [Exists(x, x*x == y)] ?|= y >= 0
        >>> _x, fact = l.obtain(0)
        >>> fact.eq(_x * _x == y)
        True
        >>> l
        [...] ; [...*... == y] ?|= y >= 0
        >>> l = Lemma(smt.Implies(smt.Exists([x], x * x == y), y >= 0))
        >>> _ = l.intro()
        >>> _x, _ = l.obtain(smt.Exists([x], x * x == y))

        With keyword arguments (e.g. ``by=[]``), first prove the existential,
        as ``have`` does, then open it. Without them, it must be in the context.

        >>> l = Lemma(smt.Implies(y > 0, smt.Exists([x], x > y)))
        >>> _ = l.intro()
        >>> _x, fact = l.obtain(smt.Exists([x], x == y + 1), by=[])
        >>> fact.eq(_x == y + 1)
        True
        """
        if kwargs:
            if not isinstance(n, smt.BoolRef):
                raise ValueError("obtain with by= needs a formula to prove", n)
            self.have(n, **kwargs)
            n = -1
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        n, formula = goalctx.ctx_find(n)
        if isinstance(formula, smt.QuantifierRef) and formula.is_exists():
            self.pop_goal()
            fs, obtain_lemma = kd.kernel.obtain(formula)
            self.add_lemma(obtain_lemma)
            fact = obtain_lemma.thm.arg(1)
            assert isinstance(fact, smt.BoolRef)
            self.push_goals(
                goalctx._replace(
                    sig=goalctx.sig + fs,
                    ctx=ctx[:n] + [fact] + ctx[n + 1 :],
                    goal=goal,
                )
            )
            return (fs[0] if len(fs) == 1 else fs), fact
        else:
            exists_f = {
                n: formula
                for n, formula in enumerate(ctx)
                if isinstance(formula, smt.QuantifierRef) and formula.is_exists()
            }
            raise ValueError(
                "obtain failed. Not an exists", formula, "Available exists:", exists_f
            )

    def specialize(
        self, n: int | smt.BoolRef | kd.kernel.Proof, *ts, keep=False
    ) -> smt.BoolRef:
        """Apply terms and premise evidence to a hypothesis or proof.

        Terms instantiate universal quantifiers. At an implication, supply a
        Proof of the premise or a BoolRef that occurs exactly in the context.
        A BoolRef used as a quantified Boolean term need not be in the context.

        Context hypotheses are replaced unless ``keep=True``. A Proof target
        adds its specialized result. The result is returned as a formula.

        >>> x,y = smt.Ints("x y")
        >>> l = Lemma(smt.Implies(smt.ForAll([x],x == y), True))
        >>> hyp = l.intro()
        >>> l.specialize(hyp, smt.IntVal(42))
        42 == y
        >>> l
        [42 == y] ?|= True

        >>> rule = smt.ForAll([x], smt.Implies(x > 0, x >= 0))
        >>> l = Lemma(smt.Implies(rule, smt.Implies(y > 0, y >= 0)))
        >>> hyp = l.intro()
        >>> positive = l.intro()
        >>> l.specialize(hyp, y, positive)
        y >= 0
        >>> l
        [y >= 0, y > 0] ?|= y >= 0
        """
        if not ts:
            raise ValueError("Specialize requires at least one argument")
        goalctx = self.top_goal()
        if isinstance(n, kd.Proof):
            index, thm = None, n.thm
            lemmas = [n]
        else:
            index, thm = goalctx.ctx_find(n)
            lemmas = []
        pos = 0
        while pos < len(ts):
            if isinstance(thm, smt.QuantifierRef) and thm.is_forall():
                count = thm.num_vars()
                args = ts[pos : pos + count]
                if len(args) != count:
                    raise ValueError(
                        "Specialize requires a term for each quantified variable"
                    )
                if any(isinstance(arg, kd.Proof) for arg in args):
                    raise TypeError(
                        "Expected terms for quantified variables, not Proofs"
                    )
                terms = [thm.var_sort(i).cast(arg) for i, arg in enumerate(args)]
                lemma = kd.kernel.specialize(terms, thm)
                lemmas.append(lemma)
                thm = lemma.thm.arg(1)
                pos += count
            elif smt.is_implies(thm):
                arg = ts[pos]
                if isinstance(arg, kd.Proof):
                    premise = arg.thm
                    lemmas.append(arg)
                elif isinstance(arg, smt.BoolRef):
                    _, premise = goalctx.ctx_find(arg)
                else:
                    raise TypeError(
                        "Implication arguments must be Proofs or context formulas"
                    )
                if not thm.arg(0).eq(premise):
                    raise ValueError(
                        "Argument does not match implication premise", premise, thm
                    )
                lemma = kd.kernel.instan([premise, thm.arg(1)], _modus_ponens())
                lemmas.append(lemma)
                thm = thm.arg(1)
                pos += 1
            else:
                raise ValueError("Specialize expected a forall or implication", thm)
        # Commit only after all arguments pass their checks.
        for lemma in lemmas:
            self.add_lemma(lemma)
        if keep or index is None:
            ctx = goalctx.ctx + [thm]
        else:
            ctx = goalctx.ctx[:index] + [thm] + goalctx.ctx[index + 1 :]
        self.replace_goal(goalctx._replace(ctx=ctx))
        return thm

    def ext(self, at=None):
        """
        Apply extensionality to a goal

        >>> x = smt.Int("x")
        >>> l = Lemma(smt.Lambda([x], smt.IntVal(1)) == smt.K(smt.IntSort(), smt.IntVal(1)))
        >>> _ = l.ext()
        """
        goalctx = self.top_goal()
        if at is None:
            target = goalctx.goal
        else:
            target = goalctx.ctx[at]
        if smt.is_eq(target):
            lhs = target.arg(0)
            if smt.is_func(lhs):
                self.rw(kd.kernel.ext(smt.domains(lhs), smt.codomain(lhs)), at=at)
                # A lambda side applied to the new variables is a redex; reduce it
                goalctx = self.top_goal()
                e = goalctx.goal if at is None else goalctx.ctx[at]
                if kd.rewrite.has_beta_redex(e):
                    self.beta(at=at)
                return self
            else:
                raise ValueError("Ext failed. Target is not an array equality", target)
        else:
            raise ValueError("Ext failed. Target is not an equality", target)

    def andE(self, n: int | smt.BoolRef) -> list[smt.BoolRef]:
        """
        Eliminate an `And` in the context.

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(smt.And(p, q), p))
        >>> _ = l.intro()
        >>> p,q = l.andE(0)
        >>> l
        [p, q] ?|= p
        """
        goalctx = self.top_goal()
        (at, formula) = goalctx.ctx_find(n)
        if smt.is_and(formula):
            children = formula.children()
            self.replace_goal(
                goalctx._replace(
                    ctx=goalctx.ctx[:at] + children + goalctx.ctx[at + 1 :]
                )
            )
            return children
        else:
            raise ValueError("andE failed. Not an and", formula)

    def split(self, at=None) -> "ProofState":
        """
        `split` breaks apart an `And` or bi-implication `==` goal.
        The optional keyword at allows you to break apart an And or Or in the context

        >>> p = smt.Bool("p")
        >>> l = Lemma(smt.And(True,p))
        >>> l.split()
        [] ?|= True
        >>> l.auto() # next goal
        [] ?|= p
        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        if at is None:
            if smt.is_and(goal):
                self.pop_goal()
                children = goal.children()
                self.push_lemmas()

                def cb():
                    subproofs = [
                        self.get_lemma(smt.Implies(smt.And(ctx), g)) for g in children
                    ]
                    self.pop_lemmas()
                    self.add_lemma(kd.kernel.andI(subproofs))

                self.push_goals(LemmaCallback(cb, annot=("split", goal)))
                self.push_goals(
                    *[goalctx._replace(ctx=ctx, goal=c) for c in reversed(children)]
                )
            elif smt.is_eq(goal):
                self.pop_goal()
                self.push_lemmas()
                left, right = goal.children()
                forward = smt.Implies(left, right)
                backward = smt.Implies(right, left)
                context = smt.And(ctx)

                def cb():
                    pf_forward = self.get_lemma(smt.Implies(context, forward))
                    pf_backward = self.get_lemma(smt.Implies(context, backward))
                    self.pop_lemmas()
                    rule = kd.kernel.instan([context, left, right], _iff_intro())
                    combined = kd.kernel.modus(
                        kd.kernel.modus(rule, pf_forward), pf_backward
                    )
                    self.add_lemma(combined)
                    if not ctx:
                        self.add_lemma(
                            kd.kernel.modus(combined, kd.kernel.prove(context))
                        )

                self.push_goals(LemmaCallback(cb, annot=("split", goal)))
                self.push_goals(goalctx._replace(ctx=ctx, goal=backward))
                self.push_goals(goalctx._replace(ctx=ctx, goal=forward))
            elif smt.is_distinct(goal):
                self.pop_goal()
                for i in range(goal.num_args()):
                    for j in range(i):
                        self.push_goals(
                            goalctx._replace(
                                ctx=ctx + [smt.Eq(goal.arg(j), goal.arg(i))],
                                goal=smt.BoolVal(False),
                            )
                        )
            else:
                raise ValueError("Unexpected case in goal for split tactic", goal)
            return self
        else:
            (at, hyp) = goalctx.ctx_find(at)
            if smt.is_or(hyp):
                # Make N new goals for each disjunct
                self.pop_goal()
                for c in hyp.children():
                    self.push_goals(
                        goalctx._replace(ctx=ctx[:at] + [c] + ctx[at + 1 :], goal=goal)
                    )
                return self
            elif smt.is_and(hyp):  # TODO: phase this out in favor of andE.
                self.pop_goal()
                self.push_goals(
                    goalctx._replace(
                        ctx=ctx[:at] + ctx[at].children() + ctx[at + 1 :], goal=goal
                    )
                )
                return self
            else:
                raise ValueError("Split failed on", ctx[at], "in context", ctx)

    def left(self, n=0):
        """
        Select the left case of an `Or` goal.
        Since we're working classically, the other cases are negated and added to the context.

        >>> p,q,r = smt.Bools("p q r")
        >>> l = Lemma(smt.Or(p,q))
        >>> l.left()
        [Not(q)] ?|= p
        >>> l = Lemma(smt.Or(p,q,r))
        >>> l.left(1)
        [Not(p), Not(r)] ?|= q
        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        if smt.is_or(goal):
            children = goal.children()
            newgoal = children.pop(n)
            self.replace_goal(
                goalctx._replace(ctx=ctx + list(map(smt.Not, children)), goal=newgoal)
            )
            return self.top_goal()
        else:
            raise ValueError("Left failed. Not an or", goal)

    def right(self):
        """
        Select the right case of an `Or` goal.
        Since we're working classically, the other cases are negated and added to the context.

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Or(p,q))
        >>> l.right()
        [Not(p)] ?|= q
        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        if smt.is_or(goal):
            children = goal.children()
            self.replace_goal(
                goalctx._replace(
                    ctx=ctx + list(map(smt.Not, children[:-1])), goal=children[-1]
                )
            )
            return self.top_goal()
        else:
            raise ValueError("Right failed. Not an or", goal)

    def exists(self, *ts) -> "ProofState":
        """
        Give terms `ts` to satisfy an exists goal
        `?|= exists x, p(x)` becomes `?|= p(ts)`

        >>> x,y = smt.Ints("x y")
        >>> Lemma(smt.Exists([x], x == y)).exists(y)
        [] ?|= y == y
        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        assert isinstance(goal, smt.QuantifierRef) and goal.is_exists()
        # ts = []
        lemma = kd.kernel.forget(ts, goal)
        self.add_lemma(lemma)
        self.replace_goal(goalctx._replace(ctx=ctx, goal=lemma.thm.arg(0)))
        return self

    def rw(
        self,
        rule: kd.kernel.Proof | int | smt.BoolRef,
        at=None,
        rev=False,
        beta=True,
        **kwargs,
    ) -> "ProofState":
        """
        Rewrite the goal, or the hypothesis `at`, with the equation `rule`: a proof or a
        hypothesis, possibly universally quantified and with premises. `rev` rewrites right to left.

        The first match is searched left to right, outside in, also under binders. Other
        occurrences of the matched term are rewritten too. The rule's premises become a new
        goal, as in `have`, so keyword arguments like `by=[]` prove them right away. Under
        binders they are quantified over the bound variables and may assume the `If`
        conditions and `Implies` premises around the match.
        With `beta`, beta normalize the rewritten formula afterward, as `unfold` does.

        >>> x = smt.Real("x")
        >>> pf = kd.prove(smt.ForAll([x], smt.Implies(x >= 0, smt.Sqrt(x) ** 2 == x)))
        >>> l = Lemma(smt.Implies(x >= 0, smt.Sqrt(x + 2)**2 == x + 2))
        >>> l.intro()
        x >= 0
        >>> l
        [x >= 0] ?|= ((x + 2)**(1/2))**2 == x + 2
        >>> l.rw(pf,by=[])
        [x >= 0, x + 2 >= 0] ?|= x + 2 == x + 2
        >>> f = smt.Function("f", smt.ArraySort(smt.RealSort(), smt.RealSort()), smt.BoolSort())
        >>> l = Lemma(f(smt.Lambda([x], smt.If(x > 1, smt.Sqrt(x) ** 2, 0))))
        >>> l.rw(pf)
        [] ?|= ForAll(x, Implies(x > 1, x >= 0))
        >>> _ = l.auto()
        >>> l
        [ForAll(x, Implies(x > 1, x >= 0))] ?|= f(Lambda(x, If(x > 1, x, 0)))
        """
        goalctx = self.top_goal()
        ctx = goalctx.ctx
        if at is None:
            target = goalctx.goal
        else:
            at, target = goalctx.ctx_find(at)
        if isinstance(rule, (int, smt.BoolRef)):
            _, rulethm = goalctx.ctx_find(rule)
        elif kd.kernel.is_proof(rule):
            rulethm = rule.thm
        else:
            raise ValueError(
                "Rewrite tactic failed. Not a proof or context index", rule
            )
        r = kd.rewrite.rule_of_expr(rulethm)
        if not smt.is_eq(r.conc):
            raise ValueError(f"Rewrite tactic failed. Not an equality {rulethm}")
        lhs, rhs = r.conc.children()
        if rev:
            lhs, rhs = rhs, lhs
        unbound = [v for v in r.vs if kd.utils.free_in([v], lhs)]
        if unbound:
            raise ValueError(
                f"Rewrite tactic failed. Matching {lhs} does not determine {unbound}; "
                f"instantiate them first, e.g. rule(...)"
            )
        redex = kd.rewrite.rewrite_first(target, r.vs, lhs, rhs)
        if redex is None:
            raise ValueError(
                f"Rewrite tactic failed to apply lemma {rulethm} to target {target}"
            )
        old, new, subst, bound, guards = redex
        lhs1 = smt.substitute(lhs, *subst.items())
        if not old.eq(lhs1) and not bound:
            # Only for alpha equivalence: pmatch ignores binder names, so `old` can be
            # the rule's instance with other names, e.g. `Image(f, E)` built twice. Rename
            # to the rule's instance so later steps are syntactic. Drop once z3's
            # `ignore_binder_names` (z3 PR #11916) is in the z3 kdrag requires.
            target, alpha = kd.kernel.subst(
                target, [kd.kernel.prove(smt.Eq(old, lhs1))]
            )
            self.add_lemma(alpha)
            old = lhs1
        cond = None
        if not smt.is_true(r.hyp):
            # Under binders, the premises must hold for all bound values the guards allow
            cond = smt.substitute(r.hyp, *subst.items())
            if guards:
                cond = smt.Implies(
                    guards[0] if len(guards) == 1 else smt.And(guards), cond
                )
            xs = [b for b in bound if not kd.utils.free_in([b], cond)]
            if xs:
                cond = _forall_named(xs, cond)
        # The step assumes the rule if it is a hypothesis, and the rule's premise.
        # A proved rule is instead given to the solver, instantiated off binders.
        if isinstance(rule, kd.kernel.Proof):
            hyps = [cond] if cond is not None else []
            by = [rule(*[subst[v] for v in r.vs]) if not bound else rule]
        else:
            hyps = [rulethm] + ([cond] if cond is not None else [])
            by = []
        assert isinstance(target, smt.BoolRef)
        rewritten, step = _rw_step(target, old, new, hyps, by)
        assert isinstance(rewritten, smt.BoolRef)
        self.pop_goal()
        self.add_lemma(step)
        if at is None:
            self.push_goals(goalctx._replace(goal=rewritten))
        else:
            self.push_goals(
                goalctx._replace(ctx=ctx[:at] + [rewritten] + ctx[at + 1 :])
            )
        # Rewriting with a rule about a lambda-valued argument, like
        # `x ∈ sep(A, P) == (x ∈ A ∧ P[x])`, leaves `(λy. ...)[x]` behind.
        if beta and kd.rewrite.has_beta_redex(rewritten):
            self.beta(at=at)
        if cond is not None:
            self.have(cond, **kwargs)
        return self

    def symm(self):
        """
        Swap left and right hand side of equational goal

        >>> x,y = smt.Ints("x y")
        >>> Lemma(x == y).symm()
        [] ?|= y == x
        """
        ctxgoal = self.top_goal()
        if smt.is_eq(ctxgoal.goal):
            self.replace_goal(
                ctxgoal._replace(goal=smt.Eq(ctxgoal.goal.arg(1), ctxgoal.goal.arg(0)))
            )
            return self.top_goal()
        else:
            raise ValueError("Symm tactic failed. Not an equality", ctxgoal.goal)

    def eq(self, rhs: smt.ExprRef, **kwargs):
        """replace rhs in equational goal"""
        # TODO: consider allow `by` keyword to reference context`
        ctxgoal = self.top_goal()
        if smt.is_eq(ctxgoal.goal):
            self.add_lemma(
                kd.kernel.prove(
                    smt.Implies(smt.And(ctxgoal.ctx), ctxgoal.goal.arg(1) == rhs),
                    **kwargs,
                )
            )
            self.replace_goal(ctxgoal._replace(goal=smt.Eq(ctxgoal.goal.arg(0), rhs)))
            return self.top_goal()
        else:
            raise ValueError("Eq tactic failed. Not an equality", ctxgoal.goal)

    def newgoal(self, newgoal: smt.BoolRef, **kwargs):
        """
        Try to show newgoal is sufficient to prove current goal
        """
        goalctx = self.top_goal()
        self.add_lemma(
            kd.prove(
                smt.Implies(smt.And(goalctx.ctx + [newgoal]), goalctx.goal), **kwargs
            )
        )
        self.replace_goal(goalctx._replace(goal=newgoal))
        return self.top_goal()

    def beta(self, at=None):
        """
        Perform beta reduction on goal or context

        >>> x = smt.Int("x")
        >>> l = Lemma(smt.Lambda([x], x + 1)[3] == 4)
        >>> l.beta()
        [] ?|= 3 + 1 == 4
        >>> l = Lemma(smt.Implies(smt.Lambda([x], x + 1)[3] == 5, True))
        >>> l.intro()
        Lambda(x, x + 1)[3] == 5
        >>> l
        [Lambda(x, x + 1)[3] == 5] ?|= True
        >>> l.beta(at=0)
        [3 + 1 == 5] ?|= True
        """
        goalctx = self.top_goal()
        if at is None:
            oldgoal = goalctx.goal
            newgoal = kd.rewrite.beta(oldgoal)
            assert isinstance(
                newgoal, smt.BoolRef
            ), "Beta reduction should not change the type of the formula"
            if newgoal.eq(oldgoal):
                raise ValueError(
                    "Beta tactic failed. Goal is already beta reduced.", oldgoal
                )
            self.add_lemma(kd.kernel.prove(smt.Eq(oldgoal, newgoal)))
            self.replace_goal(goalctx._replace(goal=newgoal))
        else:
            oldctx = goalctx.ctx
            at, old = goalctx.ctx_find(at)
            new = kd.rewrite.beta(old)
            assert isinstance(
                new, smt.BoolRef
            ), "Beta reduction should not change the type of the formula"
            if new.eq(old):
                raise ValueError(
                    "Beta tactic failed. Ctx is already beta reduced.", old
                )
            self.add_lemma(kd.kernel.prove(smt.Eq(old, new)))
            self.replace_goal(
                goalctx._replace(ctx=oldctx[:at] + [new] + oldctx[at + 1 :])
            )
        return self.top_goal()

    def unfold(
        self, *decls: smt.FuncDeclRef | smt.ExprRef, at=None, keep=False, beta=True
    ) -> "ProofState":
        """
        Unfold all definitions once. If declarations are given, only those are unfolded.
        With `beta`, beta normalize afterward, so lambda-valued definitions don't leave
        `(λx. ...)[t]` behind.

        >>> import kdrag.theories.nat as nat
        >>> l = Lemma(nat.Z + nat.Z == nat.Z)
        >>> l
        [] ?|= Nat.add(Z, Z) == Z
        >>> l.unfold(nat.double) # does not unfold add
        [] ?|= Nat.add(Z, Z) == Z
        >>> l.unfold()
        [] ?|= If(is(Z, Z), Z, S(Nat.add(pred(Z), Z))) == Z
        """
        if not all(isinstance(d, smt.FuncDeclRef) or smt.is_const(d) for d in decls):
            raise ValueError(
                "Unfold tactic only accepts function declarations or defined constants",
                decls,
            )
        goalctx = self.top_goal()
        decls1 = (
            None
            if len(decls) == 0
            else [d if isinstance(d, smt.FuncDeclRef) else d.decl() for d in decls]
        )
        if at is None:
            e = goalctx.goal
            trace = []
            e2 = kd.rewrite.unfold(e, decls=decls1, trace=trace)
            assert isinstance(
                e2, smt.BoolRef
            ), "Unfolding should not change the type of the formula"
            for lem in trace:
                self.add_lemma(lem)
            self.pop_goal()
            if keep:
                self.push_goals(
                    goalctx._replace(
                        goal=e2, ctx=goalctx.ctx + [pf.thm for pf in trace]
                    )
                )
            else:
                self.push_goals(goalctx._replace(goal=e2))
        else:
            at, e = goalctx.ctx_find(at)
            trace = []
            e2 = kd.rewrite.unfold(e, decls=decls1, trace=trace)
            assert isinstance(
                e2, smt.BoolRef
            ), "Unfolding should not change the type of the formula"
            for lem in trace:
                self.add_lemma(lem)
            # self.add_lemma(kd.prove(e == e2, by=trace))
            self.pop_goal()
            self.push_goals(
                goalctx._replace(ctx=goalctx.ctx[:at] + [e2] + goalctx.ctx[at + 1 :])
            )
        if beta and kd.rewrite.has_beta_redex(e2):
            self.beta(at=at)
        return self

    def apply(self, pf: kd.kernel.Proof | int):
        """
        `apply` matches the conclusion of a proven clause

        >>> x,y = smt.Ints("x y")
        >>> l = kd.Lemma(smt.Implies(smt.Implies(x == 7, y == 3), y == 3))
        >>> l.intro()
        Implies(x == 7, y == 3)
        >>> l
        [Implies(x == 7, y == 3)] ?|= y == 3
        >>> l.apply(0)
        [Implies(x == 7, y == 3)] ?|= x == 7

        >>> mylemma = kd.prove(kd.QForAll([x], x > 1, x > 0))
        >>> kd.Lemma(x > 0).apply(mylemma)
        [] ?|= x > 1

        >>> p,q = smt.Bools("p q")
        >>> l = kd.Lemma(smt.Implies(smt.Not(p), q))
        >>> l.intro()
        Not(p)
        >>> l
        [Not(p)] ?|= q
        >>> l.apply(0)
        [Not(q)] ?|= p
        """
        goalctx = self.top_goal()
        ctx, goal = goalctx.ctx, goalctx.goal
        if isinstance(pf, int):
            thm = ctx[pf]
            if smt.is_not(thm):
                # Not(p) is spiritually a `p -> False`
                self.pop_goal()
                newctx = ctx.copy()
                newctx.pop(pf)
                newctx.append(smt.Not(goal))
                self.push_goals(goalctx._replace(ctx=newctx, goal=thm.arg(0)))
                return self.top_goal()
        elif isinstance(pf, kd.Proof):
            thm = pf.thm
        else:
            raise ValueError("Apply tactic failed. Not a proof or context index", thm)
        rule = kd.rewrite.rule_of_expr(thm)
        substgoal = kd.rewrite.backward_rule(rule, goal)
        if substgoal is None:
            raise ValueError(
                f"Apply tactic failed to apply lemma {thm} to goal {goal} "
            )
        else:
            subst, newgoal = substgoal
            if isinstance(pf, kd.Proof) and len(rule.vs) > 0:
                pf1 = kd.kernel.instan([subst[v] for v in rule.vs], pf)
                self.add_lemma(pf1)
            elif isinstance(pf, kd.Proof) and len(rule.vs) == 0:
                self.add_lemma(pf)
            elif isinstance(pf, int) and len(rule.vs) > 0:
                pf1 = kd.kernel.specialize([subst[v] for v in rule.vs], ctx[pf])
                self.add_lemma(pf1)
            self.replace_goal(goalctx._replace(ctx=ctx, goal=newgoal))
            return self.top_goal()

    def induct(
        self,
        x: smt.ExprRef,
        using: Optional[
            Callable[
                [smt.ExprRef, Callable[[smt.ExprRef, smt.BoolRef], smt.BoolRef]],
                kd.kernel.Proof,
            ]
        ] = None,
    ):
        """
        Apply an induction lemma instantiated on x.
        """
        goal = self.top_goal().goal
        if using is None:
            indlem = x.induct(smt.Lambda([x], goal))
        else:
            indlem = using(x, smt.Lambda([x], goal))
        self.add_lemma(indlem)
        self.apply(indlem)
        if smt.is_and(self.top_goal().goal):
            # self.split()
            goalctx = self.pop_goal()
            self.push_goals(
                *[goalctx._replace(goal=c) for c in reversed(goalctx.goal.children())]
            )
        return self.top_goal()

    def contra(self) -> smt.BoolRef:
        """Prove by contradiction and return the negated goal as a hypothesis.

        >>> p = smt.Bool("p")
        >>> l = Lemma(p)
        >>> l.contra()
        Not(p)
        >>> l
        [Not(p)] ?|= False
        """
        goalctx = self.pop_goal()
        negated = smt.Not(goalctx.goal)
        self.push_goals(
            goalctx._replace(ctx=goalctx.ctx + [negated], goal=smt.BoolVal(False))
        )
        return negated

    def clear(self, n: int | smt.BoolRef):
        """
        Remove a hypothesis from the context

        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(p, q))
        >>> h = l.intro()
        >>> l
        [p] ?|= q
        >>> l.clear(h)
        [] ?|= q
        """
        ctxgoal = self.pop_goal()
        ctx = ctxgoal.ctx.copy()
        n, _ = ctxgoal.ctx_find(n)
        ctx.pop(n)
        self.push_goals(ctxgoal._replace(ctx=ctx))
        return self.top_goal()

    def generalize(self, *vs: smt.ExprRef):
        """
        Put variables forall quantified back on goal. Useful for strengthening induction hypotheses.
        """
        goalctx = self.top_goal()
        self.pop_goal()
        self.add_lemma(kd.kernel.specialize(vs, smt.ForAll(vs, goalctx.goal)))
        self.push_goals(goalctx._replace(goal=smt.ForAll(vs, goalctx.goal)))
        return self.top_goal()

    def revert(self, n: int):
        """
        Move a hypothesis back onto the goal as an implication.
        >>> p,q = smt.Bools("p q")
        >>> l = Lemma(smt.Implies(p, q))
        >>> l.intro()
        p
        >>> l
        [p] ?|= q
        >>> l.revert(0)
        [] ?|= Implies(p, q)
        """
        goalctx = self.top_goal()
        ctx = goalctx.ctx.copy()
        hyp = ctx.pop(n)
        self.pop_goal()
        self.push_goals(goalctx._replace(ctx=ctx, goal=smt.Implies(hyp, goalctx.goal)))
        return self.top_goal()

    def model(self, *exprs) -> dict[smt.ExprRef, smt.ExprRef]:
        l = self.top_goal()
        s = smt.Solver()
        s.add(l.ctx)
        s.add(smt.Not(l.goal))
        if s.check() == smt.sat:
            m = s.model()
            return {e: m.eval(e) for e in exprs}
        else:
            raise ValueError("Goal is not satisfiable, cannot produce model")

    def __enter__(self) -> "ProofState":
        """Focus the current goal with a fresh lemma table."""
        goal = self.top_goal()
        if self.is_done():
            raise ValueError("Cannot focus a proof with no open goals")
        self._scopes.append(_ProofScope(goal))
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        """Restore the surrounding proof and export the completed goal's proof."""
        try:
            if exc_type is not None:
                return
            goal = self.top_goal()
            if not self.is_done():
                raise _UnfinishedFocus(goal)
            proof = self._scopes[-1].build_proof()
        finally:
            self._scopes.pop()
        self.exact(proof)

    def show(self, thm: smt.BoolRef, **kwargs) -> "ProofState":
        """
        Documents the current goal and discharge it if by keyword is used

        >>> x = smt.Int("x")
        >>> l = Lemma(smt.Implies(x > 0, smt.And(x > -2, x > -1)))
        >>> l.intro()
        x > 0
        >>> l
        [x > 0] ?|= And(x > -2, x > -1)
        >>> l.split()
        [x > 0] ?|= x > -2
        >>> with l.show(x > -2):
        ...     _ = l.auto()
        >>> l
        [x > 0] ?|= x > -1
        >>> l.show(x > -1, by=[])
        Nothing to do. Hooray!
        >>> l.qed()
        |= Implies(x > 0, And(x > -2, x > -1))
        """
        # TODO: maybe search through goal stack?
        goal = self.top_goal().goal
        if not thm.eq(goal):
            raise ValueError("Goal does not match", thm, goal)
        if len(kwargs) != 0:
            self.auto(**kwargs)
        return self

    def exact(self, pf: kd.kernel.Proof):
        """
        Check the goal and its context, inferring universal arguments.

        >>> p = smt.Bool("p")
        >>> l = Lemma(smt.Implies(p, p))
        >>> l.exact(kd.prove(smt.BoolVal(True)))
        Traceback (most recent call last):
            ...
        ValueError: ('Exact theorem mismatch. Expected:', Implies(p, p), 'Given:', True)
        >>> l.exact(kd.prove(smt.Implies(p, p)))
        Nothing to do!
        """
        pf = exact(self.top_goal().to_expr(), pf)
        self.add_lemma(pf)
        self.pop_goal()
        return self.top_goal()

    def assumption(self) -> Goal:
        """
        Exact match of goal in the context
        """
        goalctx = self.pop_goal()
        goal, ctx = goalctx.goal, goalctx.ctx
        if any([goal.eq(h) for h in ctx]):
            return self.top_goal()
        else:
            raise ValueError("Assumption tactic failed", goal, ctx)

    def have(self, conc0: smt.BoolRef | str, **kwargs) -> smt.BoolRef:
        """
        Add a formula to the context and return it for later tactics.

        With keyword arguments (e.g. ``by=[]``), prove it immediately using
        ``auto``. Otherwise leave its proof as the next goal. The return value
        is a formula, not a proof; it is also parsed when given a string.

        >>> x = smt.Int("x")
        >>> l = Lemma(smt.Implies(x > 0, x > -2))
        >>> l.intro()
        x > 0
        >>> l
        [x > 0] ?|= x > -2
        >>> h = l.have(x > -1, by=[])
        >>> h
        x > -1
        >>> l
        [x > 0, x > -1] ?|= x > -2
        >>> l.have(x > 42)
        x > 42
        >>> l
        [x > 0, x > -1] ?|= x > 42
        >>> l.have("x > 42")
        x > 42
        >>> l
        [x > 0, x > -1] ?|= x > 42
        """
        if isinstance(conc0, str):
            l, g = kd.utils.calling_globals_locals()
            conc = microlean.parse(conc0, g)
        else:
            conc = conc0
        assert isinstance(conc, smt.BoolRef)
        goalctx = self.pop_goal()
        self.push_goals(goalctx._replace(ctx=goalctx.ctx + [conc]))
        newgoal = goalctx._replace(goal=conc)
        self.push_goals(newgoal)
        if len(kwargs) != 0:
            self.auto(**kwargs)
            # self.add_lemma(
            #    kd.kernel.prove(smt.Implies(smt.And(goalctx.ctx), conc), **kwargs)
            # )
        return conc

    def case(self, thm: smt.BoolRef) -> "ProofState":
        """Label the current case with a formula already in the context.

        The label must have the same AST ID as a hypothesis. This does not
        invoke the solver or add a hypothesis.

        >>> p = smt.Bool("p")
        >>> l = Lemma(smt.Or(p, smt.Not(p)))
        >>> _ = l.cases(p)
        >>> l.case(p == smt.BoolVal(True))
        [p == True] ?|= Or(p, Not(p))
        >>> _ = l.auto()
        >>> l.case(p == smt.BoolVal(False))
        [p == False] ?|= Or(p, Not(p))
        """
        ctx = self.ctx
        label_id = thm.get_id()
        if not any(hyp.get_id() == label_id for hyp in ctx):
            raise ValueError("Case label is not exactly a hypothesis", thm, ctx)
        return self

    def admit(self) -> Goal:
        """
        admit the current goal without proof. Don't feel bad about keeping yourself moving, but be aware that you're not done.

        >>> l = Lemma(smt.BoolVal(False)) # a false goal
        >>> _ = l.admit()
        Admitting lemma False
        >>> l.qed()
        |= False
        """
        goalctx = self.pop_goal()
        self.add_lemma(kd.kernel.prove(goalctx.goal, admit=True))
        return self.top_goal()

    def repeat(self, f: Callable[[], Goal]) -> Goal:
        """
        >>> p = smt.Bool("p")
        >>> l = Lemma(smt.Implies(p, smt.Implies(p, p)))
        >>> l.intro()
        p
        >>> l
        [p] ?|= Implies(p, p)
        >>> l = Lemma(smt.Implies(p, smt.Implies(p, p)))
        >>> l.repeat(lambda: l.intro())
        p
        >>> l
        [p, p] ?|= p

        """
        g = f()
        while True:
            try:
                g = f()
            except Exception as _:
                return g

    def suggest(self) -> None:
        """
        Print the goal and library lemmas likely to help prove it. See `utils.suggest`.
        """
        goal = self.top_goal()
        print(pretty_goal(goal), "", kd.utils.suggest(goal.to_expr()), sep="\n")

    # TODO
    # def llm():
    # def calc

    def is_done(self) -> bool:
        """Whether no goals or reconstruction callbacks remain."""
        return len(self._scopes[-1].goals) == 0

    def push_goals(self, *goals: Goal | LemmaCallback):
        """Push goals onto the stack. The last one becomes the current goal."""
        self._scopes[-1].goals.extend(goals)

    def replace_goal(self, goal: Goal):
        """Replace the current goal."""
        self._scopes[-1].goals[-1] = goal

    def pop_goal(self) -> Goal:
        goal = self.top_goal()  # to clear possible LemmaCallback
        self._scopes[-1].goals.pop()
        return goal

    def top_goal(self) -> Goal:
        goals = self._scopes[-1].goals
        while len(goals) > 0 and isinstance(goals[-1], LemmaCallback):
            lc = goals.pop()
            assert isinstance(lc, LemmaCallback)  # for type checker
            try:
                lc.cb()
            except Exception as e:
                raise ValueError("LemmaCallback failed", lc.annot) from e
        if len(goals) == 0:
            return Goal.empty()  # kind of hacky
        res = goals[-1]
        assert isinstance(res, Goal)
        return res

    def __repr__(self):
        if self.is_done():
            return "Nothing to do. Hooray!"
        return repr(self.top_goal())

    def qed(self, **kwargs) -> kd.kernel.Proof:
        """
        return the actual final `Proof` of the lemma that was defined at the beginning.
        """
        scope = self._scopes[-1]
        for lam_cb in reversed(scope.goals):
            if isinstance(lam_cb, LemmaCallback):
                try:
                    lam_cb.cb()
                except Exception as e:
                    raise ValueError("LemmaCallback failed", lam_cb.annot) from e
        proof = scope.build_proof(**kwargs)
        kdrag.config.perf_event(
            "ProofState", scope.target_goal, time.perf_counter() - scope.start_time
        )
        return proof


_TRUE = kd.kernel.prove(smt.BoolVal(True))


class ProofStateProxy(ProofState):
    def auto(self, **kwargs):
        start = time.perf_counter()
        goal = self.top_goal()
        res = super().auto(**kwargs)
        end = time.perf_counter()
        print(f"Auto tactic on {goal} took {end - start:.4f} seconds")
        return res

    def qed(self, **kwargs) -> kd.kernel.Proof:
        start = time.perf_counter()
        pf = super().qed(**kwargs)
        end = time.perf_counter()
        print(f"QED on {self._scopes[-1].target_goal} took {end - start:.4f} seconds")
        return pf


def Theorem(
    goal: smt.BoolRef | str, timing=False
) -> Callable[[Callable[[ProofState], None]], kd.kernel.Proof]:
    """
    A decorator to create a theorem from a function that takes a `ProofState` as argument.

    >>> x = smt.Int("x")
    >>> @Theorem(x + 1 > x)
    ... def mytheorem(l: ProofState):
    ...     "An example theorem"
    ...     l.auto()
    >>> mytheorem
    |= x + 1 > x
    >>> mytheorem.__doc__
    'An example theorem'
    >>> @Theorem("forall (x : Int), x + 1 > x")
    ... def mytheorem2(l: ProofState):
    ...     l.auto()
    >>> mytheorem2
    |= ForAll(x, x + 1 > x)
    >>> @Theorem("x + 1 > x") # Getting globals from scope
    ... def mytheorem3(l: ProofState):
    ...     l.auto()
    >>> mytheorem3
    |= x + 1 > x
    """
    if isinstance(goal, str):
        l, g = kd.utils.calling_globals_locals()
        goal1 = microlean.parse(goal, l, g)
    else:
        goal1 = goal
    assert isinstance(goal1, smt.BoolRef)

    def res(f: Callable[[ProofState], None]) -> kd.kernel.Proof:
        start = time.perf_counter()
        if timing:
            print("Starting theorem", cast(Any, f).__name__)
            l = ProofStateProxy(
                Goal(
                    sig=[],
                    ctx=[],
                    goal=goal1,
                )
            )
        else:
            l = kd.Lemma(goal1)
        f(l)
        pf = l.qed()
        if timing:
            end = time.perf_counter()
            print(f"Theorem {cast(Any, f).__name__} took {end - start:.4f} seconds")
        # To override metadata of the returned proof
        # Proof is frozen, so this is a bit fishy
        # @functools.update_wrapper had assumptions about return type being a function
        object.__setattr__(pf, "__doc__", getattr(f, "__doc__", None))
        object.__setattr__(pf, "__module__", getattr(f, "__module__", None))
        object.__setattr__(pf, "__name__", getattr(f, "__name__", None))
        object.__setattr__(pf, "__qualname__", getattr(f, "__qualname__", None))
        return pf

    return res


def PTheorem(
    goal: smt.BoolRef | str,
):
    """
    Display the next goal or a solver failure while developing a proof.

    >>> x = smt.Int("x")
    >>> @PTheorem(x + 1 > x)
    ... def mytheorem(l: ProofState):
    ...     "An example theorem"
    ...     l.auto()
    Lemma Complete! Change PTheorem to Theorem

    >>> p, q = smt.Bools("p q")
    >>> @PTheorem(smt.Implies(p, q))
    ... def unfinished(l: ProofState):
    ...     l.intro()
    0: p
    ────
    ⊢ q
    """
    if isinstance(goal, str):
        l, g = kd.utils.calling_globals_locals()
        goal1 = microlean.lean(goal, g)
    else:
        goal1 = goal
    assert isinstance(goal1, smt.BoolRef)

    def res(f: Callable[[ProofState], None]) -> None:
        l = kd.Lemma(goal1)
        try:
            f(l)
        except _AutoFailure as failure:
            code = getattr(f, "__code__", None)
            where = source = ""
            for frame, line in traceback.walk_tb(failure.__traceback__):
                if frame.f_code is code:
                    where = diagnose.location(
                        frame.f_code.co_filename, line, frame.f_code.co_name
                    )
                    source = linecache.getline(frame.f_code.co_filename, line).strip()
                    break
            print(
                diagnose.explain(
                    failure.goal,
                    failure.error,
                    failure.by,
                    failure.timeout,
                    where,
                    source,
                )
            )
            return
        except _UnfinishedFocus as unfinished:
            # Stopping inside `with l:` while developing shows its open goal.
            print(pretty_goal(unfinished.goal))
            return
        if l.is_done():
            l.qed()
            print("Lemma Complete! Change PTheorem to Theorem")
        else:
            print(pretty_goal(l.top_goal()))

    return res
