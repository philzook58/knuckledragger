"""First-order terms, substitutions and evaluation (TRAAT §3.1, §3.3).

Terms follow AFP ``First_Order_Terms``: ``Var x | App f ts`` with the argument
list as a mutual datatype (Isabelle reduces its nested ``term list`` to the
same thing). Variables and function symbols are Ints. Arity is not part of the
term: it is the length of the argument list.

Substitutions are total functions ``Int -> Term``, identity outside their
domain, as in ``First_Order_Terms``.

The induction principle for the mutual datatype is derived, not assumed:
``size``/``sizes`` give a measure and Int induction does the rest.
"""

import functools
from typing import NamedTuple

import kdrag as kd
import kdrag.int as int_
import kdrag.smt as smt

_TD, _LD = smt.Datatype("Term"), smt.Datatype("Terms")
_TD.declare("Var", ("idx", smt.IntSort()))
_TD.declare("App", ("fn", smt.IntSort()), ("args", _LD))
_LD.declare("Nil")
_LD.declare("Cons", ("hd", _TD), ("tl", _LD))
Term, Terms = smt.CreateDatatypes(_TD, _LD)
Var, App = Term.Var, Term.App
Nil, Cons = Terms.Nil, Terms.Cons


def terms(*ts: smt.DatatypeRef) -> smt.DatatypeRef:
    """
    Build an argument list.

    >>> terms(Var(0), Var(1))
    Cons(Var(0), Cons(Var(1), Nil))
    """
    acc = Nil
    for t in reversed(ts):
        acc = Cons(t, acc)
    return acc


t = smt.Const("t", Term)
ts = smt.Const("ts", Terms)
x, f, n = smt.Ints("x f n")
h = smt.Const("h", Term)
tl = smt.Const("tl", Terms)

# The measure. Abs makes positivity hold without induction.
size = smt.Function("size", Term, smt.IntSort())
sizes = smt.Function("sizes", Terms, smt.IntSort())
size = kd.define("size", [t], smt.If(Term.is_Var(t), 1, 1 + smt.Abs(sizes(t.args))))
sizes = kd.define(
    "sizes",
    [ts],
    smt.If(Terms.is_Nil(ts), 1, 1 + smt.Abs(size(ts.hd)) + smt.Abs(sizes(ts.tl))),
)

P = smt.Const("P", smt.ArraySort(Term, smt.BoolSort()))
Q = smt.Const("Q", smt.ArraySort(Terms, smt.BoolSort()))
_cases = smt.And(
    smt.ForAll([x], P[Var(x)]),
    smt.ForAll([f, ts], smt.Implies(Q[ts], P[App(f, ts)])),
    Q[Nil],
    smt.ForAll([h, tl], smt.Implies(smt.And(P[h], Q[tl]), Q[Cons(h, tl)])),
)


def _below(P, Q, n):
    """Everything of size <= n satisfies its motive."""
    return smt.And(
        smt.ForAll([t], smt.Implies(size(t) <= n, P[t])),
        smt.ForAll([ts], smt.Implies(sizes(ts) <= n, Q[ts])),
    )


@kd.Theorem(smt.ForAll([P, Q, n], _cases, n >= 0, _below(P, Q, n)))
def size_induct(l):
    P1, Q1, n1 = l.fixes()
    l.intros()
    l.induct(n1, using=int_.induct_nat)
    l.auto(by=[size.defn, sizes.defn])  # nothing has size <= 0
    # step: the children of anything of size <= m + 1 have size <= m
    m = l.fix()
    l.intros()
    l.split()
    t1 = l.fix()
    l.intro()
    l.cases(t1)
    l.auto()
    l.have(sizes(t1.args) <= m, by=[size.defn])
    l.have(Q1[t1.args], by=[])
    l.auto()
    ts1 = l.fix()
    l.intro()
    l.cases(ts1)
    l.auto()
    l.have(smt.And(size(ts1.hd) <= m, sizes(ts1.tl) <= m), by=[sizes.defn])
    l.have(smt.And(P1[ts1.hd], Q1[ts1.tl]), by=[])
    l.auto()
    l.auto()  # n1 >= 0


@kd.Theorem(
    smt.ForAll(
        [P, Q],
        smt.Implies(_cases, smt.And(smt.ForAll([t], P[t]), smt.ForAll([ts], Q[ts]))),
    )
)
def term_induct(l):
    """Mutual structural induction on terms and argument lists."""
    P1, Q1 = l.fixes()
    l.intro()
    l.split()
    # apply size_induct at the size of the term itself
    t1 = l.fix()
    l.have(size(t1) >= 0, by=[size.defn])
    l.have(_below(P1, Q1, size(t1)), by=[size_induct(P1, Q1, size(t1))])
    l.auto()
    ts1 = l.fix()
    l.have(sizes(ts1) >= 0, by=[sizes.defn])
    l.have(_below(P1, Q1, sizes(ts1)), by=[size_induct(P1, Q1, sizes(ts1))])
    l.auto()


def induct(P: smt.QuantifierRef, Q: smt.QuantifierRef, by=()) -> kd.Proof:
    """
    Prove ``(∀t. P t) ∧ (∀ts. Q ts)`` from the motives ``P`` and ``Q``.
    Each of the four constructor cases is a separate z3 call using ``by``.

    >>> induct(smt.Lambda([t], size(t) >= 1), smt.Lambda([ts], sizes(ts) >= 1), by=[size.defn, sizes.defn])
    |= And(ForAll(t, size(t) >= 1), ForAll(ts, sizes(ts) >= 1))
    """
    inst = term_induct(P, Q)
    hyps, concl = kd.rewrite.beta(inst.thm.arg(0)), kd.rewrite.beta(inst.thm.arg(1))
    assert isinstance(concl, smt.BoolRef)
    cases = [kd.prove(c, by=list(by)) for c in hyps.children()]
    return kd.prove(concl, by=[inst, *cases])


# Substitutions
Subst = smt.ArraySort(smt.IntSort(), Term)
s, r = smt.Consts("s r", Subst)

subst = smt.Function("subst", Subst, Term, Term)
substs = smt.Function("substs", Subst, Terms, Terms)
subst = kd.define(
    "subst", [s, t], smt.If(Term.is_Var(t), s[t.idx], App(t.fn, substs(s, t.args)))
)
substs = kd.define(
    "substs",
    [s, ts],
    smt.If(Terms.is_Nil(ts), ts, Cons(subst(s, ts.hd), substs(s, ts.tl))),
)

subst_var = kd.define("subst_var", [], smt.Lambda([x], Var(x)))
"""The identity substitution."""

subst_comp = kd.define("subst_comp", [s, r], smt.Lambda([x], subst(s, r[x])))
"""``subst_comp(s, r)`` applies ``r`` first, then ``s``."""

_defs = [subst.defn, substs.defn]


@kd.Theorem(smt.ForAll([t], subst(subst_var(), t) == t))
def subst_id(l):
    l.fix()
    ind = induct(
        smt.Lambda([t], subst(subst_var(), t) == t),
        smt.Lambda([ts], substs(subst_var(), ts) == ts),
        by=[*_defs, subst_var.defn],
    )
    l.auto(by=[ind])


@kd.Theorem(smt.ForAll([s, r, t], subst(s, subst(r, t)) == subst(subst_comp(s, r), t)))
def subst_subst(l):
    s1, r1, _ = l.fixes()
    c = subst_comp(s1, r1)
    ind = induct(
        smt.Lambda([t], subst(s1, subst(r1, t)) == subst(c, t)),
        smt.Lambda([ts], substs(s1, substs(r1, ts)) == substs(c, ts)),
        by=[*_defs, subst_comp.defn],
    )
    l.auto(by=[ind])


class Eval(NamedTuple):
    """Evaluation of terms in a carrier ``A``."""

    Interp: smt.ArraySortRef
    """``fn, [a1, ..., an] -> a``, defined at every argument count."""
    Env: smt.ArraySortRef
    eval: smt.FuncDeclRef
    evals: smt.FuncDeclRef
    eval_subst: kd.Proof
    """The substitution lemma (TRAAT §3.3): evaluating ``subst(s, t)``
    is evaluating ``t`` in the environment ``x ↦ eval(s[x])``."""


@functools.cache
def evaluation(A: smt.SortRef) -> Eval:
    """
    Evaluation into the carrier ``A``. Cached per sort.

    >>> E = evaluation(smt.IntSort())
    >>> I, env = smt.Const("I", E.Interp), smt.Const("env", E.Env)
    >>> E.eval(I, env, Var(3))
    eval(I, env, Var(3))
    """
    Interp = smt.ArraySort(smt.IntSort(), smt.SeqSort(A), A)
    Env = smt.ArraySort(smt.IntSort(), A)
    I = smt.Const("I", Interp)
    env = smt.Const("env", Env)
    eval_ = smt.Function("eval", Interp, Env, Term, A)
    evals = smt.Function("evals", Interp, Env, Terms, smt.SeqSort(A))
    eval_ = kd.define(
        "eval",
        [I, env, t],
        smt.If(Term.is_Var(t), env[t.idx], I[t.fn, evals(I, env, t.args)]),
    )
    evals = kd.define(
        "evals",
        [I, env, ts],
        smt.If(
            Terms.is_Nil(ts),
            smt.Empty(smt.SeqSort(A)),
            smt.Concat(smt.Unit(eval_(I, env, ts.hd)), evals(I, env, ts.tl)),
        ),
    )

    @kd.Theorem(
        smt.ForAll(
            [I, env, s, t],
            eval_(I, env, subst(s, t))
            == eval_(I, smt.Lambda([x], eval_(I, env, s[x])), t),
        )
    )
    def eval_subst(l):
        I1, env1, s1, _ = l.fixes()
        env2 = smt.Lambda([x], eval_(I1, env1, s1[x]))
        ind = induct(
            smt.Lambda([t], eval_(I1, env1, subst(s1, t)) == eval_(I1, env2, t)),
            smt.Lambda([ts], evals(I1, env1, substs(s1, ts)) == evals(I1, env2, ts)),
            by=[*_defs, eval_.defn, evals.defn],
        )
        l.auto(by=[ind])

    return Eval(Interp, Env, eval_, evals, eval_subst)
