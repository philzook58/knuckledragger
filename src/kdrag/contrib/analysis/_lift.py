"""Prove a pointwise property of `Lambda(x, e)` by recursion on the expression `e`.

The engine behind `cont.cont_lemma` and `deriv.deriv_lemma`, in the style of
`rseq.lim_lemma`. Each rule's conclusion is `pred(F, *values, p)`, and its
binders are the functions, then `p`, then the values of the function arguments.
"""

from typing import Optional, cast

from kdrag import Proof, kernel, prove
import kdrag.smt as smt
from kdrag.smt import And, BoolRef, Eq, ExprRef, ForAll, FuncDeclRef, Implies, Lambda
from kdrag.rewrite import beta
from kdrag.utils import occurs


def _nat(t: ExprRef) -> Optional[int]:
    """The value of a numeral exponent >= 1, else None."""
    if isinstance(t, smt.IntNumRef):
        k = t.as_long()
    elif isinstance(t, smt.RatNumRef) and t.denominator_as_long() == 1:
        k = t.numerator_as_long()
    else:
        return None
    return k if k >= 1 else None


def _nonzero_numeral(t: ExprRef) -> bool:
    if isinstance(t, smt.IntNumRef):
        return t.as_long() != 0
    return isinstance(t, smt.RatNumRef) and t.as_fraction() != 0


def _is_unary(L: ExprRef, h: FuncDeclRef) -> bool:
    """Whether `L` is `Lambda(s, h(s))` up to beta."""
    if not (isinstance(L, smt.QuantifierRef) and L.is_lambda() and L.num_vars() == 1):
        return False
    s = smt.FreshConst(L.var_sort(0))
    body = beta(L[s])
    return smt.is_app(body) and body.decl() == h and body.arg(0).eq(s)


def _split(thm: BoolRef) -> tuple[list[BoolRef], BoolRef]:
    """The premises and conclusion of a chain of implications."""
    prems = []
    while smt.is_implies(thm):
        prems.append(thm.arg(0))
        thm = thm.arg(1)
    return prems, thm


def lift_lemma(
    pred: FuncDeclRef,
    rules: dict[str, Proof],
    e: ExprRef,
    x: ExprRef,
    by: list[Proof] = [],
    defns: list[Proof] = [],
) -> Proof:
    """
    Prove `ForAll(p, ..., premises -> pred(Lambda(x, e), *values, p))`.

    `rules` maps "const", "id", "add", "mul" and "comp" (and optionally
    "sub", "smul", "div") to rules. A fact in `by` of the form
    `ForAll(q, pred(Lambda(s, h(s)), *values, q))` handles applications `h(u)`.
    Every other atom, and every function variable `g` in `g[u]`, becomes a
    premise. Rule premises that are not `pred` facts become side conditions.
    `defns` help show that a rule's function equals `Lambda(x, t)`.
    """

    def build(new_var) -> tuple[list[ExprRef], list[Proof], BoolRef]:
        """Walk `e`, naming the point and each assumed value by `new_var()`."""
        p = new_var()
        nvals = pred.arity() - 2
        lemmas: list[Proof] = []
        hyps: list[BoolRef] = []
        # Assumed facts pred(f, *values, at), once per distinct (f, at).
        assumed: list[tuple[ExprRef, ExprRef, list[ExprRef]]] = []

        def fn(t: ExprRef) -> ExprRef:
            return Lambda(x, t)

        def same(F: ExprRef, t: ExprRef, vals: list[ExprRef]) -> list[ExprRef]:
            """Move values proved for the function `F` to `Lambda(x, t)`, which equals it."""
            if not F.eq(fn(t)):
                lemmas.append(prove(Eq(F, fn(t)), by=defns))
            return vals

        def use(inst: Proof, t: ExprRef) -> list[ExprRef]:
            """Record an instantiated rule about `t`, returning `t`'s values."""
            prems, concl = _split(inst.thm)
            hyps.extend(
                cast(BoolRef, beta(q))
                for q in prems
                if not (smt.is_app(q) and q.decl() == pred)
            )
            lemmas.append(inst)
            return same(concl.arg(0), t, concl.children()[1:-1])

        def assume(f: ExprRef, at: ExprRef) -> list[ExprRef]:
            for f1, at1, vals in assumed:
                if f1.eq(f) and at1.eq(at):
                    return vals
            vals = [new_var() for _ in range(nvals)]
            assumed.append((f, at, vals))
            return vals

        def fold(op: str, cs: list[ExprRef]) -> tuple[ExprRef, list[ExprRef]]:
            """The left fold of `op` over `cs`, and its values."""
            acc, vals = cs[0], worker(cs[0])
            for c in cs[1:]:
                t = {"add": acc + c, "sub": acc - c, "mul": acc * c, "div": acc / c}[op]
                vals = use(rules[op](fn(acc), fn(c), p, *vals, *worker(c)), t)
                acc = t
            return acc, vals

        def op(t: ExprRef, name: str, cs: list[ExprRef]) -> list[ExprRef]:
            u, vals = fold(name, cs)
            return same(fn(u), t, vals)

        def rewrite(t: ExprRef, u: ExprRef) -> list[ExprRef]:
            """Prove the goal for `u`, which equals `t` pointwise."""
            return same(fn(u), t, worker(u))

        def worker(t: ExprRef) -> list[ExprRef]:
            if not occurs(x, t):
                return use(rules["const"](t, p), t)
            if t.eq(x):
                return use(rules["id"](p), t)
            cs = t.children()
            if smt.is_add(t):
                return op(t, "add", cs)
            if smt.is_sub(t):
                if "sub" in rules:
                    return op(t, "sub", cs)
                return rewrite(t, smt.Sum([cs[0]] + [-1 * c for c in cs[1:]]))
            if smt.is_neg(t):
                return rewrite(t, -1 * cs[0])
            if smt.is_mul(t):
                consts = [c for c in cs if not occurs(x, c)]
                if consts and "smul" in rules:
                    c = consts[0] if len(consts) == 1 else smt.Product(consts)
                    r, rvals = fold("mul", [u for u in cs if occurs(x, u)])
                    return same(
                        fn(c * r), t, use(rules["smul"](c, fn(r), p, *rvals), c * r)
                    )
                return op(t, "mul", cs)
            if smt.is_power(t) and (k := _nat(cs[1])) is not None:
                return rewrite(t, smt.Product([cs[0]] * k) if k > 1 else cs[0])
            if smt.is_div(t):
                if _nonzero_numeral(cs[1]):
                    return rewrite(t, (1 / cs[1]) * cs[0])
                if "div" in rules:
                    return op(t, "div", cs)
            if smt.is_select(t) and not occurs(x, t.arg(0)):
                # A function variable g: assume the fact for g at u(p).
                g, u = t.arg(0), t.arg(1)
                gvals = assume(g, smt.substitute(u, (x, p)))
                if u.eq(x):
                    return same(g, t, gvals)
                return use(rules["comp"](fn(u), g, p, *worker(u), *gvals), t)
            if smt.is_app(t) and t.num_args() == 1:
                u = t.arg(0)
                for fact in by:
                    if not (
                        isinstance(fact.thm, smt.QuantifierRef)
                        and fact.thm.num_vars() == 1
                    ):
                        continue
                    inst = fact(smt.substitute(u, (x, p)))
                    prems, concl = _split(inst.thm)
                    if not (smt.is_app(concl) and concl.decl() == pred):
                        continue
                    if not _is_unary(concl.arg(0), t.decl()):
                        continue
                    if u.eq(x):
                        return use(inst, t)
                    # Chain rule through the outer function h.
                    lemmas.append(inst)
                    hyps.extend(cast(BoolRef, beta(q)) for q in prems)
                    h, hvals = concl.arg(0), concl.children()[1:-1]
                    return use(rules["comp"](fn(u), h, p, *worker(u), *hvals), t)
                if u.sort() == x.sort() and not u.eq(x):
                    # An unknown function h: assume the fact for it at u(p).
                    h = Lambda(x, t.decl()(x))
                    hvals = assume(h, smt.substitute(u, (x, p)))
                    return use(rules["comp"](fn(u), h, p, *worker(u), *hvals), t)
            # Any other atom: assume the fact for it.
            return assume(fn(t), p)

        vals = [smt.simplify(beta(v)) for v in worker(e)]
        prems = [pred(f, *vs, at) for f, at, vs in assumed] + hyps
        concl = pred(fn(e), *vals, p)
        if prems:
            concl = Implies(prems[0] if len(prems) == 1 else And(prems), concl)
            vs = [p] + [v for _, _, vs in assumed for v in vs]
            return vs, lemmas, concl

    # The first pass states the theorem; the second proves it at herb constants.
    vs, _, concl = build(lambda: smt.FreshConst(smt.RealSort(), prefix="p"))
    cs, herb_lemma = kernel.herb(ForAll(vs, concl))
    supply = iter(cs)
    _, lemmas, body = build(lambda: next(supply))
    return kernel.modus(herb_lemma, prove(body, by=lemmas))
