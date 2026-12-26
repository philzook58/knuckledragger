"""
Ask Spacer, the Horn clause solver in z3, for the invariant of a loop. Nothing here is trusted: the answer is text
to paste into `loop_rule`, which proves it.

>>> from examples.loops.loop_rule import loop_rule
>>> from kdrag.contrib.reflect2 import reflect
>>> @reflect
... def double(n: int) -> int:
...     acc = 0
...     while n > 0:
...         acc, n = acc + 2, n - 1
...     return acc
>>> print(suggest_invariant(
...     double,
...     requires=lambda n: n >= 0,
...     ensures=lambda n, result: result == 2 * n,
...     decreases=lambda n: n,
... ))
lambda n, acc: And(acc + 2*n == 2*n0, acc <= 2*n0)

`n0` is the input `n`, which the loop changes. To talk about it, fix it before using the rule:

>>> n = smt.Int("n")
>>> @kd.Theorem(smt.ForAll([n], n >= 0, double(n) == 2 * n))
... def double_correct(l):
...     n0 = l.fix()
...     l.intro()
...     loop = loop_rule(
...         double,
...         inv=lambda n, acc: And(acc + 2 * n == 2 * n0, acc <= 2 * n0),
...         post=lambda result: result.acc == 2 * n0,
...         decreases=lambda n: n,
...     )
...     l.auto(by=[double.defn(n0), loop])
"""

import z3

import kdrag as kd
import kdrag.smt as smt
from examples.loops.loop_rule import _Loop, by_name
from kdrag.smt import And, Not


def suggest_invariant(f, *, requires, ensures, decreases=None, timeout=5000) -> str:
    """
    An `inv` for `loop_rule`, strong enough for `ensures`, and for `decreases` if it is given.
    `requires` and `ensures` are about `f`, not its loop: they take its inputs by name, and `ensures` its `result`.

    Only for functions with one loop. Spacer is good at linear arithmetic, does not see into defined functions,
    and hardly ever finds facts about every element of a list.
    """
    if len(f.loops) != 1:
        raise NotImplementedError(f"{f} has {len(f.loops)} loops, not 1")
    L = _Loop(f, 0, lambda: smt.BoolVal(True), lambda: smt.BoolVal(True), [])
    leaves = list(_leaves(L.body))

    # The inputs as they were at the start. One that the loop leaves alone needs no second name.
    thm = f.defn.thm
    names = [thm.var_name(i) for i in range(thm.num_vars())]
    kept = {
        x
        for i, x in enumerate(L.names)
        if all(t.arg(i).eq(L.xs[i]) for _, t in leaves if t.decl().eq(L.f))
    }
    old = [
        smt.Const(x if x in kept else f"{x}0", thm.var_sort(i))
        for i, x in enumerate(names)
    ]
    ghosts = [p for p, x in zip(old, names) if x not in kept]
    if clash := {str(p) for p in ghosts} & set(L.names):
        raise NotImplementedError(f"{f} already has a variable {', '.join(clash)}")

    path, start, out = _call(L.f, smt.substitute_body(thm, *old).arg(1))
    pre = And(by_name(f, names, requires)(*old), path)
    post = by_name(f, [*names, "result"], ensures)
    size = L.named(decreases or (lambda: smt.IntVal(0)))

    def clauses(inv):
        """What makes `inv` an invariant that is strong enough, as (hypothesis, conclusion)"""
        yield pre, inv(*start.children())
        for path, t in leaves:
            here = And(inv(*L.xs), path)
            if t.decl().eq(L.f):
                yield here, inv(*t.children())
                if decreases:
                    smaller = size(*t.children()) < size(*L.xs)
                    yield here, And(0 <= size(*L.xs), smaller)
            else:
                yield here, post(*old, smt.substitute(out, (start, t)))

    vs = [*ghosts, *L.xs]
    Inv = z3.Function("Inv", *[v.sort() for v in vs], z3.BoolSort())
    spacer = z3.Fixedpoint()
    spacer.set(engine="spacer", timeout=timeout)
    spacer.register_relation(Inv)
    spacer.declare_var(*{v.get_id(): v for v in [*old, *vs]}.values())
    bad = []
    for hyp, conc in clauses(lambda *xs: Inv(*ghosts, *xs)):
        if unknown := _defined(And(hyp, conc)) - {"Inv"}:
            raise NotImplementedError(
                f"Spacer does not see into {', '.join(sorted(unknown))}"
            )
        if conc.decl().eq(Inv):
            spacer.rule(conc, hyp)
        else:
            bad.append(And(hyp, Not(conc)))
    try:
        res = spacer.query(smt.Or(*bad))
    except z3.Z3Exception as e:  # how it reports a timeout
        raise TimeoutError(f"Spacer found no invariant in {timeout}ms") from e
    if res == z3.sat:
        where = _inputs(spacer.get_answer(), Inv, vs, old, names)
        raise ValueError(f"`ensures` or `decreases` is wrong{where}")
    if res == z3.unknown:
        raise TimeoutError(f"Spacer gave up: {spacer.reason_unknown()}")

    conjs = _conjuncts(_solution(spacer.get_answer(), Inv, vs))

    def holds(conjs):
        def inv(*xs):
            return smt.substitute(And(*conjs), *zip(L.xs, xs))

        return all(_valid(smt.Implies(h, c)) for h, c in clauses(inv))

    # Spacer finds more than it needs. Without `holds`, the answer may still be right, so leave it as it is.
    if holds(conjs):
        for c in list(conjs):
            fewer = [d for d in conjs if d is not c]
            if holds(fewer):
                conjs = fewer
    body = repr(conjs[0] if len(conjs) == 1 else And(*conjs))
    used = {str(v) for v in kd.utils.free_vars(And(*conjs))}
    params = ", ".join(x for x in L.names if x in used)
    return f"lambda {params}: {' '.join(body.split())}".replace("lambda :", "lambda:")


def _leaves(t, path=()):
    """What the body of a loop ends in, each with its path condition"""
    if smt.is_if(t):
        yield from _leaves(t.arg(1), (*path, t.arg(0)))
        yield from _leaves(t.arg(2), (*path, Not(t.arg(0))))
    else:
        yield And(*path), t


def _call(loop, body):
    """The path to the loop in the body of the function, the call, and what the function returns there"""
    for path, t in _leaves(body):
        for s in kd.utils.subterms(t):
            if smt.is_app(s) and s.decl().eq(loop):
                return path, s, t
    raise NotImplementedError(f"cannot find where {loop} starts")


def _defined(t):
    return {
        s.decl().name()
        for s in kd.utils.subterms(t)
        if smt.is_app(s)
        and s.num_args() > 0
        and s.decl().kind() == z3.Z3_OP_UNINTERPRETED
    }


def _inputs(proof, Inv, vs, old, names):
    """The inputs that go wrong. Every state in Spacer's proof that they do so has them."""
    for t in kd.utils.subterms(proof):
        if smt.is_app(t) and t.decl().eq(Inv) and not kd.utils.free_vars(t):
            state = {v.get_id(): x for v, x in zip(vs, t.children())}
            vals = [state[p.get_id()] for p in old]
            return " for " + ", ".join(f"{x} = {v}" for x, v in zip(names, vals))
    return ""


def _solution(answer, Inv, vs):
    """The definition of `Inv` in Spacer's answer, which has the form `forall xs. Inv(xs) == ...`"""
    todo = [answer]
    while todo:
        t = todo.pop()
        if not z3.is_quantifier(t):
            todo.extend(t.children())
            continue
        xs = [z3.FreshConst(t.var_sort(i)) for i in range(t.num_vars())]
        body = z3.substitute_vars(t.body(), *reversed(xs))
        if z3.is_eq(body) and body.arg(0).decl().eq(Inv):
            return z3.substitute(body.arg(1), *zip(body.arg(0).children(), vs))
    raise ValueError(f"no invariant in {answer}")


def _valid(t):
    s = z3.Solver()
    s.set("timeout", 1000)
    s.add(Not(t))
    return s.check() == z3.unsat


def _conjuncts(t):
    """Spacer writes `x == y` as `Not(x + -1*y >= 1)` and `Not(x + -1*y <= -1)`"""
    t = z3.simplify(t)
    bounds = [_bound(c) for c in (t.children() if smt.is_and(t) else [t])]
    res = []
    for b in bounds:
        if not isinstance(b, tuple):
            res.append(b)
            continue
        op, lhs, k = b
        if any(
            isinstance(c, tuple) and c[0] != op and c[1].eq(lhs) and c[2] == k
            for c in bounds
        ):
            op = "=="
        new = _compare(op, lhs, k)
        if not any(new.eq(r) for r in res):
            res.append(new)
    return sorted(res, key=str)  # Spacer's order depends on what was built before


def _bound(t):
    """(op, lhs, k) for an integer bound, otherwise `t` with the bounds inside of it made readable"""
    neg = smt.is_not(t)
    s = t.arg(0) if neg else t
    if (smt.is_le(s) or smt.is_ge(s)) and z3.is_int_value(s.arg(0)):
        s = s.arg(1) >= s.arg(0) if smt.is_le(s) else s.arg(1) <= s.arg(0)
    if (smt.is_le(s) or smt.is_ge(s)) and z3.is_int_value(s.arg(1)):
        k = s.arg(1).as_long()
        if smt.is_le(s):
            return (">=", s.arg(0), k + 1) if neg else ("<=", s.arg(0), k)
        return ("<=", s.arg(0), k - 1) if neg else (">=", s.arg(0), k)
    if smt.is_or(t) or smt.is_and(t):
        args = [
            _compare(*b) if isinstance(b := _bound(c), tuple) else b
            for c in t.children()
        ]
        return smt.Or(*args) if smt.is_or(t) else And(*args)
    return t


def _compare(op, lhs, k):
    """`lhs op k` without negative coefficients, and with the inputs on the right"""
    terms = []
    for t in lhs.children() if smt.is_add(lhs) else [lhs]:
        c = 1
        if smt.is_mul(t) and z3.is_int_value(t.arg(0)):
            c, t = t.arg(0).as_long(), z3.simplify(smt.Product(*t.children()[1:]))
        terms.append((c, t))
    terms.sort(key=lambda ct: (str(ct[1]).endswith("0"), str(ct[1])))
    if terms[0][0] < 0:
        op, k = {"<=": ">=", ">=": "<=", "==": "=="}[op], -k
        terms = [(-c, t) for c, t in terms]
    left = [t if c == 1 else c * t for c, t in terms if c > 0]
    right = [t if c == -1 else -c * t for c, t in terms if c < 0]
    if right and (op, k) in (("<=", -1), (">=", 1)):
        op, k = op[0], 0
    if k > 0 or not right:
        right.append(k)  # not an IntVal, or Python turns `x >= 0` into `0 <= x`
    elif k < 0:
        left.append(-k)
    a, b = sum(left[1:], left[0]), sum(right[1:], right[0])
    return {"<=": a <= b, ">=": a >= b, "==": a == b, "<": a < b, ">": a > b}[op]
