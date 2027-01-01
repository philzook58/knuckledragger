"""
Compute with exact reals, by lifting terms on `Real` to `kdrag.contrib.ball`.

>>> x = smt.Real("x")
>>> ball_decide(smt.RealVal("1.4142135623730951") ** 2 > 2)
|= (14142135623730951/10000000000000000)**2 > 2

A function can branch on reals and be recursive. How often is the orbit of 1/3 positive?

>>> n = smt.Int("n")
>>> orbit = smt.Function("lift_orbit", smt.IntSort(), smt.RealSort(), smt.IntSort())
>>> orbit = kd.define("lift_orbit", [n, x],
...     smt.If(n <= 0, 0, orbit(n - 1, 2 * x * x - 1) + smt.If(x > 0, 1, 0)))
>>> ball_decide(orbit(100, smt.RealVal("1/3")) == 40)
|= lift_orbit(100, 1/3) == 40

A comparison of two balls that overlap is `None`, and so is what depends on it. Then `ball_decide`
tries again with more limbs. So it never proves that two reals are equal, unless both are exact.

This is proof by reflection, like Rocq's `interval`: `lift` makes a program on balls and proves
what it says about the one on reals, and `native_decide` runs it.
"""

import functools
from collections.abc import Callable, Sequence
from fractions import Fraction
from typing import NamedTuple

import wasmtime
import z3

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib import bigint as big
from kdrag.contrib.ball import (
    Ball,
    add,
    mem,
    mem_add,
    mem_mul,
    mem_neg,
    mem_of_int,
    mem_quot,
    mem_sub,
    mem_unit,
    mul,
    neg,
    of_int,
    pw,
    pw_pos,
    quot,
    sub,
)
from kdrag.contrib.bigint import Big, Top, value
from kdrag.contrib.wasm import WasmTrap, native_decide
from kdrag.int import induct_strong

R = smt.RealSort()
P, C, C1 = smt.Bools("P C C1")
x, y, z = smt.Reals("x y z")
a, b, c = smt.Consts("a b c", Ball)
i, j, n = smt.Ints("i j n")
m, m1 = smt.Consts("m m1", Big)

# The sign of the reals in the ball b, if they all have the same

Truth = kd.OptionSort(smt.BoolSort())
yes, no, unknown = Truth.Some(True), Truth.Some(False), Truth.None_
_above = big.lt(Top(b.rad), b.mid)
_below = big.lt(b.mid, Top(-b.rad))
is_pos = kd.define(
    "ball.is_pos",
    [b],
    smt.If(_above, yes, smt.If(big.lt(Top(-b.rad), b.mid), unknown, no)),
)
is_nonneg = kd.define(
    "ball.is_nonneg",
    [b],
    smt.If(_below, no, smt.If(big.lt(b.mid, Top(b.rad)), unknown, yes)),
)
is_zero = kd.define(
    "ball.is_zero",
    [b],
    smt.If(smt.Or(_above, _below), no, smt.If(b.rad == 0, yes, unknown)),
)


def related(e: smt.ExprRef, e1: smt.ExprRef) -> smt.BoolRef:
    """What the lifted `e1` says about `e`: reals are in their ball, others are equal."""
    return mem(e, e1) if e.sort() == R else smt.Eq(e, e1)


def parts(option: smt.ExprRef) -> tuple[smt.BoolRef, smt.ExprRef]:
    """Whether there is a value, and the value."""
    assert isinstance(option, smt.DatatypeRef)
    return option.is_Some, option.val


def if_known(e: smt.ExprRef, option: smt.ExprRef) -> smt.BoolRef:
    """`related`, for an option."""
    known, e1 = parts(option)
    return smt.Implies(known, related(e, e1))


_sign = kd.prove(
    smt.ForAll(
        [x, z],
        z > 0,
        smt.And(
            (x / z > 0) == (x > 0), (x / z < 0) == (x < 0), (x / z == 0) == (x == 0)
        ),
    )
)


@kd.Theorem(
    smt.ForAll(
        [z, b],
        mem(z, b),
        smt.And(
            if_known(z > 0, is_pos(b)),
            if_known(z >= 0, is_nonneg(b)),
            if_known(z == 0, is_zero(b)),
        ),
    )
)
def sign_spec(l):
    z, b = l.fixes()
    l.intros()
    u, v = z / pw(b.exp), value(b.mid)
    l.have(smt.And(u - v <= b.rad, -smt.ToReal(b.rad) <= u - v), by=[mem_unit(z, b)])
    tops = [Top(b.rad), Top(-b.rad)]
    l.auto(
        by=[is_pos.defn(b), is_nonneg.defn(b), is_zero.defn(b)]
        + [big.lt.defn(t, b.mid) for t in tops]
        + [big.lt.defn(b.mid, t) for t in tops]
        + [value.defn(t) for t in tops]
        + [_sign(z, pw(b.exp)), pw_pos(b.exp)]
    )


# One step of a proof each, under the assumptions P. They are used by modus ponens, and the reals z
# and u stand for any term equal to x + y and so on, so z3 does not see the large terms.


def under(p: smt.BoolRef, q: smt.BoolRef) -> smt.BoolRef:
    return smt.Implies(p, q)


_xy = (x, y)
_xb, _yc = under(P, mem(x, b)), under(P, mem(y, c))
_ops = {
    z3.Z3_OP_ADD: (add, x + y, mem_add),
    z3.Z3_OP_SUB: (sub, x - y, mem_sub),
    z3.Z3_OP_MUL: (mul, x * y, mem_mul),
}
_binary = {
    kind: smt.ForAll(
        [P, z, x, y, b, c], z == e, _xb, _yc, under(P, mem(z, f(b, c)))
    ).fun(lambda P, z, x, y, b, c, goal: goal.by(lemma(x, y, b, c)))
    for kind, (f, e, lemma) in _ops.items()
}
_neg = smt.ForAll([P, z, x, b], z == -x, _xb, under(P, mem(z, neg(b)))).fun(
    lambda P, z, x, b, goal: goal.by(mem_neg(x, b))
)
_of_int = smt.ForAll(
    [P, i, j], under(P, i == j), under(P, mem(smt.ToReal(i), of_int(j)))
).fun(lambda P, i, j, goal: goal.by(mem_of_int(j)))
_int = smt.ForAll(
    [P, z, m], z == smt.ToReal(value(m)), under(P, mem(z, Ball(m, 0, 0)))
).fun(lambda P, z, m, goal: goal.by(mem.defn(z, Ball(m, 0, 0)), pw.defn(0)))
_quot = smt.ForAll(
    [P, z, m, m1, n],
    value(m1) > 0,
    z == smt.ToReal(value(m)) / smt.ToReal(value(m1)),
    under(P, n >= 0),
    under(P, mem(z, quot(m, m1, n))),
).fun(lambda P, z, m, m1, n, goal: goal.by(mem_quot(m, m1, n)))
_compare = {
    kind: smt.ForAll([P, x, y, b, c], _xb, _yc, under(P, if_known(rel, test))).fun(
        lambda P, x, y, b, c, goal: goal.by(
            mem_sub(x, y, b, c),
            mem_sub(y, x, c, b),
            sign_spec(x - y, sub(b, c)),
            sign_spec(y - x, sub(c, b)),
        )
    )
    for kind, rel, test in [
        (z3.Z3_OP_LT, x < y, is_pos(sub(c, b))),
        (z3.Z3_OP_LE, x <= y, is_nonneg(sub(c, b))),
        (z3.Z3_OP_GT, x > y, is_pos(sub(b, c))),
        (z3.Z3_OP_GE, x >= y, is_nonneg(sub(b, c))),
        (z3.Z3_OP_EQ, x == y, is_zero(sub(b, c))),
    ]
}
_weaken = kd.prove(smt.ForAll([P, C, C1], under(P, C1), under(smt.And(P, C), C1)))
_last = kd.prove(smt.ForAll([P, C], under(smt.And(P, C), C)))
_mp = kd.prove(
    smt.ForAll([P, C, C1], under(P, smt.Implies(C, C1)), under(P, C), under(P, C1))
)
_t = smt.Const("t", Truth)
_rewrite = kd.prove(
    smt.ForAll(
        [P, C, C1, _t], C == C1, under(P, if_known(C1, _t)), under(P, if_known(C, _t))
    )
)


def _none(option: smt.SortRef) -> smt.DatatypeRef:
    """`None`. A sort that comes from a term does not have its constructors as attributes."""
    assert isinstance(option, smt.DatatypeSortRef)
    return kd.OptionSort(option.accessor(1, 0).range()).None_


@functools.cache
def _some(sort: smt.SortRef, sort1: smt.SortRef) -> kd.Proof:
    e, e1 = smt.Const("e", sort), smt.Const("e1", sort1)
    return kd.prove(
        smt.ForAll(
            [P, e, e1], under(P, related(e, e1)), under(P, if_known(e, kd.Some(e1)))
        )
    )


@functools.cache
def _bind(sort: smt.SortRef, option: smt.DatatypeSortRef) -> kd.Proof:
    e, t = smt.Const("e", sort), smt.Const("t", option)
    e1 = smt.If(C, t, _none(option))
    return kd.prove(
        smt.ForAll(
            [P, C, e, t],
            under(smt.And(P, C), if_known(e, t)),
            under(P, if_known(e, e1)),
        )
    )


@functools.cache
def _if(sort: smt.SortRef, sort1: smt.SortRef, says) -> kd.Proof:
    """`says` is `related` or `if_known`."""
    u, v = smt.Consts("u v", sort)
    u1, v1 = smt.Consts("u1 v1", sort1)
    return kd.prove(
        smt.ForAll(
            [P, C, C1, u, v, u1, v1],
            under(P, C == C1),
            under(smt.And(P, C), says(u, u1)),
            under(smt.And(P, smt.Not(C)), says(v, v1)),
            under(P, says(smt.If(C, u, v), smt.If(C1, u1, v1))),
        )
    )


@functools.cache
def _congruence(f: smt.FuncDeclRef, arity: int) -> kd.Proof:
    """`P -> f(us) == f(vs)`, from the same for each argument."""
    us, vs = [
        [smt.Const(f"{name}{k}", f.domain(min(k, f.arity() - 1))) for k in range(arity)]
        for name in "uv"
    ]
    hyps = [under(P, smt.Eq(u, v)) for u, v in zip(us, vs)]
    return kd.prove(smt.ForAll([P, *us, *vs], *hyps, under(P, smt.Eq(f(*us), f(*vs)))))


def _numeral(e: smt.ExprRef) -> Fraction | None:
    if isinstance(e, smt.RatNumRef):
        return e.as_fraction()
    if e.decl().kind() == z3.Z3_OP_UMINUS:
        q = _numeral(e.arg(0))
        return None if q is None else -q
    if e.decl().kind() == z3.Z3_OP_DIV:
        p, q = _numeral(e.arg(0)), _numeral(e.arg(1))
        return p / q if p is not None and q else None
    return None


def _has_real(e: smt.ExprRef) -> bool:
    """Whether computing `e` meets a real."""
    todo, seen = [e], set()
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        if t.sort() == R:
            return True
        if isinstance(t, smt.QuantifierRef):
            todo.append(kd.utils.open_binder(t)[1])
            continue
        todo += t.children()
        if (defn := kd.definitions.code_definition(t.decl())) is not None:
            todo.append(defn.body)
    return False


class Lifted(NamedTuple):
    """
    A term with balls for the reals in `e`, and how to prove `P -> related(e, term)`.
    If it is `partial`, the term is an option, and this proves `P -> if_known(e, term)`.
    """

    term: smt.ExprRef
    proof: Callable[[], kd.Proof]
    partial: bool = False


class _Lift:
    """
    Lift terms, with `limbs` limbs after the point for numerals. `known` has the lifted variables.
    `calls` has other results than `lift(f)`, for recursive calls.
    """

    def __init__(self, limbs, nonneg: Callable[[], kd.Proof], known, calls=None):
        self.limbs, self.nonneg, self.known = limbs, nonneg, known
        self.calls = calls or {}
        self.memo: dict[tuple[smt.ExprRef, ...], Lifted] = {}

    def __call__(self, e: smt.ExprRef, P: smt.BoolRef, path=()) -> Lifted:
        key = (e, *path)
        if key not in self.memo:
            term, proof, partial = self.lift(e, P, path)
            self.memo[key] = Lifted(term, functools.cache(proof), partial)
        return self.memo[key]

    def lift(self, e: smt.ExprRef, P: smt.BoolRef, path) -> Lifted:
        """`P` are the assumptions, and `path` the conditions in it that were added on the way."""
        for v, v1, proof in self.known:
            if e.eq(v):
                return Lifted(v1, lambda: self.weaken(proof(), path))
        if e.sort() == R and (q := _numeral(e)) is not None:
            return self.numeral(e, q, P, path)
        if not _has_real(e):
            return Lifted(e, lambda: kd.prove(under(P, smt.Eq(e, e))))
        if not smt.is_app(e):
            raise NotImplementedError(f"cannot lift {e}")
        kind, args = e.decl().kind(), e.children()
        if kind == z3.Z3_OP_ITE:
            return self.strict(e, args[:1], P, path, self.ite)
        if kind == z3.Z3_OP_UNINTERPRETED:
            if kd.definitions.code_definition(e.decl()) is None:
                raise ValueError(f"cannot lift {e}: `{e.decl()}` has no definition")
            return self.strict(e, args, P, path, self.call)
        if e.sort() == R:
            return self.real(e, kind, args, P, path)
        # What does not matter need not be known
        e1: smt.ExprRef | None = None
        if kind == z3.Z3_OP_AND:
            e1 = smt.If(args[0], smt.And(args[1:]), False)
        elif kind == z3.Z3_OP_OR:
            e1 = smt.If(args[0], True, smt.Or(args[1:]))
        elif kind == z3.Z3_OP_IMPLIES:
            e1 = smt.If(args[0], args[1], True)
        elif kind == z3.Z3_OP_DISTINCT and len(args) == 2 and args[0].sort() == R:
            e1 = smt.Not(args[0] == args[1])
        if e1 is not None:
            term, pf = self.option(e1, self(e1, P, path), P)
            return Lifted(
                term,
                lambda: _rewrite(P, e, e1, term)(kd.prove(smt.Eq(e, e1)), pf()),
                True,
            )
        if any(arg.sort() == R for arg in args):
            if kind not in _compare or len(args) != 2:
                raise NotImplementedError(f"cannot lift {e}")
            return self.strict(e, args, P, path, self.compare)
        return self.strict(e, args, P, path, self.congruence)

    @staticmethod
    def weaken(pf: kd.Proof, path) -> kd.Proof:
        """Add the conditions in `path` to the assumptions of `pf`."""
        for cond in path:
            p, q = pf.thm.children()
            pf = _weaken(p, cond, q)(pf)
        return pf

    @staticmethod
    def option(e, lifted: Lifted, P) -> tuple[smt.ExprRef, Callable[[], kd.Proof]]:
        """The lifted term as an option, also if it is always known."""
        term, proof, partial = lifted
        if partial:
            return term, proof
        rule = _some(e.sort(), term.sort())
        return kd.Some(term), lambda: rule(P, e, term)(proof())

    def strict(self, e, args, P, path, step) -> Lifted:
        """
        Lift `args`, and then `e` with `step` on their values. If one of them is unknown, so is `e`.
        """
        lifted = [self(arg, P, path) for arg in args]
        conds: list[smt.BoolRef] = []
        for term, _, partial in lifted:
            if partial and not any(parts(term)[0].eq(cond) for cond in conds):
                conds.append(parts(term)[0])
        Ps = [P]
        for cond in conds:
            Ps.append(smt.And(Ps[-1], cond))
        values, proofs = [], []

        def use(arg, term, proof):
            """`related(arg, parts(term)[1])`, because one of `conds` says that it is known"""
            k = next(k for k, cond in enumerate(conds) if cond.eq(parts(term)[0]))
            known = self.weaken(_last(Ps[k], conds[k]), conds[k + 1 :])
            rule = _mp(Ps[-1], conds[k], related(arg, parts(term)[1]))
            return rule(self.weaken(proof(), conds), known)

        for arg, (term, proof, partial) in zip(args, lifted):
            values.append(parts(term)[1] if partial else term)
            proofs.append(
                functools.partial(use, arg, term, proof)
                if partial
                else lambda proof=proof: self.weaken(proof(), conds)
            )
        result = step(e, values, proofs, Ps[-1], (*path, *conds))
        if not conds:
            return result
        term, proof = self.option(e, result, Ps[-1])
        rule = _bind(e.sort(), term.sort())
        for p, cond in reversed(list(zip(Ps, conds))):
            inner, inner_proof = term, proof
            term = smt.If(cond, inner, _none(inner.sort()))

            def proof(p=p, cond=cond, inner=inner, inner_proof=inner_proof):
                return rule(p, cond, e, inner)(inner_proof())

        return Lifted(term, proof, True)

    # The steps

    def ite(self, e, values, proofs, P, path) -> Lifted:
        (cond1,), (pf,) = values, proofs
        cond, u, v = e.children()
        no = smt.Not(cond)
        u1 = self(u, smt.And(P, cond), (*path, cond))
        v1 = self(v, smt.And(P, no), (*path, no))
        partial = u1.partial or v1.partial
        if partial:
            u1 = Lifted(*self.option(u, u1, smt.And(P, cond)))
            v1 = Lifted(*self.option(v, v1, smt.And(P, no)))
        rule = _if(e.sort(), u1.term.sort(), if_known if partial else related)
        return Lifted(
            smt.If(cond1, u1.term, v1.term),
            lambda: rule(P, cond, cond1, u, v, u1.term, v1.term)(
                pf(), u1.proof(), v1.proof()
            ),
            partial,
        )

    def call(self, e, values, proofs, P, path) -> Lifted:
        f, args = e.decl(), e.children()
        f1, theorem, partial = self.calls.get(f) or lift(f)
        term = f1(self.limbs, *values)
        ts = []  # the theorem has the reals next to their balls
        for arg, v in zip(args, values):
            ts += [arg, v] if arg.sort() == R else [v]
        return Lifted(
            term,
            lambda: kd.prove(
                under(P, (if_known if partial else related)(e, term)),
                by=[theorem(self.limbs, *ts), self.weaken(self.nonneg(), path)]
                + [pf() for pf in proofs],
            ),
            partial,
        )

    def compare(self, e, values, proofs, P, path) -> Lifted:
        rule = _compare[e.decl().kind()](P, *e.children(), *values)
        term = _conclusion(rule).arg(0).arg(0)
        return Lifted(term, lambda: rule(*[pf() for pf in proofs]), True)

    def congruence(self, e, values, proofs, P, path) -> Lifted:
        rule = _congruence(e.decl(), e.num_args())(P, *e.children(), *values)
        return Lifted(_conclusion(rule).arg(1), lambda: rule(*[pf() for pf in proofs]))

    def numeral(self, e, q: Fraction, P, path) -> Lifted:
        p1, q1 = big.literal(q.numerator), big.literal(q.denominator)
        by = [big.literal_eq(q.numerator), big.literal_eq(q.denominator)]
        if q.denominator == 1:
            eq = smt.Eq(e, smt.ToReal(value(p1)))
            return Lifted(Ball(p1, 0, 0), lambda: _int(P, e, p1)(kd.prove(eq, by=by)))
        eq = smt.Eq(e, smt.ToReal(value(p1)) / smt.ToReal(value(q1)))
        return Lifted(
            quot(p1, q1, self.limbs),
            lambda: _quot(P, e, p1, q1, self.limbs)(
                kd.prove(value(q1) > 0, by=by),
                kd.prove(eq, by=by),
                self.weaken(self.nonneg(), path),
            ),
        )

    def real(self, e, kind: int, args, P, path) -> Lifted:
        """Arithmetic."""

        def binary(kind, x, y) -> Lifted:
            f, eq, _ = _ops[kind]
            eq = smt.Eq(e, smt.substitute(eq, *zip(_xy, (x, y))))

            def step(e, values, proofs, P, path):
                rule = _binary[kind](P, e, x, y, *values)
                return Lifted(
                    f(*values), lambda: rule(kd.prove(eq), *[pf() for pf in proofs])
                )

            return self.strict(e, [x, y], P, path, step)

        if kind in _binary:
            # z3 terms can be n-ary: split off the last argument
            first = args[0] if len(args) == 2 else e.decl()(*args[:-1])
            return binary(kind, first, args[-1])
        if kind == z3.Z3_OP_UMINUS:

            def negate(e, values, proofs, P, path):
                rule = _neg(P, e, args[0], *values)
                return Lifted(
                    neg(*values), lambda: rule(kd.prove(e == -args[0]), proofs[0]())
                )

            return self.strict(e, args, P, path, negate)
        if kind == z3.Z3_OP_TO_REAL:

            def to_real(e, values, proofs, P, path):
                rule = _of_int(P, args[0], *values)
                return Lifted(of_int(*values), lambda: rule(proofs[0]()))

            return self.strict(e, args, P, path, to_real)
        if kind == z3.Z3_OP_DIV and (q := _numeral(args[1])):
            return binary(z3.Z3_OP_MUL, args[0], smt.RealVal(1 / q))
        if kind == z3.Z3_OP_POWER and (q := _numeral(args[1])) is not None:
            if q.denominator == 1 and q >= 2:
                x, k = args[0], int(q)
                half = x if k <= 3 else x ** (k // 2)
                rest = x if k == 2 else x ** (k - k // 2) if k > 3 else x**2
                return binary(z3.Z3_OP_MUL, half, rest)
        raise NotImplementedError(
            f"cannot lift {e}: only +, -, *, division by a numeral, powers of at least 2,"
            " If, and defined functions are supported"
        )


def _conclusion(rule: kd.Proof) -> smt.ExprRef:
    """The part of a rule after `P ->`."""
    t = rule.thm
    while smt.is_implies(t) and not t.arg(0).decl().name() == "is":
        t = t.arg(1)
    return t


_lifted: dict[smt.FuncDeclRef, tuple[smt.FuncDeclRef, kd.Proof, bool]] = {}


def lift(
    f: smt.FuncDeclRef, decreases: Callable[..., smt.ArithRef] | None = None
) -> tuple[smt.FuncDeclRef, kd.Proof, bool]:
    """
    `f` computed with balls, what it has to do with `f`, and whether it returns an option: that is
    so if `f` compares reals. The new function first takes the number of limbs after the point for
    numerals, and takes balls instead of reals.

    If `f` is recursive, this is an induction on the absolute value of an integer, by default the
    first argument. Pass another one as `decreases`, a function of the arguments.

    >>> x = smt.Real("x")
    >>> f = kd.define("lift_example", [x], x * x + 1)
    >>> f1, pf, partial = lift(f)
    >>> pf
    |= ForAll([limbs, x, x_ball],
           Implies(limbs >= 0,
                   Implies(ball.mem(x, x_ball),
                           ball.mem(lift_example(x),
                                    ball.lift_example(limbs, x_ball)))))
    """
    if f in _lifted:
        return _lifted[f]
    source = kd.definitions.code_definition(f)
    if source is None:
        raise ValueError(f"{f} has no definition")
    names = [v.decl().name().split("!")[0] for v in source.args]
    args = [smt.Const(name, v.sort()) for name, v in zip(names, source.args)]
    vs: list[smt.ExprRef] = [smt.Int("limbs")]
    for v in args:
        vs += [v, smt.Const(f"{v}_ball", Ball)] if v.sort() == R else [v]
    recursive = f in kd.utils.decls(source.body)

    def olds(vs):
        """The arguments of `f` in `vs`."""
        return [v for v in vs[1:] if v.sort() != Ball]

    def news(vs):
        """The arguments of the new function in `vs`."""
        return [v for v in vs if v.sort() != R]

    def measure(vs) -> smt.ArithRef:
        return decreases(*olds(vs)) if decreases else olds(vs)[0]

    def hyps(vs) -> list[smt.BoolRef]:
        balls = [mem(v, b) for v, b in zip(vs, vs[1:]) if b.sort() == Ball]
        return [vs[0] >= 0, *balls]

    def body(vs, P, theorem) -> Lifted:
        """The lifted body. `P` implies `hyps(vs)`."""

        def fact(q):
            return lambda: kd.prove(under(P, q))

        known = [
            (v, b, fact(mem(v, b))) for v, b in zip(vs, vs[1:]) if b.sort() == Ball
        ]
        worker = _Lift(vs[0], fact(vs[0] >= 0), known, {f: (f1, theorem, partial)})
        return worker(smt.substitute(source.body, *zip(source.args, olds(vs))), P)

    if recursive and not smt.is_int(measure(vs)):
        raise ValueError(f"lift({f}): pass an integer that decreases as `decreases=`")
    out = Ball if f.range() == R else f.range()
    for partial in (False, True):
        range_ = kd.OptionSort(out) if partial else out
        f1 = smt.Function(f"ball.{f.name()}", *[v.sort() for v in news(vs)], range_)
        lifted = body(vs, smt.BoolVal(True), None)
        if lifted.partial == partial:
            break
    f1 = kd.define(
        f1.name(), news(vs), lifted.term, decreases=measure(vs) if recursive else None
    )

    def by_body(l, vs, P, theorem) -> None:
        proof = body(vs, P, theorem).proof()
        l.auto(by=[proof, source.ax(*olds(vs)), f1.defn(*news(vs))])

    def conclusion(vs) -> smt.BoolRef:
        return (if_known if partial else related)(f(*olds(vs)), f1(*news(vs)))

    l = kd.Lemma(smt.ForAll(vs, *hyps(vs), conclusion(vs)))
    if not recursive:
        ws = l.fixes()
        l.intros()
        by_body(l, ws, smt.And(hyps(ws)), None)
    else:
        size = smt.Int("size")
        all_sizes = kd.Lemma(
            smt.ForAll(
                size, smt.ForAll(vs, measure(vs) == size, *hyps(vs), conclusion(vs))
            )
        )
        size = all_sizes.fix()
        all_sizes.induct(size, using=induct_strong)  # ty: ignore[invalid-argument-type]
        size = all_sizes.fix()
        ih = all_sizes.intro()

        def smaller(*ts) -> kd.Proof:
            """The induction hypothesis for `f1(*ts)`."""
            pf = kd.kernel.specialize([measure(ts)], ih)
            less, rest = pf.thm.arg(1).children()
            pf1 = kd.kernel.specialize(ts, rest)
            goal = smt.Implies(smt.And(ih, less), pf1.thm.arg(1))
            return kd.prove(goal, by=[pf, pf1])

        ws = all_sizes.fixes()
        all_sizes.intros()
        P = smt.And(ih, measure(ws) == size, *hyps(ws))
        by_body(all_sizes, ws, P, smaller)
        pf = all_sizes.qed()
        ws = l.fixes()
        l.auto(by=[pf(measure(ws), *ws)])
    _lifted[f] = f1, l.qed(), partial
    return _lifted[f]


def ball_decide(
    goal: smt.BoolRef, limbs: Sequence[int] = (1, 2, 4, 8, 16, 32, 64), timeout=60.0
) -> kd.Proof:
    """
    Prove a closed goal about reals by computing with balls. `limbs` are the precisions to try, in
    limbs of 31 bits. The proof rests on `native_decide`.

    >>> ball_decide(smt.RealVal("1/3") * 3 < 1)
    Traceback (most recent call last):
    ...
    ValueError: ball_decide: 1/3*3 < 1 is undecided with 64 limbs. Are two reals in it equal?
    """
    trap = None
    for k in limbs:
        P = smt.IntVal(k) >= 0
        worker = _Lift(smt.IntVal(k), lambda: kd.prove(under(P, P)), [])
        term, proof = worker.option(goal, worker(goal, P), P)
        try:
            run = native_decide(smt.And(*parts(term)), timeout=timeout)
            return kd.prove(goal, by=[proof()(kd.prove(P)), run])
        except WasmTrap as error:
            cause = error.__cause__
            interrupted = wasmtime.TrapCode.INTERRUPT
            if isinstance(cause, wasmtime.Trap) and cause.trap_code == interrupted:
                raise TimeoutError(
                    f"ball_decide: no result in {timeout}s, with {k} limbs"
                ) from None
            trap = error  # maybe a ball so wide that its exponent overflows
            continue
        except ValueError:
            pass
        try:
            native_decide(smt.Not(parts(term)[0]), timeout=timeout)
        except ValueError:
            raise ValueError(f"ball_decide: {goal} is false") from None
    raise ValueError(
        f"ball_decide: {goal} is undecided with {limbs[-1]} limbs."
        " Are two reals in it equal?"
    ) from trap
