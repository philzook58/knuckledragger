"""
A decision procedure for stream identities built from causal operations.

`bv_auto` proves `lhs == rhs` when both sides are built from variables and
`~ & | ^ + - neg`, `adc` with a literal carry-in, `<< k` with a literal `k >= 0`,
and the constants `zero`, `ones` and `one`. Any other stream subterm is treated
as an input, like a variable.

These operations make bit n of each side a Boolean function of the input bits at
n and a finite state at n: one carry per adder, one remembered bit per position
of a shift, and one bit for `one` that is True only at bit 0. So the identity
holds at every width exactly when every reachable state gives equal output bits
(Bhat, Stefanesco, Hughes and Grosser, OOPSLA 2025, decide the same fragment with
automata).

The reachable states are found by an untrusted search in Python. The kernel
then checks an induction on the bit index whose invariant says the state is one
of the reachable ones. Every solver query is ground at the bit.
"""

import itertools

import kdrag as kd
import kdrag.smt as smt
from kdrag.smt import And, BoolVal, ForAll, Implies, IntVal, Not, Or, Xor

from . import bitstream as bs


def _maj(a, b, c):
    return Or(And(a, b), And(a, c), And(b, c))


def _is(t, f) -> bool:
    return smt.is_app(t) and t.decl().eq(f)


def _expand(t, defns: list) -> smt.ExprRef:
    """Unfold `+`, `-` and negation into `adc`, recording the definition instances."""
    if not smt.is_app(t) or t.num_args() == 0:
        return t
    args = [_expand(a, defns) for a in t.children()]
    if _is(t, bs.add):
        defns.append(bs.add.defn(*t.children()))
        return bs.adc(args[0], args[1], False)
    if _is(t, bs.sub):
        defns.append(bs.sub.defn(*t.children()))
        return bs.adc(args[0], ~args[1], True)
    if _is(t, bs.neg):
        defns.append(bs.neg.defn(*t.children()))
        return bs.adc(~args[0], bs.zero, True)
    if t.sort() == bs.BitStream and any(
        _is(t, f) for f in [bs.invert, bs.and_, bs.or_, bs.xor, bs.adc, bs.shl]
    ):
        return t.decl()(*args)
    return t


class _Machine:
    """The state, inputs and bit formulas of a set of stream terms at bit n."""

    def __init__(self, n: smt.ArithRef):
        self.n = n
        self.nodes = {}  # id -> stream term with a bit lemma
        self.inputs = {}  # id -> input stream, read at bit n
        # Each state: (term at bit k as a function of k, value at bit 0, next value).
        self.states = []
        self._seen_states = set()

    def _state(self, key, at, init, nxt):
        if key not in self._seen_states:
            self._seen_states.add(key)
            self.states.append((at, init, nxt))

    def bit(self, t) -> smt.BoolRef:
        """Bit n of stream t, for n >= 0, over the state and input atoms at n."""
        n = self.n
        if t.eq(bs.zero):
            self.nodes[t.get_id()] = t
            return BoolVal(False)
        if t.eq(bs.ones):
            self.nodes[t.get_id()] = t
            return BoolVal(True)
        if t.eq(bs.one):
            self.nodes[t.get_id()] = t
            self._state("one", lambda k: bs.one[k], True, BoolVal(False))  # type: ignore[ty:not-subscriptable]
            return bs.one[n]  # type: ignore[ty:not-subscriptable]
        if _is(t, bs.invert):
            self.nodes[t.get_id()] = t
            return Not(self.bit(t.arg(0)))
        if _is(t, bs.and_) or _is(t, bs.or_) or _is(t, bs.xor):
            self.nodes[t.get_id()] = t
            op = And if _is(t, bs.and_) else Or if _is(t, bs.or_) else Xor
            return op(self.bit(t.arg(0)), self.bit(t.arg(1)))
        if _is(t, bs.adc):
            a, b, c = t.children()
            if not (smt.is_true(c) or smt.is_false(c)):
                raise ValueError(f"bv_auto needs a literal carry-in, got {c} in {t}")
            self.nodes[t.get_id()] = t
            ba, bb = self.bit(a), self.bit(b)
            s = bs.carry(n, a, b, c)
            self._state(
                ("carry", t.get_id()),
                lambda k: bs.carry(k, a, b, c),
                smt.is_true(c),
                _maj(ba, bb, s),
            )
            return Xor(Xor(ba, bb), s)
        if _is(t, bs.shl):
            a, k = t.children()
            if not smt.is_int_value(k) or k.as_long() < 0:
                raise ValueError(f"bv_auto needs a literal shift k >= 0, got {t}")
            self.nodes[t.get_id()] = t
            ba = self.bit(a)
            if k.as_long() == 0:
                return ba
            # (a << j)[n] for j = 1..k: a delay line of the bits of a.
            for j in range(1, k.as_long() + 1):
                aj = bs.shl(a, IntVal(j))
                self.nodes[aj.get_id()] = aj
                prev = ba if j == 1 else bs.shl(a, IntVal(j - 1))[n]
                self._state(("shl", a.get_id(), j), lambda m, aj=aj: aj[m], False, prev)
            return t[n]
        self.inputs[t.get_id()] = t
        return t[n]

    def lemmas(self, k) -> list[kd.Proof]:
        """The bit lemmas of every node, at bit k."""
        out = []
        for t in self.nodes.values():
            if t.eq(bs.zero):
                out.append(bs.get_zero(k))
            elif t.eq(bs.ones):
                out.append(bs.get_ones(k))
            elif t.eq(bs.one):
                out.append(bs.get_one(k))
            elif _is(t, bs.invert):
                out.append(bs.get_not(t.arg(0), k))
            elif _is(t, bs.and_):
                out.append(bs.get_and(*t.children(), k))
            elif _is(t, bs.or_):
                out.append(bs.get_or(*t.children(), k))
            elif _is(t, bs.xor):
                out.append(bs.get_xor(*t.children(), k))
            elif _is(t, bs.adc):
                out.append(bs.get_adc(*t.children(), k))
                out.append(bs.carry.defn(k, *t.children()))
            elif _is(t, bs.shl):
                out.append(bs.get_shl(*t.children(), k))
        return out


def _reachable(M: _Machine, outs):
    """Breadth-first search of the reachable states. Returns them, or a counterexample trace."""
    atoms = [at(M.n) for at, _, _ in M.states]
    ins = [t[M.n] for t in M.inputs.values()]
    nexts = [nxt for _, _, nxt in M.states]

    def ev(e, s, u):
        env = {a.get_id(): v for a, v in zip(atoms + ins, s + u)}

        def worker(e):
            if e.get_id() in env:
                return env[e.get_id()]
            if smt.is_true(e) or smt.is_false(e):
                return smt.is_true(e)
            args = [worker(a) for a in e.children()]
            if smt.is_not(e):
                return not args[0]
            if smt.is_and(e):
                return all(args)
            if smt.is_or(e):
                return any(args)
            if e.decl().name() == "xor":
                return args[0] != args[1]
            raise ValueError(f"bv_auto: unexpected bit formula {e}")

        return worker(e)

    init = tuple(init for _, init, _ in M.states)
    parent: dict[tuple, tuple | None] = {init: None}
    frontier = [init]
    while frontier:
        new = []
        for s in frontier:
            for u in itertools.product([False, True], repeat=len(ins)):
                if any(ev(lhs, s, u) != ev(rhs, s, u) for lhs, rhs in outs):
                    trace = [u]
                    while (p := parent[s]) is not None:
                        s, u0 = p
                        trace.append(u0)
                    return None, trace[::-1]
                t = tuple(ev(e, s, u) for e in nexts)
                if t not in parent:
                    parent[t] = (s, u)
                    new.append(t)
        frontier = new
    return list(parent), None


def _identity(stmt: smt.BoolRef) -> kd.Proof:
    """Prove `stmt`, which is `lhs == rhs` or `Implies(hyps, lhs == rhs)` over constants."""
    eq = stmt.arg(1) if smt.is_implies(stmt) else stmt
    if not smt.is_eq(eq) or eq.arg(0).sort() != bs.BitStream:
        raise ValueError(f"bv_auto expects an equation of streams, got {eq}")
    defns = []
    lhs, rhs = _expand(eq.arg(0), defns), _expand(eq.arg(1), defns)
    n = smt.FreshConst(smt.IntSort(), prefix="n")
    M = _Machine(n)
    outs = [(M.bit(lhs), M.bit(rhs))]
    reach, cex = _reachable(M, outs)
    if cex is not None:
        rows = ", ".join(
            f"{t} = 0b{''.join('1' if u[j] else '0' for u in reversed(cex))}"
            for j, t in enumerate(M.inputs.values())
        )
        raise ValueError(f"bv_auto: {eq} fails at width {len(cex)}: {rows}")
    assert reach is not None

    def inv(k):
        atoms = [at(k) for at, _, _ in M.states]
        if len(reach) == 2 ** len(atoms):
            return BoolVal(True)
        return Or([And([a == v for a, v in zip(atoms, s)]) for s in reach])

    # Every query below is at one bit, with the bit lemmas instantiated there.
    base = inv(IntVal(0)).by(*M.lemmas(IntVal(0)))
    step = ForAll([n], n >= 0, inv(n), inv(n + 1)).fun(
        lambda k, goal: goal.by(*M.lemmas(k), *M.lemmas(k + 1))
    )
    # Integer induction on Implies(k >= 0, inv(k)); the downward case is vacuous.
    inv_all = ForAll([n], n >= 0, inv(n)).fun(
        lambda k, goal: goal.by(
            kd.notation.induct_int(k, lambda j: Implies(j >= 0, inv(j))), base, step
        )
    )
    bits = ForAll([n], n >= 0, lhs[n] == rhs[n]).fun(  # type: ignore[ty:not-subscriptable]
        lambda k, goal: goal.by(inv_all(k), *M.lemmas(k))
    )
    tops = [_top_lemma(lhs), _top_lemma(rhs)]
    return kd.prove(
        stmt, by=[*defns, bits, bs.wf.defn, *[t for t in tops if t is not None]]
    )


def _top_lemma(t) -> kd.Proof | None:
    """The quantified bit lemma of t's head, which says t has no negative bits."""
    for f, lem in [
        (bs.invert, bs.get_not),
        (bs.and_, bs.get_and),
        (bs.or_, bs.get_or),
        (bs.xor, bs.get_xor),
        (bs.adc, bs.get_adc),
        (bs.shl, bs.get_shl),
    ]:
        if _is(t, f):
            return lem
    for c, lem in [
        (bs.zero, bs.get_zero),
        (bs.ones, bs.get_ones),
        (bs.one, bs.get_one),
    ]:
        if t.eq(c):
            return lem
    return None


def bv_auto(thm: smt.BoolRef) -> kd.Proof:
    """
    Prove a stream identity built from causal operations, at every width at once.

    `thm` is `ForAll(vs, lhs == rhs)`, possibly with hypotheses such as `wf(x)`,
    which a side that is a bare variable needs.

    >>> x, y = smt.Consts("x y", bs.BitStream)
    >>> bv_auto(ForAll([x, y], x + y == (x ^ y) + ((x & y) << 1)))
    |= ForAll([x, y], ...)
    """
    if isinstance(thm, smt.QuantifierRef) and thm.is_forall():
        # fresh xs, and |= P(xs) → ∀x. P(x)
        _, ab = kd.kernel.herb(thm)
        return kd.kernel.modus(ab, _identity(ab.thm.arg(0)))
    return _identity(thm)
