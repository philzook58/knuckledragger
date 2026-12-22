"""Recursive scanners from z3 regular expressions, proved to find the longest match.

The specification of a token is a z3 regex. Its Brzozowski derivatives give a finite automaton,
and each state becomes a tail-recursive definition

    q(s, i, best) == If(i < |s|, If(s[i] in class, q'(s, i + 1, best'), ..., best'), best')

where `best` is the end of the longest match so far and `best'` is `i` if `q` accepts. This is
the design of Verbatim (Egolf, Lasser, Fisher), a verified lexer generator; the derivatives are
also the regex matcher at the end of Software Foundations' IndProp.

`derivative` and `nullable` are not trusted: z3 has its own theory of regexes, and `Scanner`
proves each state's transitions, then the longest-match theorem by induction, against `InRe`.
"""

import re

import z3

import kdrag as kd
import kdrag.int
import kdrag.smt as smt
from kdrag.smt import And, ForAll, If, Implies, InRe, Length, Or, SubSeq, Unit

String = smt.StringSort()
Regex = smt.ReSort(String)
NONE, EPS = smt.Empty(Regex), smt.Re("")

s, t = smt.Strings("s t")
i, j, best, n = smt.Ints("i j best n")
c = smt.Const("c", smt.CharSort())


# Derivatives. The constructors simplify, which keeps the number of derivatives finite.


def alt(*rs: smt.ReRef) -> smt.ReRef:
    """The union of `rs`, as a sorted set."""
    parts, todo = {}, list(rs)
    while todo:
        r = todo.pop()
        if r.decl().kind() == z3.Z3_OP_RE_UNION:
            todo.extend(r.children())
        elif not r.eq(NONE):
            parts[r.sexpr()] = r
    rs = [parts[key] for key in sorted(parts)]
    return smt.Union(*rs) if len(rs) > 1 else rs[0] if rs else NONE


def seq(r1: smt.ReRef, r2: smt.ReRef) -> smt.ReRef:
    """`r1` then `r2`, nested to the right."""
    if r1.eq(NONE) or r2.eq(NONE):
        return NONE
    if r1.eq(EPS):
        return r2
    if r2.eq(EPS):
        return r1
    if r1.decl().kind() == z3.Z3_OP_RE_CONCAT:
        first, *rest = r1.children()
        return seq(first, seq(seqs(rest), r2))
    return smt.Concat(r1, r2)


def seqs(rs: list[smt.ReRef]) -> smt.ReRef:
    """All of `rs` in order."""
    return seq(rs[0], seqs(rs[1:])) if rs else EPS


def literal(r: smt.ReRef) -> str:
    """The string of a `Re("...")`, or one end of a `Range`."""
    text = r.as_string() if isinstance(r, smt.SeqRef) else r.arg(0).as_string()
    # as_string writes characters outside printable ASCII as \u{hex}.
    return re.sub(r"\\u\{([0-9a-f]+)\}", lambda m: chr(int(m[1], 16)), text)


def nullable(r: smt.ReRef) -> bool:
    """Does `r` match the empty string?"""
    match r.decl().kind():
        case z3.Z3_OP_SEQ_TO_RE:
            return literal(r) == ""
        case z3.Z3_OP_RE_STAR | z3.Z3_OP_RE_OPTION:
            return True
        case z3.Z3_OP_RE_UNION:
            return any(map(nullable, r.children()))
        case z3.Z3_OP_RE_CONCAT | z3.Z3_OP_RE_PLUS:
            return all(map(nullable, r.children()))
        case z3.Z3_OP_RE_RANGE | z3.Z3_OP_RE_EMPTY_SET:
            return False
    raise NotImplementedError(f"nullable: {r}")


def derivative(r: smt.ReRef, a: int) -> smt.ReRef:
    """The regex of what may follow the character `a` in a match of `r`."""
    match r.decl().kind():
        case z3.Z3_OP_RE_EMPTY_SET:
            return NONE
        case z3.Z3_OP_SEQ_TO_RE:
            text = literal(r)
            return smt.Re(text[1:]) if text and ord(text[0]) == a else NONE
        case z3.Z3_OP_RE_RANGE:
            lo, hi = map(literal, r.children())
            return EPS if ord(lo) <= a <= ord(hi) else NONE
        case z3.Z3_OP_RE_UNION:
            return alt(*(derivative(part, a) for part in r.children()))
        case z3.Z3_OP_RE_CONCAT:
            first, rest = r.arg(0), seqs(r.children()[1:])
            follow = derivative(rest, a) if nullable(first) else NONE
            return alt(seq(derivative(first, a), rest), follow)
        case z3.Z3_OP_RE_STAR:
            return seq(derivative(r.arg(0), a), r)
        case z3.Z3_OP_RE_PLUS:
            return seq(derivative(r.arg(0), a), smt.Star(r.arg(0)))
        case z3.Z3_OP_RE_OPTION:
            return derivative(r.arg(0), a)
    raise NotImplementedError(f"derivative: {r}")


def boundaries(r: smt.ReRef) -> set[int]:
    """The characters where a derivative of `r` can change."""
    match r.decl().kind():
        case z3.Z3_OP_SEQ_TO_RE:
            return {b for ch in literal(r) for b in (ord(ch), ord(ch) + 1)}
        case z3.Z3_OP_RE_RANGE:
            lo, hi = map(literal, r.children())
            return {ord(lo), ord(hi) + 1}
    return set().union(*map(boundaries, r.children()))


def transitions(r: smt.ReRef) -> list[tuple[int, int, smt.ReRef]]:
    """`(lo, hi, r')`: after a character in `lo..hi`, `r'` is left to match. Covers every Char."""
    MAX = 0x2FFFF
    starts = sorted({0} | {b for b in boundaries(r) if b <= MAX})
    result: list[tuple[int, int, smt.ReRef]] = []
    for lo, after in zip(starts, starts[1:] + [MAX + 1]):
        target = derivative(r, lo)
        if result and result[-1][2].eq(target):
            result[-1] = (result[-1][0], after - 1, target)
        else:
            result.append((lo, after - 1, target))
    return result


def in_range(c, lo: int, hi: int) -> smt.BoolRef:
    """Is the character `c` in `lo..hi`?"""
    return And(smt.CharVal(lo) <= c, c <= smt.CharVal(hi))


split = kd.prove(
    ForAll(
        [s, i, j],
        Implies(
            And(0 <= i, i < j, j <= Length(s)),
            SubSeq(s, i, j - i) == Unit(s[i]) + SubSeq(s, i + 1, j - (i + 1)),
        ),
    )
)
"""A nonempty substring is its first character and the rest."""


class Scanner:
    """`scan(s, i)` is the end of the longest match of `regex` in `s` from `i`, or -1.

    `correct` says so, about z3's `InRe`.
    """

    def __init__(self, name: str, regex: smt.ReRef):
        self.name, self.regex = name, regex
        self.explore()
        Int = smt.IntSort()
        ks = range(len(self.states))
        self.q = [smt.Function(f"{name}_{k}", String, Int, Int, Int) for k in ks]
        for k in ks:
            here = self.best(k, i, best)
            step = self.move(k, s[i], lambda m: self.q[m](s, i + 1, here), here)
            body = If(i < Length(s), step, here)
            kd.define(f"{name}_{k}", [s, i, best], body)
        self.scan = kd.define(name, [s, i], self.q[0](s, i, -1))
        # matches[k](s, i, j): state k's regex matches s[i:j]
        self.matches = [
            kd.define(
                f"{name}_{k}_matches", [s, i, j], InRe(SubSeq(s, i, j - i), regex)
            )
            for k, regex in enumerate(self.states)
        ]
        self.spec = [self.define_spec(k) for k in ks]
        self.correct = self.prove()

    def explore(self) -> None:
        """The automaton: `states` are regexes, `arrows[k]` are `(lo, hi, target)`, where
        the target is None if nothing matches."""
        self.states, self.arrows = [self.regex], []
        index = {self.regex.sexpr(): 0}
        for state in self.states:  # grows as derivatives are found
            arrows = []
            for lo, hi, target in transitions(state):
                key = target.sexpr()
                if key not in index and not target.eq(NONE):
                    index[key] = len(self.states)
                    self.states.append(target)
                arrows.append((lo, hi, index.get(key)))
            self.arrows.append(arrows)

    def best(self, k: int, i, best):
        """The end of the longest match once state `k` has been reached at `i`."""
        return i if nullable(self.states[k]) else best

    def move(self, k: int, c, go, stuck):
        """Case split on the arrows of state `k` for the character `c`."""
        result = stuck
        for lo, hi, m in reversed(self.arrows[k]):
            if m is not None:
                result = If(in_range(c, lo, hi), go(m), result)
        return result

    def targets(self, k: int) -> list[int]:
        """The states that state `k` moves to."""
        return sorted({m for _, _, m in self.arrows[k] if m is not None})

    def define_spec(self, k: int) -> smt.FuncDeclRef:
        """State `k` started at `i` returns a match or `best`, and no match `j` is longer."""
        end, matches = self.q[k](s, i, best), self.matches[k]
        found = And(i <= end, end <= Length(s), matches(s, i, end))
        longest = Implies(And(i <= j, j <= Length(s), matches(s, i, j)), j <= end)
        body = Implies(
            And(0 <= i, i <= Length(s)), And(Or(end == best, found), longest)
        )
        return kd.define(f"{self.name}_{k}_spec", [s, i, best, j], body)

    def prove_matches(self, k: int) -> tuple[kd.Proof, kd.Proof]:
        """What state `k` matches, in terms of the states it moves to: z3 checks the
        derivatives here, and regexes appear nowhere else."""
        regex, matches = self.states[k], self.matches[k]
        empty = ForAll([s, i], matches(s, i, i) == nullable(regex)).by(matches.defn)
        # One query per arrow, dead ones included: z3 is slow on all of them at once.
        accepts = InRe(Unit(c) + t, regex)
        follow = [
            ForAll(
                [c, t],
                in_range(c, lo, hi),
                accepts == (False if m is None else InRe(t, self.states[m])),
            ).by()
            for lo, hi, m in self.arrows[k]
        ]
        cons = ForAll(
            [s, i, j],
            And(0 <= i, i < j, j <= Length(s)),
            matches(s, i, j)
            == self.move(k, s[i], lambda m: self.matches[m](s, i + 1, j), False),
        ).fun(
            lambda s, i, j, goal: goal.by(
                matches.defn(s, i, j),
                split(s, i, j),
                *(lemma(s[i], SubSeq(s, i + 1, j - (i + 1))) for lemma in follow),
                *(self.matches[m].defn(s, i + 1, j) for m in self.targets(k)),
            )
        )
        return empty, cons

    def prove_state(self, k: int) -> kd.Proof:
        """The spec of state `k` from the specs of the states it moves to."""
        empty, cons = self.prove_matches(k)
        targets = self.targets(k)

        def step(s, i, best, j, goal):
            here = self.best(k, i, best)
            facts = [self.q[k].defn(s, i, best), self.spec[k].defn(s, i, best, j)]
            facts += [self.spec[m].defn(s, i + 1, here, j) for m in targets]
            # Only two ends matter: j, and the one a target returns.
            ends = [j] + [self.q[m](s, i + 1, here) for m in targets]
            facts += [empty(s, i)] + [cons(s, i, end) for end in ends]
            return goal.by(*facts)

        here = self.best(k, i, best)
        hyps = And(*(self.spec[m](s, i + 1, here, j) for m in targets))
        return ForAll([s, i, best, j], hyps, self.spec[k](s, i, best, j)).fun(step)

    def prove(self) -> kd.Proof:
        """Induction on the length of the rest of the string, for all states at once."""
        steps = [self.prove_state(k) for k in range(len(self.states))]
        specs = And(*(spec(s, i, best, j) for spec in self.spec))

        @kd.Theorem(
            ForAll(n, n >= 0, ForAll([s, i, best, j], Length(s) - i == n, specs))
        )
        def by_length(l):
            _n = l.fix()
            l.intro()
            l.induct(_n, using=kd.int.induct_nat)
            # Nothing is left: the specs at i + 1 are vacuous.
            _s, _i, _best, _j = l.fixes()
            nexts = [(_s, _i + 1, b, _j) for b in (_i, _best)]
            vacuous = [spec.defn(*args) for spec in self.spec for args in nexts]
            l.auto(by=[step(_s, _i, _best, _j) for step in steps] + vacuous)
            # One more character: the hypothesis at i + 1, for either value of best.
            l.fix()
            l.intros()
            hyp = l.ctx[-1]
            _s, _i, _best, _j = l.fixes()
            l.specialize(hyp, _s, _i + 1, _i, _j, keep=True)
            l.specialize(hyp, _s, _i + 1, _best, _j)
            l.auto(by=[step(_s, _i, _best, _j) for step in steps])

        # Unfolded, for the start state and no match so far.
        end = self.scan(s, i)
        token = lambda j: InRe(SubSeq(s, i, j - i), self.regex)  # noqa: E731
        return ForAll(
            [s, i, j],
            And(0 <= i, i <= Length(s)),
            And(
                Or(end == -1, And(i <= end, end <= Length(s), token(end))),
                Implies(And(i <= j, j <= Length(s), token(j)), j <= end),
            ),
        ).fun(
            lambda s, i, j, goal: goal.by(
                by_length(Length(s) - i),
                self.scan.defn(s, i),
                self.spec[0].defn(s, i, -1, j),
                self.matches[0].defn(s, i, j),
                self.matches[0].defn(s, i, self.q[0](s, i, -1)),
            )
        )
