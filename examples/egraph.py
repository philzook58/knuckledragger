"""A small e-graph whose dicts are written in place by WebAssembly.

The same source runs as Python and in wasm. The dicts are plain arrays to options in
z3, and ``mutable`` makes them hash tables.

After microegg, https://github.com/mwillsey/microegg: a round applies the rules to the
nodes there were at its start. Then ``rebuild`` makes the nodes canonical, in passes over
all of them until no two are equal, and lists the nodes of each class for the next round.

``search`` is the matcher of Lean's ``grind``: a stack of choices, each with the patterns
still to match and what the variables are so far. These are immutable, so going back to
an earlier choice costs nothing. It only reads the lists made by ``rebuild``, so a match
can be applied at once.

A node has two children or none. Other terms can be curried.
"""

from dataclasses import dataclass, replace

import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.wasm import WasmFunction


@dataclass(frozen=True)
class Node:
    op: int
    left: int  # a class, or -1
    right: int


@dataclass(frozen=True)
class EGraph:
    parent: dict[int, int]  # the union-find. A node's number is also its class
    nodes: dict[int, Node]
    ids: dict[int, int]  # the hashcons: the node with this key
    size: int  # how many nodes were ever made
    live: dict[int, int]  # the nodes that are not copies of another, from 0
    count: int  # how many those are
    classes: int  # how many classes, as of the last rebuild
    first: dict[int, int]  # a node in the class, as of the last rebuild
    after: dict[int, int]  # the next node in the same class, or -1


@dataclass(frozen=True)
class Var:
    var: int


@dataclass(frozen=True)
class Const:
    name: int


@dataclass(frozen=True)
class App:
    head: int
    a: "Pattern"
    b: "Pattern"


type Pattern = Var | Const | App


@dataclass(frozen=True)
class Rule:
    """The variables of ``rhs`` have to be in ``lhs``."""

    lhs: Pattern
    rhs: Pattern


@dataclass(frozen=True)
class Unbound:
    pass


@dataclass(frozen=True)
class Bind:
    var: int
    cls: int
    others: "Subst"


type Subst = Unbound | Bind


@dataclass(frozen=True)
class Matched:
    pass


@dataclass(frozen=True)
class Goal:
    """``pattern`` still has to match the class ``cls``."""

    pattern: Pattern
    cls: int
    rest: "Goals"


type Goals = Matched | Goal


@dataclass(frozen=True)
class NoChoice:
    pass


@dataclass(frozen=True)
class Choice:
    goals: Goals
    subst: Subst
    more: "Choices"


type Choices = NoChoice | Choice


@reflect
def find(parent: dict[int, int], x: int) -> int:
    while parent[x] != x:
        x = parent[x]
    return x


@reflect
def key(op: int, left: int, right: int) -> int:
    """Different for different nodes, if there are fewer than 2**21."""
    return (op * 2097152 + left + 1) * 2097152 + right + 1


@reflect
def add(g: EGraph, op: int, left: int, right: int) -> tuple[EGraph, int]:
    """The node, new if there is none."""
    a = left if left < 0 else find(g.parent, left)
    b = right if right < 0 else find(g.parent, right)
    k = key(op, a, b)
    if k in g.ids:
        return g, g.ids[k]
    n = g.size
    new = replace(
        g,
        parent=g.parent | {n: n},
        nodes=g.nodes | {n: Node(op, a, b)},
        ids=g.ids | {k: n},
        size=n + 1,
        live=g.live | {g.count: n},
        count=g.count + 1,
    )
    return new, n


@reflect
def rebuild(g: EGraph) -> EGraph:
    parent = g.parent
    nodes = g.nodes
    ids = g.ids
    live = g.live
    count = g.count
    changed = True
    while changed:
        changed = False
        kept = 0
        for i in range(count):
            n = live[i]
            node = nodes[n]
            a = node.left if node.left < 0 else find(parent, node.left)
            b = node.right if node.right < 0 else find(parent, node.right)
            k = key(node.op, a, b)
            if k in ids and ids[k] != n:  # a copy: drop it
                c = find(parent, n)
                d = find(parent, ids[k])
                if c != d:
                    parent = parent | {max(c, d): min(c, d)}
                    changed = True
            else:
                ids = ids | {k: n}
                nodes = nodes | {n: Node(node.op, a, b)}
                live = live | {kept: n}
                kept += 1
        count = kept
    for n in range(g.size):
        # A parent is smaller, so it already points to its root.
        parent = parent | {n: parent[parent[n]]}
    first: dict[int, int] = {}
    after: dict[int, int] = {}
    classes = 0
    for i in range(count):
        n = live[i]
        c = parent[n]
        if c not in first:
            classes += 1
        after = after | {n: first[c] if c in first else -1}
        first = first | {c: n}
    return EGraph(parent, nodes, ids, g.size, live, count, classes, first, after)


@reflect
def lookup(subst: Subst, var: int) -> int:
    match subst:
        case Unbound():
            return -1
        case Bind(v, c, others):
            return c if v == var else lookup(others, var)


@reflect
def instantiate(p: Pattern, g: EGraph, subst: Subst) -> tuple[EGraph, int]:
    match p:
        case Var(v):
            return g, lookup(subst, v)
        case Const(op):
            return add(g, op, -1, -1)
        case App(op, p1, p2):
            g1, left = instantiate(p1, g, subst)
            g2, right = instantiate(p2, g1, subst)
            return add(g2, op, left, right)


@reflect
def search(g: EGraph, rule: Rule, root: int) -> EGraph:
    """Unite ``root`` with the right side for each match of the left side in it."""
    goals: Goals = Goal(rule.lhs, root, Matched())
    subst: Subst = Unbound()
    choices: Choices = NoChoice()
    while True:
        done = False  # with this choice
        match goals:
            case Matched():
                done = True
                g, new = instantiate(rule.rhs, g, subst)
                c = find(g.parent, new)
                d = find(g.parent, root)
                if c != d:
                    g = replace(g, parent=g.parent | {max(c, d): min(c, d)})
            case Goal(p, c, rest):
                match p:
                    case Var(v):
                        old = lookup(subst, v)
                        goals = rest
                        if old < 0:
                            subst = Bind(v, c, subst)
                        else:
                            done = old != c
                    case Const(op):
                        done = True
                        n = g.first[c]
                        while n >= 0:
                            if g.nodes[n].op == op and g.nodes[n].left < 0:
                                choices = Choice(rest, subst, choices)
                            n = g.after[n]
                    case App(op, p1, p2):
                        done = True
                        n = g.first[c]
                        while n >= 0:
                            node = g.nodes[n]
                            if node.op == op and node.left >= 0:
                                lefts = Goal(p1, node.left, Goal(p2, node.right, rest))
                                choices = Choice(lefts, subst, choices)
                            n = g.after[n]
        if done:
            match choices:
                case NoChoice():
                    break
                case Choice(next_goals, next_subst, more):
                    goals = next_goals
                    subst = next_subst
                    choices = more
    return g


@reflect
def saturate(g: EGraph, rules: list[Rule]) -> EGraph:
    """Until a round changes neither the number of nodes nor of classes."""
    g = rebuild(g)
    changed = True
    while changed:
        old = g
        for rule in rules:
            for c in range(old.size):
                if c in g.first:
                    g = search(g, rule, c)
        g = rebuild(g)
        changed = g.count != old.count or g.classes != old.classes
    return g


@reflect
def sizes(n: int, rules: list[Rule]) -> int:
    """Saturate x1 + ... + xn. 10**6 times the number of nodes, plus that of classes."""
    g, total = add(EGraph({}, {}, {}, 0, {}, 0, 0, {}, {}), 1, -1, -1)
    for v in range(2, n + 1):
        g, x = add(g, v, -1, -1)
        g, total = add(g, 0, total, x)
    g = saturate(g, rules)
    return g.count * 1000000 + g.classes


def plus(a: Pattern, b: Pattern) -> Pattern:
    return App(0, a, b)


x, y, z = Var(0), Var(1), Var(2)
AC = [
    Rule(plus(x, y), plus(y, x)),
    Rule(plus(plus(x, y), z), plus(x, plus(y, z))),
]
ACI = [*AC, Rule(x, plus(x, x))]


def expected_ac(n: int) -> int:
    """A class for each nonempty set of variables. A sum splits one in two."""
    return (3**n - 2 ** (n + 1) + 1 + n) * 1000000 + 2**n - 1


def expected_aci(n: int) -> int:
    """The same classes, but the two parts of a sum can overlap."""
    return (4**n - 2 ** (n + 1) + 1 + n) * 1000000 + 2**n - 1


# The hash tables have 2**20 slots.
DICTS = {smt.sort_of(t): 20 for t in (dict[int, int], dict[int, Node])}


if __name__ == "__main__":
    n = smt.Int("n")
    for rules, expected, most in [(AC, expected_ac, 9), (ACI, expected_aci, 5)]:
        run = WasmFunction([n], sizes(n, rules), mutable=DICTS)
        for k in range(2, most + 1):
            assert run(k) == expected(k)
            nodes, classes = divmod(run(k), 1000000)
            print(k, "variables:", nodes, "nodes,", classes, "classes")
        assert sizes(3, rules) == expected(3)
