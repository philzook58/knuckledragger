"""A small e-graph whose dicts are written in place by WebAssembly.

The same source runs as Python and in wasm. The dicts are plain arrays to options in
z3, and ``mutable`` makes them hash tables.

After microegg, https://github.com/mwillsey/microegg: a round applies the rules to the
nodes there were at its start. Then ``rebuild`` makes the nodes canonical, in passes over
all of them until no two are equal, and lists the nodes of each class for the next round.

It saturates ``x1 + ... + xn`` with commutativity and associativity. Then there is a
class for every nonempty set of variables, 2**n - 1, and a node for every ordered split
of one in two, besides the variables: 3**n - 2**(n+1) + 1 + n.
"""

from dataclasses import dataclass, replace

import kdrag.smt as smt
from kdrag.contrib.reflect2 import reflect
from kdrag.contrib.wasm import WasmFunction


@dataclass(frozen=True)
class Node:
    """The sum of two classes, or variable number ``right``: then ``left`` is -1."""

    left: int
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
    last: int  # the node that the last add returned


@reflect
def find(parent: dict[int, int], x: int) -> int:
    while parent[x] != x:
        x = parent[x]
    return x


@reflect
def key(left: int, right: int) -> int:
    return (left + 1) * 1048576 + right


@reflect
def union(parent: dict[int, int], x: int, y: int) -> dict[int, int]:
    a = find(parent, x)
    b = find(parent, y)
    if a == b:
        return parent
    return parent | {max(a, b): min(a, b)}


@reflect
def add(g: EGraph, left: int, right: int) -> EGraph:
    """``last`` is the node, new if there is none."""
    a = left if left < 0 else find(g.parent, left)
    b = right if left < 0 else find(g.parent, right)
    k = key(a, b)
    if k in g.ids:
        return replace(g, last=g.ids[k])
    n = g.size
    return replace(
        g,
        parent=g.parent | {n: n},
        nodes=g.nodes | {n: Node(a, b)},
        ids=g.ids | {k: n},
        size=n + 1,
        live=g.live | {g.count: n},
        count=g.count + 1,
        last=n,
    )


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
            b = node.right if node.left < 0 else find(parent, node.right)
            k = key(a, b)
            if k in ids and ids[k] != n:  # a copy: drop it
                if find(parent, n) != find(parent, ids[k]):
                    parent = union(parent, n, ids[k])
                    changed = True
            else:
                ids = ids | {k: n}
                nodes = nodes | {n: Node(a, b)}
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
    return EGraph(
        parent, nodes, ids, g.size, live, count, classes, first, after, g.last
    )


@reflect
def rewrite(g: EGraph, n: int) -> EGraph:
    """b + a = a + b, and c + (d + b) = (c + d) + b for each c + d in the class of a."""
    a = g.nodes[n].left
    b = g.nodes[n].right
    g = add(g, b, a)
    g = replace(g, parent=union(g.parent, g.last, n))
    m = g.first[a]
    while m >= 0:
        c = g.nodes[m].left
        if c >= 0:
            g = add(g, g.nodes[m].right, b)
            g = add(g, c, g.last)
            g = replace(g, parent=union(g.parent, g.last, n))
        m = g.after[m]
    return g


@reflect
def saturate(g: EGraph) -> EGraph:
    """Until a round changes neither the number of nodes nor of classes."""
    g = rebuild(g)
    changed = True
    while changed:
        old = g
        for i in range(old.count):
            n = g.live[i]
            if g.nodes[n].left >= 0:
                g = rewrite(g, n)
        g = rebuild(g)
        changed = g.count != old.count or g.classes != old.classes
    return g


@reflect
def sizes(n: int) -> int:
    """10**6 times the number of nodes, plus the number of classes."""
    g = EGraph({}, {}, {}, 0, {}, 0, 0, {}, {}, 0)
    for v in range(n):
        g = add(g, -1, v)
    total = 0
    for v in range(1, n):
        g = add(g, total, v)
        total = g.last
    g = saturate(g)
    return g.count * 1000000 + g.classes


def expected(n: int) -> int:
    return (3**n - 2 ** (n + 1) + 1 + n) * 1000000 + 2**n - 1


# The hash tables have 2**20 slots.
DICTS = {smt.sort_of(t): 20 for t in (dict[int, int], dict[int, Node])}


if __name__ == "__main__":
    n = smt.Int("n")
    run = WasmFunction([n], sizes(n), mutable=DICTS)
    for k in range(2, 11):
        assert run(k) == expected(k)
        print(k, "variables:", run(k) // 1000000, "nodes,", run(k) % 1000000, "classes")
    assert sizes(4) == expected(4)
