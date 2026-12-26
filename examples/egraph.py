"""A small e-graph with hash-consing, whose dicts are written in place by WebAssembly.

The same source runs as Python and in wasm. The dicts are plain arrays to options in
z3, and ``mutable`` makes them hash tables.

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
    """The sum of two classes, or a variable: then ``left`` is -1."""

    left: int
    right: int


@dataclass(frozen=True)
class EGraph:
    parent: dict[int, int]
    nodes: dict[int, Node]
    ids: dict[int, int]  # the hashcons: from the key of a node
    size: int
    last: int  # the class that the last add returned


@reflect
def find(parent: dict[int, int], x: int) -> int:
    while parent[x] != x:
        x = parent[x]
    return x


@reflect
def key(left: int, right: int) -> int:
    return (left + 1) * 1048576 + right


@reflect
def add(g: EGraph, left: int, right: int) -> EGraph:
    """The class of a node, new if there is none."""
    a = left if left < 0 else find(g.parent, left)
    b = right if left < 0 else find(g.parent, right)
    k = key(a, b)
    if k in g.ids:
        return replace(g, last=find(g.parent, g.ids[k]))
    n = g.size
    return EGraph(
        g.parent | {n: n}, g.nodes | {n: Node(a, b)}, g.ids | {k: n}, n + 1, n
    )


@reflect
def union(g: EGraph, x: int, y: int) -> EGraph:
    a = find(g.parent, x)
    b = find(g.parent, y)
    return replace(g, parent=g.parent | {max(a, b): min(a, b)})


@reflect
def rebuild(g: EGraph) -> EGraph:
    """Congruence: nodes with equal children are in the same class."""
    changed = True
    while changed:
        changed = False
        for i in range(g.size):
            node = g.nodes[i]
            if node.left >= 0:
                g = add(g, node.left, node.right)
                if g.last != find(g.parent, i):
                    g = union(g, g.last, i)
                    changed = True
    return g


@reflect
def saturate(g: EGraph) -> EGraph:
    """Apply a + b = b + a and (a + b) + c = a + (b + c) until nothing is new."""
    changed = True
    while changed:
        before = g.size
        for i in range(before):
            node = g.nodes[i]
            if node.left >= 0:
                g = add(g, node.right, node.left)
                g = union(g, g.last, i)
                for j in range(before):
                    inner = g.nodes[j]
                    if inner.left >= 0 and find(g.parent, j) == find(
                        g.parent, node.left
                    ):
                        g = add(g, inner.right, node.right)
                        g = add(g, inner.left, g.last)
                        g = union(g, g.last, i)
        g = rebuild(g)
        changed = g.size != before
    return g


@reflect
def sizes(n: int) -> int:
    """10**6 times the number of nodes, plus the number of classes."""
    g = EGraph({}, {}, {}, 0, 0)
    for v in range(n):
        g = add(g, -1, v)
    total = 0
    for v in range(1, n):
        g = add(g, total, v)
        total = g.last
    g = saturate(g)
    seen: dict[int, bool] = {}
    nodes = 0
    classes = 0
    for i in range(g.size):
        node = g.nodes[i]
        a = node.left if node.left < 0 else find(g.parent, node.left)
        b = node.right if node.left < 0 else find(g.parent, node.right)
        if key(a, b) not in seen:
            seen = seen | {key(a, b): True}
            nodes += 1
        if find(g.parent, i) == i:
            classes += 1
    return nodes * 1000000 + classes


DICTS = [smt.sort_of(t) for t in (dict[int, int], dict[int, Node], dict[int, bool])]


def expected(n: int) -> int:
    return (3**n - 2 ** (n + 1) + 1 + n) * 1000000 + 2**n - 1


if __name__ == "__main__":
    n = smt.Int("n")
    run = WasmFunction([n], sizes(n), mutable=DICTS)
    for k in range(2, 7):
        assert run(k) == expected(k)
        print(k, "variables:", run(k) // 1000000, "nodes,", run(k) % 1000000, "classes")
    assert sizes(4) == expected(4)
