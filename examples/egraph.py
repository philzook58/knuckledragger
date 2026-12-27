"""A small e-graph whose dicts are written in place by WebAssembly.

The same source runs as Python and in wasm. The dicts are plain arrays to options in
z3, and ``mutable`` makes them hash tables.

The design is that of egg and of congruence closure in SMT solvers. Lists are cycles in
a dict, so two of them are joined by swapping two links: the nodes in each class, for
matching, and the places each class is used, to find the nodes a union may make equal.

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
    parent: dict[int, int]  # the union-find
    nodes: dict[int, Node]
    ids: dict[int, int]  # the hashcons: the node with this key
    member: dict[int, int]  # the next node in the same class
    use: dict[int, int]  # a use of the class: 2 * node, or 2 * node + 1 on the right
    next_use: dict[int, int]  # the next use of the same class
    work: dict[int, int]  # a stack of classes that were merged into
    pending: int  # its height
    size: int
    unions: int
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
def canonical(parent: dict[int, int], node: Node) -> int:
    """The key of a node, with its classes up to date."""
    if node.left < 0:
        return key(-1, node.right)
    return key(find(parent, node.left), find(parent, node.right))


@reflect
def link(d: dict[int, int], x: int, y: int) -> dict[int, int]:
    """Join the cycles of x and y, or split them if they are in the same one."""
    after = d[x]
    return d | {x: d[y]} | {y: after}


@reflect
def add_use(g: EGraph, c: int, cell: int) -> EGraph:
    links = g.next_use | {cell: cell}
    if c in g.use:
        return replace(g, next_use=link(links, g.use[c], cell))
    return replace(g, next_use=links, use=g.use | {c: cell})


@reflect
def add(g: EGraph, left: int, right: int) -> EGraph:
    """``last`` is the node, new if there is none."""
    a = left if left < 0 else find(g.parent, left)
    b = right if left < 0 else find(g.parent, right)
    k = key(a, b)
    if k in g.ids:
        return replace(g, last=g.ids[k])
    n = g.size
    g = replace(
        g,
        parent=g.parent | {n: n},
        nodes=g.nodes | {n: Node(a, b)},
        ids=g.ids | {k: n},
        member=g.member | {n: n},
        size=n + 1,
        last=n,
    )
    if left < 0:
        return g
    return add_use(add_use(g, a, 2 * n), b, 2 * n + 1)


@reflect
def union(g: EGraph, x: int, y: int) -> EGraph:
    a = find(g.parent, x)
    b = find(g.parent, y)
    if a == b:
        return g
    root = min(a, b)
    child = max(a, b)
    g = replace(
        g,
        parent=g.parent | {child: root},
        member=link(g.member, root, child),
        work=g.work | {g.pending: root},
        pending=g.pending + 1,
        unions=g.unions + 1,
    )
    if child not in g.use:
        return g
    if root in g.use:
        return replace(g, next_use=link(g.next_use, g.use[root], g.use[child]))
    return replace(g, use=g.use | {root: g.use[child]})


@reflect
def repair(g: EGraph, c: int) -> EGraph:
    """Unite the nodes that use class c and have become equal."""
    if c not in g.use:
        return g
    first = g.use[c]
    cell = first
    going = True
    while going:
        n = cell // 2
        k = canonical(g.parent, g.nodes[n])
        if k in g.ids:
            g = union(g, g.ids[k], n)
        else:
            g = replace(g, ids=g.ids | {k: n})
        cell = g.next_use[cell]
        going = cell != first
    return g


@reflect
def rebuild(g: EGraph) -> EGraph:
    while g.pending > 0:
        c = g.work[g.pending - 1]
        g = replace(g, pending=g.pending - 1)
        if find(g.parent, c) == c:  # otherwise the class it is now in is there too
            g = repair(g, c)
    return g


@reflect
def is_current(g: EGraph, n: int) -> bool:
    """Is n not a copy of another node?"""
    return g.ids[canonical(g.parent, g.nodes[n])] == n


@reflect
def rewrite(g: EGraph, n: int, before: int) -> EGraph:
    """b + a = a + b, and c + (d + b) = (c + d) + b for each c + d in the class of a."""
    a = g.nodes[n].left
    b = g.nodes[n].right
    g = add(g, b, a)
    g = union(g, g.last, n)
    m = a
    going = True
    while going:
        if m < before and g.nodes[m].left >= 0 and is_current(g, m):
            c = g.nodes[m].left
            g = add(g, g.nodes[m].right, b)
            g = add(g, c, g.last)
            g = union(g, g.last, n)
        m = g.member[m]
        going = m != a
    return g


@reflect
def saturate(g: EGraph) -> EGraph:
    changed = True
    while changed:
        before = g.size
        unions = g.unions
        for n in range(before):
            if g.nodes[n].left >= 0 and is_current(g, n):
                g = rewrite(g, n, before)
        g = rebuild(g)
        changed = g.size != before or g.unions != unions
    return g


@reflect
def sizes(n: int) -> int:
    """10**6 times the number of nodes, plus the number of classes."""
    g = EGraph({}, {}, {}, {}, {}, {}, {}, 0, 0, 0, 0)
    for v in range(n):
        g = add(g, -1, v)
    total = 0
    for v in range(1, n):
        g = add(g, total, v)
        total = g.last
    g = saturate(g)
    nodes = 0
    classes = 0
    for i in range(g.size):
        if is_current(g, i):
            nodes += 1
        if find(g.parent, i) == i:
            classes += 1
    return nodes * 1000000 + classes


def expected(n: int) -> int:
    return (3**n - 2 ** (n + 1) + 1 + n) * 1000000 + 2**n - 1


# The hash tables have 2**20 slots.
DICTS = {smt.sort_of(t): 20 for t in (dict[int, int], dict[int, Node])}


if __name__ == "__main__":
    n = smt.Int("n")
    run = WasmFunction([n], sizes(n), mutable=DICTS)
    for k in range(2, 9):
        assert run(k) == expected(k)
        print(k, "variables:", run(k) // 1000000, "nodes,", run(k) % 1000000, "classes")
    assert sizes(4) == expected(4)
