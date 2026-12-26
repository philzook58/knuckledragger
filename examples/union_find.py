"""Union-find on an ordinary array, proved correct and compiled to update in place.

The parent array is a plain ``Array(BitVec(16), BitVec(16))``, so z3 reasons about
it with its array theory. ``mutable=[UF]`` makes wasm write it in place.

A parent counts only if it is smaller, so ``find`` terminates on every array and
the proofs need no invariant. The array that is ``0xFFFF`` everywhere has only roots.
"""

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.wasm import WasmFunction
from kdrag.int import induct_nat_strong
from kdrag.smt import ULE, ULT, And, BV2Int, Extract, ForAll, If, Implies, Or, Store

Id = smt.BitVecSort(16)
UF = smt.ArraySort(Id, Id)
p = smt.Const("p", UF)
a, b, r, u, v, w, x, y, z = smt.Consts("a b r u v w x y z", Id)

find = smt.Function("uf_find", UF, Id, Id)
find = kd.define("uf_find", [p, x], If(ULT(p[x], x), find(p, p[x]), x), decreases=x)

# Point everything on the path from x at the root r.
compress = smt.Function("uf_compress", UF, Id, Id, UF)
compress = kd.define(
    "uf_compress",
    [p, x, r],
    If(ULT(p[x], x), compress(Store(p, x, r), p[x], r), p),
    decreases=x,
)

# The smaller root becomes the parent of the other.
link = kd.define(
    "uf_link",
    [p, a, b],
    If(ULT(b, a), Store(p, a, b), If(ULT(a, b), Store(p, b, a), p)),
)
# The second find reads the array the first compress wrote. ``find(p, y)`` is equal,
# but p is an old version by then: it traps if the path from x was over 256 long.
_a = find(p, x)
_q = compress(p, x, _a)
_b = find(_q, y)
union = kd.define("uf_union", [p, x, y], link(compress(_q, y, _b), _a, _b))
empty = smt.K(Id, smt.BitVecVal(0xFFFF, 16))


# Strong induction on Id, from strong induction on the naturals. z3 needs seconds
# for the order lemma on 16 bits and milliseconds on 8.


def _halves(e):
    return Extract(15, 8, e), Extract(7, 0, e)


c, d = smt.BitVecs("c d", 8)
_lt8 = kd.prove(ForAll([c, d], ULT(c, d) == (BV2Int(c) < BV2Int(d))))
_split = kd.prove(
    ForAll(x, BV2Int(x) == 256 * BV2Int(_halves(x)[0]) + BV2Int(_halves(x)[1]))
)


@ForAll([x, y], ULT(x, y) == (BV2Int(x) < BV2Int(y))).fun
def lt_iff(x, y, goal):
    (xh, xl), (yh, yl) = _halves(x), _halves(y)
    lex = kd.prove(ULT(x, y) == Or(ULT(xh, yh), And(xh == yh, ULT(xl, yl))))
    return goal.by(lex, _split(x), _split(y), _lt8(xh, yh), _lt8(xl, yl))


P = smt.Array("P", Id, smt.BoolSort())
n = smt.Int("n")


@kd.Theorem(ForAll(P, ForAll(v, ForAll(w, ULT(w, v), P[w]), P[v]), ForAll(z, P[z])))
def induct_id(l):
    P = l.fix()
    l.intros()
    z = l.fix()
    # P holds at every v with BV2Int(v) == n, by strong induction on n
    l.have(ForAll(n, n >= 0, ForAll(v, BV2Int(v) == n, P[v])))
    n0 = l.fix()
    l.intros()
    l.induct(n0, using=induct_nat_strong)
    l.fix()
    l.intros()
    l.intros()
    v0 = l.fix()
    l.intros()
    l.apply(0)
    w0 = l.fix()
    l.intros()
    l.specialize(3, BV2Int(w0))  # the induction hypothesis
    l.auto(by=[lt_iff(w0, v0)])
    l.auto()  # n0 >= 0
    # so it holds at z
    l.specialize(-1, BV2Int(z))
    l.auto()


def induct(x, P):
    """``induct_id`` for ``l.induct(x, using=induct)``."""
    step = ForAll(v, ForAll(w, ULT(w, v), P(w)), P(v))
    return kd.prove(Implies(step, P(x)), by=[induct_id(P)])


@kd.Theorem(ForAll([p, x], And(ULE(find(p, x), x), find(p, find(p, x)) == find(p, x))))
def find_root(l):
    """find gives a root, no larger than where it started."""
    p, x = l.fixes()
    l.induct(x, using=induct)
    l.auto(by=[find.defn])


@kd.Theorem(ForAll([p, x, z], find(Store(p, x, find(p, x)), z) == find(p, z)))
def find_shortcut(l):
    """Pointing one element at its root changes no root."""
    p, x, z = l.fixes()
    l.induct(z, using=induct)
    l.auto(by=[find.defn, find_root])


@kd.Theorem(
    ForAll(x, ForAll([p, z], find(compress(p, x, find(p, x)), z) == find(p, z)))
)
def find_compress(l):
    """Neither does compressing a path."""
    x = l.fix()
    l.induct(x, using=induct)
    x = l.fix()
    l.intros()
    p, z = l.fixes()
    # after one step: compress(q, p[x], root) for q = Store(p, x, root),
    # and root is still the root of p[x] in q
    root = find(p, x)
    l.specialize(0, p[x])
    l.auto(
        by=[
            compress.defn(p, x, root),
            find.defn(p, x),
            find_shortcut(p, x, p[x]),
            find_shortcut(p, x, z),
        ]
    )


def smaller(a, b):
    return If(ULT(a, b), a, b)


@kd.Theorem(
    ForAll(
        [p, a, b, z],
        And(find(p, a) == a, find(p, b) == b),
        find(link(p, a, b), z)
        == If(Or(find(p, z) == a, find(p, z) == b), smaller(a, b), find(p, z)),
    )
)
def find_link(l):
    p, a, b, z = l.fixes()
    l.intros()
    l.induct(z, using=induct)
    l.auto(by=[find.defn, link.defn])


@kd.Theorem(
    ForAll(
        [p, x, y, z],
        find(union(p, x, y), z)
        == If(
            Or(find(p, z) == find(p, x), find(p, z) == find(p, y)),
            smaller(find(p, x), find(p, y)),
            find(p, z),
        ),
    )
)
def find_union(l):
    """union merges the classes of x and y and leaves the others alone."""
    p, x, y, z = l.fixes()
    a = find(p, x)
    q = compress(p, x, a)
    b = find(q, y)
    # every root is the same in q, and in qq = compress(q, y, b)
    in_q = kd.prove(ForAll(w, find(q, w) == find(p, w)), by=[find_compress(x)])
    qq = compress(q, y, b)
    in_qq = kd.prove(ForAll(w, find(qq, w) == find(p, w)), by=[find_compress(y), in_q])
    l.auto(
        by=[
            union.defn(p, x, y),
            find_link(qq, a, b, z),
            in_q(y),
            *(in_qq(e) for e in [a, b, z]),
            find_root(p, x),
            find_root(p, y),
        ]
    )


find_empty = kd.prove(ForAll(x, find(empty, x) == x), by=[find.defn])


# A program: n unions of pseudorandom pairs, then count the roots.

BV32 = smt.BitVecSort(32)
seed, k, count = smt.Consts("seed k count", BV32)

unions = smt.Function("uf_unions", UF, BV32, BV32, UF)
unions = kd.define(
    "uf_unions",
    [p, seed, k],
    If(
        k == 0,
        p,
        unions(
            union(p, Extract(31, 16, seed), Extract(17, 2, seed)),
            seed * 1664525 + 1013904223,
            k - 1,
        ),
    ),
    decreases=k,
)

roots = smt.Function("uf_roots", UF, Id, BV32, BV32)
roots = kd.define(
    "uf_roots",
    [p, x, count],
    If(
        x == 0,
        count + 1,
        roots(p, x - 1, If(ULT(p[x], x), count, count + 1)),
    ),
    decreases=x,
)

chain = smt.Function("uf_chain", UF, Id, UF)
chain = kd.define(
    "uf_chain", [p, x], If(x == 0, p, chain(union(p, x, x - 1), x - 1)), decreases=x
)

components = WasmFunction([k], roots(unions(empty, 1, k), 0xFFFF, 0), mutable=[UF])


def components_python(k: int) -> int:
    """The same count, by an ordinary union-find."""
    parent = list(range(1 << 16))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    seed = 1
    for _ in range(k):
        parent[find(seed >> 16)] = find((seed >> 2) & 0xFFFF)
        seed = (seed * 1664525 + 1013904223) % (1 << 32)
    return sum(parent[x] == x for x in range(1 << 16))


if __name__ == "__main__":
    for k in [0, 1, 1000, 50_000, 200_000]:
        assert components(k) == components_python(k)
        print(k, "unions leave", components(k), "components")

    # x -> x - 1 -> ... -> 0 is the longest path, and this union compresses it
    deep = WasmFunction(
        [x], roots(union(chain(empty, x), x, 0), 0xFFFF, 0), mutable=[UF]
    )
    assert deep(-1) == 1  # 0xFFFF
