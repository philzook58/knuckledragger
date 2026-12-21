"""
ATL (A Tensor Language) in z3.

ATL (Liu, Bernstein, Chlipala, Ragan-Kelley, POPL 2022) is a pure functional array
language. A program is optimized by rewriting it with proven equations ("scheduling
rewrites") into an equal program whose shape tells a compiler how to loop and store.

Tensors here are curried arrays `Int -> Int -> ... -> Real`, which zero outside their
shape. ATL's constructs are:

- `gen(n, f)`: the comprehension `gen i < n. f(i)`, zero outside `[0, n)`.
- `guard(p, e)`: the Iverson bracket `[p] * e`.
- `sum_(n, f)`: `Σ i < n. f(i)`, with scalar bodies only.
- `e[i]`: access, which is plain `Select`.

These are Python helpers, so z3 sees `Lambda`, `If`, and `finsum` directly. The reshape
operators (transpose, flatten, split, truncr, truncl) are `define`d instead, so they can stay
folded: in ATL a folded reshape survives to the compiler as a layout directive. They are
defined once per element sort, because z3 has no usable polymorphism for them.
"""

import functools
from types import SimpleNamespace

import kdrag as kd
from kdrag import define, prove
from kdrag.smt import (
    And,
    ArraySort,
    Consts,
    ForAll,
    FreshInt,
    If,
    IntSort,
    Ints,
    K,
    Lambda,
    Or,
    RealSort,
    RealVal,
)
import kdrag.smt as smt
from kdrag.real.rseq import finsum

Z, R = IntSort(), RealSort()


def Ten(rank: int) -> smt.SortRef:
    """The sort of rank-`rank` tensors, `Int -> ... -> Int -> Real`."""
    return R if rank == 0 else ArraySort(Z, Ten(rank - 1))


def rank(s: smt.SortRef) -> int:
    if s == R:
        return 0
    assert isinstance(s, smt.ArraySortRef)
    return 1 + rank(s.range())


def zero(s: smt.SortRef) -> smt.ExprRef:
    """The zero tensor of sort `s`. Out-of-shape entries are this."""
    if s == R:
        return RealVal(0)
    assert isinstance(s, smt.ArraySortRef)
    return K(Z, zero(s.range()))


def _height(e: smt.ExprRef) -> int:
    """The largest binder height `_iN` of a `_lam` lambda inside `e`."""
    h, todo, seen = 0, [e], set()
    while todo:
        t = todo.pop()
        if t.get_id() in seen:
            continue
        seen.add(t.get_id())
        if isinstance(t, smt.QuantifierRef):
            name = t.var_name(0)
            if name.startswith("_i"):
                h = max(h, int(name[2:]))
            todo.append(t.body())
        elif smt.is_app(t):
            todo.extend(t.children())
    return h


def _lam(f) -> smt.ArrayRef:
    """
    `Lambda([i], f(i))` with a binder named by its nesting height. A lambda gets a name
    one higher than any lambda inside it, so names never capture, and building the same
    program twice gives the same term rather than an alpha-variant.
    """
    tmp = FreshInt("tmp")
    body = f(tmp)
    i = smt.Int(f"_i{_height(body) + 1}")
    return Lambda([i], smt.substitute(body, (tmp, i)))


def gen(n, f) -> smt.ArrayRef:
    """`gen i < n. f(i)`"""

    def body(i):
        e = f(i)
        return If(And(0 <= i, i < n), e, zero(e.sort()))

    return _lam(body)


def guard(p, e) -> smt.ExprRef:
    """`[p] * e`"""
    return If(p, e, zero(e.sort()))


def sum_(n, f) -> smt.ArithRef:
    """`Σ i < n. f(i)` for a scalar body."""
    return finsum(_lam(f), n)


def has_len(v, n) -> smt.BoolRef:
    """ATL's `shape v = n :: _`: `v` vanishes outside `[0, n)`."""
    i = FreshInt("i")
    return ForAll([i], Or(i < 0, i >= n), v[i] == zero(v.sort().range()))


def has_len2(v, n, m) -> smt.BoolRef:
    """ATL's `shape v = n :: m :: _`."""
    i, j = FreshInt("i"), FreshInt("j")
    z = zero(v.sort().range().range())
    return And(
        has_len(v, n),
        ForAll([i, j], And(0 <= i, i < n), Or(j < 0, j >= m), v[i][j] == z),
    )


# Reshape operators, one family per element sort `tau`.

n, m, k = Ints("n m k")


@functools.cache
def _reshapes(tau: smt.SortRef):
    T1 = ArraySort(Z, tau)
    T2 = ArraySort(Z, T1)
    r = rank(tau)
    v = smt.Const("v", T1)
    e = smt.Const("e", T2)
    transpose = define(
        f"transpose{r}", [e, n, m], gen(m, lambda x: gen(n, lambda y: e[y][x]))
    )
    flatten = define(f"flatten{r}", [e, n, m], gen(n * m, lambda i: e[i / m][i % m]))
    split = define(
        f"split{r}",
        [k, v, n],
        gen(
            (n + k - 1) / k,
            lambda io: gen(k, lambda ii: guard(io * k + ii < n, v[io * k + ii])),
        ),
    )
    truncr = define(f"truncr{r}", [n, v], gen(n, lambda i: v[i]))
    truncl = define(f"truncl{r}", [k, v, n], gen(n - k, lambda i: v[i + k]))
    w = smt.Const("w", T1)
    concat = define(
        f"concat{r}", [v, n, w, m], gen(n + m, lambda i: If(i < n, v[i], w[i - n]))
    )
    return SimpleNamespace(
        transpose=transpose,
        flatten=flatten,
        split=split,
        truncr=truncr,
        truncl=truncl,
        concat=concat,
    )


def transpose(e, n, m):
    """Swap the outer two dimensions of an `n x m x ...` tensor."""
    return _reshapes(e.sort().range().range()).transpose(e, n, m)


def flatten(e, n, m):
    """Collapse the outer two dimensions of an `n x m x ...` tensor, row by row."""
    return _reshapes(e.sort().range().range()).flatten(e, n, m)


def split(k, v, n):
    """Cut the outer dimension of length `n` into chunks of `k`, zero-padding the last."""
    return _reshapes(v.sort().range()).split(k, v, n)


def truncr(n, v):
    """Keep the first `n` entries of the outer dimension."""
    return _reshapes(v.sort().range()).truncr(n, v)


def truncl(k, v, n):
    """Drop the first `k` entries of the outer dimension, of length `n`: NumPy's `v[k:]`."""
    return _reshapes(v.sort().range()).truncl(k, v, n)


def concat(v, n, w, m):
    """Glue `v` of length `n` and `w` of length `m` along the outer dimension."""
    return _reshapes(v.sort().range()).concat(v, n, w, m)


# The dual-introduction rules (ATL Fig. 7). Read right to left, each wraps a tensor in a
# pair of reshapes; a schedule then unfolds one of them and keeps the other folded.


@functools.cache
def transpose_transpose(tau: smt.SortRef):
    """`(vᵀ)ᵀ = v`"""
    tr = _reshapes(tau).transpose
    v = smt.Const("v", ArraySort(Z, ArraySort(Z, tau)))
    return prove(
        ForAll([v, n, m], has_len2(v, n, m), transpose(transpose(v, n, m), m, n) == v),
        by=[tr.defn],
    )


@functools.cache
def split_flatten(tau: smt.SortRef):
    """`split k (flatten v) = v` when `shape v = n :: k :: _`"""
    rs = _reshapes(tau)
    v = smt.Const("v", ArraySort(Z, ArraySort(Z, tau)))
    return prove(
        ForAll(
            [v, n, k],
            k > 0,
            has_len2(v, n, k),
            split(k, flatten(v, n, k), n * k) == v,
        ),
        by=[rs.flatten.defn, rs.split.defn],
    )


@functools.cache
def truncr_flatten_split(tau: smt.SortRef):
    """`truncr n (flatten (split k v)) = v` when `shape v = n :: _`. This tiles a loop."""
    rs = _reshapes(tau)
    v = smt.Const("v", ArraySort(Z, tau))
    c = (n + k - 1) / k
    return prove(
        ForAll(
            [v, n, k],
            k > 0,
            has_len(v, n),
            truncr(n, flatten(split(k, v, n), c, k)) == v,
        ),
        by=[rs.flatten.defn, rs.split.defn, rs.truncr.defn],
    )


# Comprehension extraction, `(gen i < n. e)[j] = e[j/i]` for `0 <= j < n`, and
# `[true] * e = e` need no lemma: z3 beta-reduces and simplifies `If` itself.
# This is most of ATL's binder-context machinery.

A, B = Consts("A B", Ten(2))
p = smt.Int("p")
matmul = define(
    "matmul",
    [A, B, n, m, p],
    gen(n, lambda i: gen(m, lambda j: sum_(p, lambda q: A[i][q] * B[q][j]))),
)


# ATL's running example (POPL 2022, Sections 4 and 6): fuse a two-stage pipeline, then
# peel off the first iteration so the main loop has no guard. Each `l.eq(new, at=old)`
# is one ATL `rw`: z3 proves `old == new`, and congruence lifts it into the program.

f = smt.Const("f", Ten(1))


def _pipeline(f, n):
    # let buf := gen j < n. f(j) in gen i < n. [0 <= i - 1] buf[i - 1] + buf[i]
    buf = gen(n, lambda j: f[j])
    return gen(n, lambda i: guard(0 <= i - 1, buf[i - 1]) + buf[i])


def _peeled(f, n):
    first = gen(1, lambda i: guard(0 <= i - 1, f[i - 1]) + f[i])
    return concat(first, 1, gen(n - 1, lambda i: f[i] + f[i + 1]), n - 1)


@kd.Theorem(
    ForAll([f, n], n >= 1, truncr(n, _pipeline(f, n)) == truncr(n, _peeled(f, n)))
)
def pipeline_fused(l):
    f, n = l.fixes()
    l.intro()
    # Comprehension extraction, twice: buf[i - 1] and buf[i] are f's values.
    fused = gen(n, lambda i: guard(0 <= i - 1, f[i - 1]) + f[i])
    l.eq(fused, at=_pipeline(f, n))
    # Split the loop at 1.
    first = gen(1, lambda i: guard(0 <= i - 1, f[i - 1]) + f[i])
    rest = gen(n - 1, lambda i: guard(0 <= i, f[i]) + f[i + 1])
    l.eq(concat(first, 1, rest, n - 1), at=fused, by=[_reshapes(R).concat.defn])
    # In the main loop 0 <= i holds, so the guard goes away.
    l.eq(gen(n - 1, lambda i: f[i] + f[i + 1]), at=rest)
    l.auto()


# Chlipala's matmul example: tile the rows by 4, then interchange the inner loops and
# tile the columns by 8. The folded reshapes left in the result are layout directives.


def _cell(A, B, n, p, io, ii, j):
    x = io * 4 + ii
    return guard(x < n, sum_(p, lambda q: A[x][q] * B[q][j]))


def _cols(A, B, n, m, p, io):
    return gen(m, lambda j: gen(4, lambda ii: _cell(A, B, n, p, io, ii, j)))


def _tile_cols(A, B, n, m, p, io):
    return truncr(m, flatten(split(8, _cols(A, B, n, m, p, io), m), (m + 7) / 8, 8))


def _matmul_tiled(A, B, n, m, p):
    tiled = gen((n + 3) / 4, lambda io: transpose(_tile_cols(A, B, n, m, p, io), m, 4))
    return truncr(n, flatten(tiled, (n + 3) / 4, 4))


@kd.Theorem(
    ForAll([A, B, n, m, p], matmul(A, B, n, m, p) == _matmul_tiled(A, B, n, m, p))
)
def matmul_tiled(l):
    A, B, n, m, p = l.fixes()
    M = matmul(A, B, n, m, p)
    mdef = matmul.defn(A, B, n, m, p)
    cn = (n + 3) / 4
    # Introduce truncr . flatten . split around the whole matrix.
    S = split(4, M, n)
    l.eq(
        truncr(n, flatten(S, cn, 4)),
        at=M,
        by=[truncr_flatten_split(Ten(1))(M, n, 4), kd.prove(has_len(M, n), by=[mdef])],
    )
    # Unfold split, and extract each row M[x] from the comprehension.
    tiles = gen(
        cn, lambda io: gen(4, lambda ii: gen(m, lambda j: _cell(A, B, n, p, io, ii, j)))
    )
    l.eq(tiles, at=S, by=[_reshapes(Ten(1)).split.defn, mdef])
    # Compute j outside ii, but keep the storage order with a folded transpose.
    swapped = gen(cn, lambda io: transpose(_cols(A, B, n, m, p, io), m, 4))
    l.eq(swapped, at=tiles, by=[_reshapes(R).transpose.defn])
    # Tile the j loop by 8, under the io binder: prove it for a fixed io, then for all.

    def tile_cols(io, goal):
        cols = _cols(A, B, n, m, p, io)
        return goal.by(
            truncr_flatten_split(Ten(1))(cols, m, 8), prove(has_len(cols, m))
        )

    io = smt.Int("io")
    each = ForAll([io], _cols(A, B, n, m, p, io) == _tile_cols(A, B, n, m, p, io)).fun(
        tile_cols
    )
    tiled = gen(cn, lambda io: transpose(_tile_cols(A, B, n, m, p, io), m, 4))
    l.eq(tiled, at=swapped, by=[each])
    l.auto()
