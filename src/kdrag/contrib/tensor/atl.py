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
operators (transpose, flatten, split, truncr) are `define`d instead, so they can stay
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
    Implies,
    IntSort,
    Ints,
    K,
    Lambda,
    Or,
    RealSort,
    RealVal,
)
import kdrag.smt as smt
from kdrag.theories.real.rseq import finsum

Z, R = IntSort(), RealSort()


def Ten(rank: int) -> smt.SortRef:
    """The sort of rank-`rank` tensors, `Int -> ... -> Int -> Real`."""
    return R if rank == 0 else ArraySort(Z, Ten(rank - 1))


def rank(s: smt.SortRef) -> int:
    return 0 if s == R else 1 + rank(s.range())


def zero(s: smt.SortRef) -> smt.ExprRef:
    """The zero tensor of sort `s`. Out-of-shape entries are this."""
    return RealVal(0) if s == R else K(Z, zero(s.range()))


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
    w = smt.Const("w", T1)
    concat = define(
        f"concat{r}", [v, n, w, m], gen(n + m, lambda i: If(i < n, v[i], w[i - n]))
    )
    return SimpleNamespace(
        transpose=transpose, flatten=flatten, split=split, truncr=truncr, concat=concat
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


class Schedule:
    """
    Rewrite a program step by step, like ATL's `reschedule. rw ... done.`

    Each step proves a local equation `e == e'` with z3 and lifts it into the program by
    congruence. z3 is poor at congruence once lambdas are involved: from `λ1 == λ2` it
    cannot conclude `f(λ1) == f(λ2)`. So congruence is proved once for fresh constants
    `x == y -> C[x] == C[y]` and then instantiated at the lambdas.
    """

    def __init__(self, prog: smt.ExprRef, assume: smt.BoolRef = smt.BoolVal(True)):
        self.start = prog
        self.prog = prog
        self.assume = assume
        self.pf = kd.kernel.prove(Implies(assume, smt.Eq(prog, prog)))

    def rw(self, lhs: smt.ExprRef, rhs: smt.ExprRef, by=[]) -> "Schedule":
        """Replace the subterm `lhs` of the program by `rhs`, proving `lhs == rhs` from `by`."""
        if not any(t.eq(lhs) for t in kd.utils.subterms(self.prog, into_binder=True)):
            raise ValueError("Schedule.rw: not a subterm of the program", lhs)
        local = prove(Implies(self.assume, smt.Eq(lhs, rhs)), by=by)
        x, y = kd.FreshVar("x", lhs.sort()), kd.FreshVar("y", lhs.sort())
        ctx = smt.substitute(self.prog, (lhs, x))
        cong = kd.kernel.prove(
            Implies(x == y, smt.Eq(ctx, smt.substitute(ctx, (x, y))))
        )
        cong = kd.kernel.instan([lhs, rhs], kd.kernel.generalize([x, y], cong))
        step = kd.kernel.compose(local, cong)
        self.prog = step.thm.arg(1).arg(1)
        # The programs are folded applications, so transitivity is first-order for z3.
        self.pf = kd.kernel.prove(
            Implies(self.assume, smt.Eq(self.start, self.prog)), by=[self.pf, step]
        )
        return self

    def qed(self) -> kd.Proof:
        return self.pf


# ATL's running example (POPL 2022, Sections 4 and 6): fuse a two-stage pipeline, then
# peel off the first iteration so the main loop has no guard.


def _pipeline_fused() -> kd.Proof:
    f = kd.FreshVar("f", Ten(1))
    n = kd.FreshVar("n", Z)
    # let buf := gen j < n. f(j) in gen i < n. [0 <= i - 1] buf[i - 1] + buf[i]
    # `let` is Python sharing. The root `truncr` keeps the program a folded application.
    buf = gen(n, lambda j: f[j])
    stage = gen(n, lambda i: guard(0 <= i - 1, buf[i - 1]) + buf[i])
    s = Schedule(truncr(n, stage), assume=n >= 1)
    # Comprehension extraction, twice: buf[i - 1] and buf[i] are f's values.
    fused = gen(n, lambda i: guard(0 <= i - 1, f[i - 1]) + f[i])
    s.rw(stage, fused)
    # Split the loop at 1.
    first = gen(1, lambda i: guard(0 <= i - 1, f[i - 1]) + f[i])
    rest = gen(n - 1, lambda i: guard(0 <= i, f[i]) + f[i + 1])
    s.rw(fused, concat(first, 1, rest, n - 1), by=[_reshapes(R).concat.defn])
    # In the main loop 0 <= i holds, so the guard goes away.
    s.rw(rest, gen(n - 1, lambda i: f[i] + f[i + 1]))
    return kd.kernel.generalize([f, n], s.qed())


pipeline_fused = _pipeline_fused()


# Chlipala's matmul example: tile the rows by 4, then interchange the inner loops and
# tile the columns by 8. The folded reshapes left in the result are layout directives.


def _matmul_tiled() -> kd.Proof:
    A, B = kd.FreshVars("A B", Ten(2))
    n, m, p = kd.FreshVars("n m p", Z)
    M = matmul(A, B, n, m, p)
    mdef = matmul.defn(A, B, n, m, p)
    cn, cm = (n + 3) / 4, (m + 7) / 8

    def cell(io, ii, j):
        x = io * 4 + ii
        return guard(x < n, sum_(p, lambda q: A[x][q] * B[q][j]))

    s = Schedule(M)
    # Introduce truncr . flatten . split around the whole matrix.
    S = split(4, M, n)
    s.rw(
        M,
        truncr(n, flatten(S, cn, 4)),
        by=[truncr_flatten_split(Ten(1))(M, n, 4), kd.prove(has_len(M, n), by=[mdef])],
    )
    # Unfold split, and extract each row M[x] from the comprehension.
    tiles = gen(cn, lambda io: gen(4, lambda ii: gen(m, lambda j: cell(io, ii, j))))
    s.rw(S, tiles, by=[_reshapes(Ten(1)).split.defn, mdef])
    # Compute j outside ii, but keep the storage order with a folded transpose.
    swapped = gen(
        cn,
        lambda io: transpose(
            gen(m, lambda j: gen(4, lambda ii: cell(io, ii, j))), m, 4
        ),
    )
    s.rw(tiles, swapped, by=[_reshapes(R).transpose.defn])

    # Tile the j loop by 8, under the io binder: prove it for a fixed io, then for all.
    def cols(io):
        return gen(m, lambda j: gen(4, lambda ii: cell(io, ii, j)))

    def tile_cols(io):
        return truncr(m, flatten(split(8, cols(io), m), cm, 8))

    io = kd.FreshVar("io", Z)
    each = prove(
        cols(io) == tile_cols(io),
        by=[
            truncr_flatten_split(Ten(1))(cols(io), m, 8),
            prove(has_len(cols(io), m)),
        ],
    )
    tiled = gen(cn, lambda io: transpose(tile_cols(io), m, 4))
    s.rw(swapped, tiled, by=[kd.kernel.generalize([io], each)])
    return kd.kernel.generalize([A, B, n, m, p], s.qed())


matmul_tiled = _matmul_tiled()
