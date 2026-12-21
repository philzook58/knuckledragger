"""NumPy laws about arrays with symbolic dimensions.

A law about arrays of every rank is a Python function of the rank returning
its proof at that rank. Moving indices around is one z3 call. Reductions are
folds (``tensor.folds``), whose laws are proved once by induction and then
instantiated at the lambdas in a goal: z3 does not find higher-order instances.

``python -m kdrag.contrib.ndarray.laws`` proves them at a few ranks, with timings.
"""

import time

import kdrag as kd
import kdrag.int  # noqa: F401  (induction on Int)
import kdrag.smt as smt
from kdrag.smt import And, ForAll, Implies, Lambda
from kdrag.contrib.ndarray import tensor
from kdrag.contrib.ndarray.frontend import NumPy, ndarray
from kdrag.contrib.ndarray.tensor import BoolSort, IntSort, Tensor, in_box

fsum = tensor.folds(IntSort)["sum"]
argmax = tensor.folds(IntSort)["argmax"]
count = tensor.folds(BoolSort)["count"]
f, g = smt.Consts("f g", smt.ArraySort(IntSort, IntSort))
p = smt.Const("p", smt.ArraySort(IntSort, BoolSort))
n, m, d, k, c = smt.Ints("n m d k c")


@kd.Theorem(
    ForAll([f, g, n], fsum(Lambda(k, f[k] + g[k]), n) == fsum(f, n) + fsum(g, n))
)
def sum_add_distrib(l):
    f, g, n = l.fixes()
    l.induct(n)
    l.auto(by=[fsum.defn])
    l.auto(by=[fsum.defn])
    l.auto(by=[fsum.defn])


@kd.Theorem(
    ForAll([f, g, n], ForAll(k, 0 <= k, k < n, f[k] == g[k]), fsum(f, n) == fsum(g, n))
)
def sum_congr(l):
    f, g, n = l.fixes()
    l.induct(n)
    l.auto(by=[fsum.defn])
    l.auto(by=[fsum.defn])
    l.auto(by=[fsum.defn])


@kd.Theorem(ForAll([f, n], 1 <= n, And(0 <= argmax(f, n), argmax(f, n) < n)))
def argmax_range(l):
    f, n = l.fixes()
    l.induct(n)
    l.auto(by=[argmax.defn])
    l.auto(by=[argmax.defn])
    l.auto(by=[argmax.defn])


@kd.Theorem(ForAll([f, n], 1 <= n, f[argmax(f, n)] >= f[0]))
def argmax_ge(l):
    f, n = l.fixes()
    l.induct(n)
    l.auto(by=[argmax.defn])
    l.auto(by=[argmax.defn])
    l.auto(by=[argmax.defn])


@kd.Theorem(
    ForAll(
        [f, g, n],
        ForAll(k, 0 <= k, k < n, f[k] == g[k]),
        argmax(f, n) == argmax(g, n),
    )
)
def argmax_congr(l):
    f, g, n = l.fixes()
    l.induct(n)
    l.auto(by=[argmax.defn])
    l.auto(by=[argmax.defn])
    l.auto(by=[argmax.defn, argmax_range])


@kd.Theorem(
    ForAll(
        [f, m, d],
        0 <= d,
        1 <= m,
        ForAll(k, m <= k, k < m + d, f[k] <= f[argmax(f, m)]),
        argmax(f, m + d) == argmax(f, m),
    )
)
def argmax_tail(l):
    """Entries after ``m`` that do not beat the maximum so far do not move it."""
    f, m, d = l.fixes()
    l.intro()
    # Induction on the number d of entries after m.
    l.induct(d, using=kdrag.int.induct_nat)
    l.auto()
    d = l.fix()
    l.intros()
    l.auto(by=[argmax.defn(f, m + d + 1)])


@kd.Theorem(
    ForAll(
        [f, c, n, m],
        1 <= m,
        m <= n,
        ForAll(k, m <= k, k < n, f[k] == c),
        f[0] >= c,
        argmax(f, n) == argmax(f, m),
    )
)
def argmax_masked(l):
    """Entries from ``m`` on all equal to a value ``f[0]`` reaches do not count."""
    f, c, n, m = l.fixes()
    l.intros()
    l.auto(by=[argmax_tail(f, m, n - m), argmax_ge(f, m)])


@kd.Theorem(ForAll([p, n], 0 <= n, And(0 <= count(p, n), count(p, n) <= n)))
def count_le(l):
    p, n = l.fixes()
    l.induct(n)
    l.auto(by=[count.defn])
    l.auto(by=[count.defn])
    l.auto(by=[count.defn])


def subterms(t: smt.ExprRef, decl: smt.FuncDeclRef) -> list[smt.ExprRef]:
    """The distinct applications of ``decl`` in ``t`` outside binders, left to right."""
    out = []

    def worker(e):
        if smt.is_quantifier(e):
            return
        if e.decl() == decl and not any(e.eq(x) for x in out):
            out.append(e)
        for child in e.children():
            worker(child)

    worker(t)
    return out


def array(name: str, shape) -> ndarray:
    """An ``Int`` array with data ``name`` and dimensions ``shape``."""
    data = smt.Const(name, tensor.data_sort(len(shape), IntSort))
    return ndarray(NumPy(), Tensor(tuple(shape), data, IntSort))


def dims(name: str, rank: int) -> list[smt.ArithRef]:
    return [smt.Int(f"{name}{i}") for i in range(rank)]


def has_shape(a: ndarray) -> smt.BoolRef:
    """The data of ``a`` is zero outside its box, as every operation leaves it."""
    if not a.ndim:
        return smt.BoolVal(True)
    ix = dims("i", a.ndim)
    return ForAll(ix, Implies(smt.Not(in_box(a.shape, ix)), a.v.get(ix) == 0))


def transpose_transpose(rank: int) -> kd.Proof:
    """``a.T.T == a``."""
    ns = dims("n", rank)
    a = array("a", ns)
    return kd.prove(
        ForAll([a.v.data, *ns], Implies(has_shape(a), a.T.T.v.data == a.v.data))
    )


def add_comm(rank: int) -> kd.Proof:
    """``a + b == b + a``, with ``b`` broadcast along the first axis of ``a``."""
    ns = dims("n", rank)
    a, b = array("a", ns), array("b", ns[1:])
    return kd.prove(ForAll([a.v.data, b.v.data, *ns], (a + b).v.data == (b + a).v.data))


def sum_add_distrib_axis(rank: int, axis: int) -> kd.Proof:
    """``(a + b).sum(axis) == a.sum(axis) + b.sum(axis)``."""
    ns = dims("n", rank)
    a, b = array("a", ns), array("b", ns)
    lhs, rhs = (a + b).sum(axis), a.sum(axis) + b.sum(axis)
    l = kd.Lemma(ForAll([a.v.data, b.v.data, *ns], lhs.v.data == rhs.v.data))
    l.fixes()
    if rank > 1:
        l.ext()
        l.fixes()
    # The sums over a + b, over a's row and over b's row.
    s_ab, s_a, s_b = subterms(l.top_goal().goal, fsum)
    rows = Lambda(k, s_a.arg(0)[k] + s_b.arg(0)[k])
    n = s_ab.arg(1)
    l.auto(
        by=[sum_congr(s_ab.arg(0), rows, n), sum_add_distrib(s_a.arg(0), s_b.arg(0), n)]
    )
    return l.qed()


def transpose_matmul() -> kd.Proof:
    """``(a @ b).T == b.T @ a.T``."""
    n0, n1, m = smt.Ints("n0 n1 m")
    a, b = array("a", (n0, n1)), array("b", (n1, m))
    l = kd.Lemma(
        ForAll([a.v.data, b.v.data, n0, n1, m], (a @ b).T.v.data == (b.T @ a.T).v.data)
    )
    l.fixes()
    l.ext()
    l.fixes()
    # Both sides sum a[i, k] * b[k, j] over k, under different guards.
    s1, s2 = subterms(l.top_goal().goal, fsum)
    l.auto(by=[sum_congr(s1.arg(0), s2.arg(0), s1.arg(1))])
    return l.qed()


def reshape_reshape(m: int, n: int) -> kd.Proof:
    """``a.reshape(n, m).reshape(m, n) == a`` for an ``m`` by ``n`` array."""
    a = array("a", (smt.IntVal(m), smt.IntVal(n)))
    lhs = a.reshape(n, m).reshape(m, n)
    return kd.prove(ForAll([a.v.data], Implies(has_shape(a), lhs.v.data == a.v.data)))


def _timed(name, thunk):
    start = time.perf_counter()
    thunk()
    print(f"{name:30} {1e3 * (time.perf_counter() - start):6.0f} ms", flush=True)


if __name__ == "__main__":
    for rank in range(5):
        _timed(f"transpose_transpose({rank})", lambda: transpose_transpose(rank))
    for rank in range(1, 5):
        _timed(f"add_comm({rank})", lambda: add_comm(rank))
    for rank in range(1, 4):
        for axis in range(rank):
            _timed(
                f"sum_add_distrib_axis({rank}, {axis})",
                lambda: sum_add_distrib_axis(rank, axis),
            )
    _timed("transpose_matmul()", transpose_matmul)
    _timed("reshape_reshape(3, 4)", lambda: reshape_reshape(3, 4))
