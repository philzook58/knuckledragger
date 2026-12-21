"""Theorems about exported PyTorch programs.

Each model from ``examples`` is exported with symbolic sizes and
translated by ``aten``. A theorem quantifies over the sizes, the inputs and
the weights, which are placeholders of the exported graph.

python -m kdrag.contrib.ndarray.pytorch.laws
"""

import itertools
import time

import torch
from torch.export import export

import kdrag as kd
import kdrag.rewrite
import kdrag.smt as smt
from kdrag.smt import And, ForAll
from kdrag.contrib.ndarray.laws import (
    argmax,
    argmax_congr,
    argmax_masked,
    argmax_range,
    count,
    count_le,
    fsum,
    subterms,
    sum_congr,
)
from kdrag.contrib.ndarray.pytorch import aten
from kdrag.contrib.ndarray.tensor import Tensor
from kdrag.contrib.ndarray.pytorch.examples import B, T, HardAttention, Mask, MLP, rand

k = smt.Int("k")


def ground(e: smt.ExprRef) -> smt.ExprRef:
    """Unfold the folds in ``e``, whose lengths are literals, until none remain."""
    for _ in range(100):
        e1 = smt.simplify(kdrag.rewrite.unfold(e, [argmax, fsum, count]))
        if e1.eq(e):
            return e
        e = e1
    raise ValueError("a fold over a symbolic length")


# The models.


def mlp_batch_independent() -> kd.Proof:
    """Row ``i`` of the MLP on a batch of ``n`` rows is the MLP on row ``i``
    alone, for every ``n`` and all weights."""
    model = MLP(torch.int64)
    prog = aten.translate(export(model, (rand(5, 4),), dynamic_shapes=({0: B},)))
    (out,) = prog.outputs
    x = prog.inputs["x"]
    (nb,) = prog.dims.values()
    i, j, a, c = smt.Ints("i j a c")
    row = smt.Lambda([a, c], x.get((i, c)))  # x[i:i+1]
    single = smt.substitute(out.data, (nb, smt.IntVal(1)), (x.data, row))
    single = Tensor(out.shape, single, out.dtype)
    ws = [t.data for t in prog.inputs.values()]
    l = kd.Lemma(
        ForAll(ws + [nb, i, j], 0 <= i, i < nb, out.get((i, j)) == single.get((0, j)))
    )
    l.fixes()
    l.intros()
    # Both sides sum over the hidden units; so do their summands, over the
    # input features, one layer down.
    s1, s2 = subterms(l.top_goal().goal, fsum)
    h = smt.Int("h")
    l.have(ForAll(h, 0 <= h, h < s1.arg(1), s1.arg(0)[h] == s2.arg(0)[h]))
    with l:
        h = l.fix()
        l.intros()
        inner = [subterms(smt.substitute_body(s.arg(0), h), fsum)[0] for s in (s1, s2)]
        l.auto(by=[sum_congr(inner[0].arg(0), inner[1].arg(0), inner[0].arg(1))])
    l.auto(by=[sum_congr(s1.arg(0), s2.arg(0), s1.arg(1))])
    return l.qed()


FILL = -(10**6)  # HardAttention's masked_fill value


def attention() -> aten.Program:
    args = tuple(rand(2, 5, 3) for _ in range(3))
    dynamic = ({0: B, 1: T},) * 3
    return aten.translate(export(HardAttention(), args, dynamic_shapes=dynamic))


def hard_attention_causal() -> kd.Proof:
    """Output position ``t`` depends only on positions ``<= t`` of ``q, k, v``,
    provided ``t``'s score against position 0 is not below the fill value."""
    prog = attention()
    q, k_, v = (prog.inputs[name] for name in "qkv")
    (out,) = prog.outputs
    q2, k2, v2 = (
        Tensor(x.shape, smt.Const(x.data.decl().name() + "2", x.data.sort()), x.dtype)
        for x in (q, k_, v)
    )
    other = smt.substitute(
        out.data, (q.data, q2.data), (k_.data, k2.data), (v.data, v2.data)
    )
    other = Tensor(out.shape, other, out.dtype)
    nb, nt = q.shape[:2]
    b, t, c, j = smt.Ints("b t c j")
    agree = ForAll(
        [j, c],
        0 <= j,
        j <= t,
        And(
            q.get((b, j, c)) == q2.get((b, j, c)),
            k_.get((b, j, c)) == k2.get((b, j, c)),
            v.get((b, j, c)) == v2.get((b, j, c)),
        ),
    )
    score0 = sum(q.get((b, t, e)) * k_.get((b, 0, e)) for e in range(3))
    l = kd.Lemma(
        ForAll(
            [q.data, k_.data, v.data, q2.data, k2.data, v2.data, nb, nt, b, t, c],
            0 <= b,
            b < nb,
            0 <= t,
            t < nt,
            agree,
            score0 >= FILL,
            out.get((b, t, c)) == other.get((b, t, c)),
        )
    )
    *_, t, c = l.fixes()
    l.intros()
    # Each side reads v at the argmax of its masked score row.
    a1, a2 = subterms(l.top_goal().goal, argmax)
    r1, r2, nt_ = a1.arg(0), a2.arg(0), a1.arg(1)
    # Up to t the rows agree: each entry is a score sum over the same values.
    l.have(ForAll(k, 0 <= k, k < t + 1, r1[k] == r2[k]))
    with l:
        k1 = l.fix()
        l.intros()
        (s1,), (s2,) = (subterms(smt.substitute_body(r, k1), fsum) for r in (r1, r2))
        l.auto(by=[sum_congr(s1.arg(0), s2.arg(0), s1.arg(1))])
    # Position 0 reaches the fill value: the hypothesis, in both rows.
    l.have(r1[0] >= FILL, by=[fsum.defn])
    l.have(r2[0] >= FILL, by=[])
    for a, r in [(a1, r1), (a2, r2)]:
        # Past t the row is the fill value, so only the first t + 1 entries count.
        l.have(ForAll(k, t + 1 <= k, k < nt_, r[k] == FILL), by=[])
        l.have(smt.Eq(a, argmax(r, t + 1)), by=[argmax_masked(r, FILL, nt_, t + 1)])
    # So both read v at the same position, which is at most t.
    l.have(argmax(r1, t + 1) == argmax(r2, t + 1), by=[argmax_congr(r1, r2, t + 1)])
    l.auto(by=[argmax_range(r1, t + 1)])
    return l.qed()


def hard_attention_leak():
    """Without the score hypothesis, inputs with ``B = 1, T = 2`` where
    ``v[0, 1, c] := w`` changes output position 0, found by z3."""
    prog = attention()
    q, k_, v = (prog.inputs[name] for name in "qkv")
    (out,) = prog.outputs
    c, w = smt.Ints("c w")
    sizes = [(q.shape[0], smt.IntVal(1)), (q.shape[1], smt.IntVal(2))]
    before = ground(smt.substitute(out.get((0, 0, c)), *sizes))
    v2 = smt.Store(v.data, 0, 1, c, w)
    after = ground(smt.substitute(out.get((0, 0, c)), *sizes, (v.data, v2)))
    s = smt.Solver()
    s.add(before != after)
    assert s.check() == smt.sat
    model = s.model()

    def value(x):
        return model.eval(x, model_completion=True).as_long()

    def tensor(a):
        ix = itertools.product(range(1), range(2), range(3))
        return torch.tensor([value(a[i]) for i in ix]).reshape(1, 2, 3)

    return tuple(tensor(x.data) for x in (q, k_, v)), value(c), value(w)


def mask_asserts() -> kd.Proof:
    """torch's run-time checks on the data-dependent size of ``x[x > 0]``."""
    prog = aten.translate(export(Mask(), (rand(7, 3),)))
    l = kd.Lemma(ForAll([prog.inputs["x"].data], And(prog.asserts)))
    l.fix()
    counts = subterms(l.top_goal().goal, count)
    l.auto(by=[count_le(c.arg(0), c.arg(1)) for c in counts])
    return l.qed()


def timed(name, thunk):
    t = time.perf_counter()
    thunk()
    print(f"{name:25} proved {1e3 * (time.perf_counter() - t):.0f} ms", flush=True)


if __name__ == "__main__":
    torch.manual_seed(0)
    timed("mlp_batch_independent", mlp_batch_independent)
    timed("hard_attention_causal", hard_attention_causal)
    timed("mask_asserts", mask_asserts)
    (q, k_, v), c, w = hard_attention_leak()
    v2 = v.clone()
    v2[0, 1, c] = w
    model = HardAttention()
    print("leak: q", q.tolist(), "k", k_.tolist())
    print(f"  out[0, 0] = {model(q, k_, v)[0, 0].tolist()}", end="")
    print(f", after v[0, 1, {c}] := {w}: {model(q, k_, v2)[0, 0].tolist()}")
