"""Integer PyTorch programs, exported, translated, run through wasm and
compared with eager torch.

Each example is run on its export inputs and on inputs of other sizes, so the
symbolic sizes are exercised.

python -m kdrag.contrib.ndarray.pytorch.examples
"""

import time

import torch
import torch.nn.functional as F
from torch.export import Dim, export

from kdrag.contrib.ndarray.pytorch import aten

B, T, L = Dim("B"), Dim("T"), Dim("L", min=4)


def rand(*shape, lo=-3, hi=4, dtype=torch.int64):
    return torch.randint(lo, hi, shape, dtype=dtype)


class MLP(torch.nn.Module):
    """Two linear layers with integer weights held as buffers."""

    def __init__(self, dtype):
        super().__init__()
        self.register_buffer("w1", rand(8, 4, dtype=dtype))
        self.register_buffer("b1", rand(8, dtype=dtype))
        self.register_buffer("w2", rand(2, 8, dtype=dtype))

    def forward(self, x):
        return F.linear(F.relu(F.linear(x, self.w1, self.b1)), self.w2)


class HardAttention(torch.nn.Module):
    """Causal attention that attends to the best-scoring earlier position."""

    def forward(self, q, k, v):
        n = q.shape[1]
        s = q @ k.transpose(-2, -1)
        mask = torch.tril(torch.ones(n, n, dtype=torch.bool))
        s = s.masked_fill(~mask, -(10**6))
        a = s.argmax(dim=-1)
        return torch.gather(v, 1, a.unsqueeze(-1).expand(-1, -1, v.shape[-1]))


class Conv(torch.nn.Module):
    """A valid 1-D convolution written with slices."""

    def forward(self, x, w):
        k, n = w.shape[0], x.shape[1]
        return sum(w[j] * x[:, j : n - k + 1 + j] for j in range(k))


class Heads(torch.nn.Module):
    """Split channels into two heads, Gram matrix per head, sum the heads."""

    def forward(self, x):
        b, t, c = x.shape
        h = x.view(b, t, 2, c // 2).transpose(1, 2)
        return (h @ h.transpose(-1, -2)).sum(1)


class IntOps(torch.nn.Module):
    """Integer division and remainder conventions, bool sums, cumsum, cat."""

    def forward(self, a, b):
        return (
            torch.div(a, b, rounding_mode="floor"),
            torch.div(a, b, rounding_mode="trunc"),
            torch.remainder(a, b),
            torch.fmod(a, b),
            (a > 0).sum(),
            torch.cumsum(a.flip(0), 0),
            torch.cat([a, b]),
        )


class BagOfWords(torch.nn.Module):
    def __init__(self, dtype):
        super().__init__()
        self.register_buffer("table", rand(10, 3, dtype=dtype))

    def forward(self, idx):
        return F.embedding(idx, self.table).sum(1)


class Mask(torch.nn.Module):
    """A data-dependent size."""

    def forward(self, x):
        return x[x > 0], x.amax(0, keepdim=True), x.max(0)


class Overflow(torch.nn.Module):
    def forward(self, x):
        return x * x * x, x.sum()


def examples(dt):
    divisors = torch.tensor([3, -3, 2, -2, 5, -5], dtype=dt)
    return {
        "mlp": (MLP(dt), [(rand(5, 4, dtype=dt),), (rand(1, 4, dtype=dt),)], ({0: B},)),
        "hard_attention": (
            HardAttention(),
            [tuple(rand(2, 5, 3, dtype=dt) for _ in range(3))]
            + [tuple(rand(3, 7, 3, dtype=dt) for _ in range(3))],
            ({0: B, 1: T},) * 3,
        ),
        "conv": (
            Conv(),
            [
                (rand(2, 9, dtype=dt), rand(3, dtype=dt)),
                (rand(1, 4, dtype=dt), rand(3, dtype=dt)),
            ],
            ({0: B, 1: L}, None),
        ),
        "heads": (
            Heads(),
            [(rand(2, 5, 4, dtype=dt),), (rand(3, 2, 4, dtype=dt),)],
            ({0: B, 1: T},),
        ),
        "int_ops": (
            IntOps(),
            # Every sign combination of dividend and divisor, then random ones.
            [
                (torch.tensor([7, -7, -7, 7, 0, 6], dtype=dt), divisors),
                (rand(6, lo=-9, hi=9, dtype=dt), divisors),
            ],
            None,
        ),
        "bag_of_words": (
            BagOfWords(dt),
            [(rand(4, 6, lo=0, hi=10),), (rand(2, 3, lo=0, hi=10),)],
            ({0: B, 1: T},),
        ),
        "mask": (Mask(), [(rand(7, 3, dtype=dt),)], None),
        "overflow": (
            Overflow(),
            [(torch.tensor([2000, -1500, 7], dtype=dt),)]
            + [(torch.tensor([3_000_000, 7, -1], dtype=dt),)],
            None,
        ),
    }


DTYPES = {"int64": torch.int64, "int32": torch.int32}


def compare(model, prog, args) -> str:
    try:
        got, held = aten.run(prog, *args)
    except Exception as e:  # report and go on
        return f"{type(e).__name__}: {str(e).splitlines()[0][:60]}"
    want = aten.eager(model, *args)
    for g, w in zip(got, want):
        if g != w:
            print(f"    got      {g}\n    expected {w}")
    status = "ok" if got == want else "MISMATCH"
    return status + ("" if all(held) else f" asserts {held}")


def main():
    torch.manual_seed(0)
    for dtname, dt in DTYPES.items():
        for name, (model, argss, dynamic) in examples(dt).items():
            start = time.perf_counter()
            prog = aten.translate(export(model, argss[0], dynamic_shapes=dynamic))
            status = [f"{compare(model, prog, a)}{list(a[0].shape)}" for a in argss]
            elapsed = time.perf_counter() - start
            print(f"{name:15} {dtname:6} {' '.join(status)} {elapsed:.2f}s", flush=True)


if __name__ == "__main__":
    main()
