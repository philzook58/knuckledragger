"""``torch.export`` programs as static-rank tensors.

``torch.export`` traces a model with the rank of every tensor fixed and its
sizes symbolic (``SymInt``), and ``run_decompositions`` lowers the graph to
core ATen: functional (no views, no in-place updates) and a few dozen ops.
That is the discipline of ``contrib.ndarray.tensor``, so each node becomes a
``Tensor``:

- a placeholder (user input, parameter, buffer) is an array constant, and a
  size symbol (``s0``, or ``u0`` for a data-dependent size) a z3 ``Int``;
- the output dtype is torch's, read from the node, so torch's type
  promotion is inherited rather than re-implemented;
- each node's shape is checked against torch's symbolic shape;
- ``range_constraints`` become hypotheses and ``_assert_scalar`` nodes
  obligations.

Element sorts are as in ``tensor``: ``int64`` is ``Int`` (wasm traps where
torch wraps), narrower integers are bitvectors (exact), ``bool`` is ``Bool``.
Floating-point dtypes are rejected.
"""

import math
import operator
from dataclasses import dataclass

import sympy
import torch

import kdrag.smt as smt
from kdrag.contrib.ndarray import tensor
from kdrag.contrib.ndarray.evaluate import Module, closed, evaluate_tensor
from kdrag.contrib.ndarray.tensor import (
    BoolSort,
    IntSort,
    Tensor,
    broadcast_index,
    cast,
    data_sort,
    floordiv,
    fold,
    maximum,
    minimum,
    mod,
    normalize_index,
    normalize_slice,
    simp,
    tabulate,
    to_index,
)

aten = torch.ops.aten

SORTS = {
    torch.int64: IntSort,
    torch.int32: smt.BitVecSort(32),
    torch.int16: smt.BitVecSort(16),
    torch.int8: smt.BitVecSort(8),
    torch.bool: BoolSort,
}


def sort_of(dtype: torch.dtype) -> smt.SortRef:
    if dtype not in SORTS:
        raise NotImplementedError(f"{dtype}: only signed integer and bool tensors")
    return SORTS[dtype]


_RELATIONS = {
    "GreaterThan": operator.ge,
    "StrictGreaterThan": operator.gt,
    "LessThan": operator.le,
    "StrictLessThan": operator.lt,
    "Equality": operator.eq,
    "Unequality": operator.ne,
}


def from_sympy(e, env: dict[str, smt.ExprRef]) -> smt.ExprRef:
    """A size expression of torch's ``ShapeEnv`` as a z3 term."""
    if isinstance(e, int) or e.is_Integer:
        return smt.IntVal(int(e))
    if e.is_Symbol:
        return env[str(e)]
    if e in (sympy.true, sympy.false):
        return smt.BoolVal(bool(e))
    name = type(e).__name__
    args = [from_sympy(a, env) for a in e.args]
    if name == "Add":
        return sum(args[1:], args[0])
    if name == "Mul":
        return math.prod(args[1:], start=args[0])
    if name == "FloorDiv":
        return floordiv(*args)
    if name in ("Mod", "PythonMod"):
        return mod(*args)
    if name in _RELATIONS:
        return _RELATIONS[name](*args)
    if name in ("And", "Or", "Not"):
        return getattr(smt, name)(*args)
    raise NotImplementedError(f"size expression {e} ({name})")


def truncdiv(a, b):
    """``torch.div(rounding_mode="trunc")``: rounds toward zero."""
    if isinstance(a.sort(), smt.BitVecSortRef):
        return a / b  # bvsdiv
    q = smt.If(a >= 0, a, -a) / smt.If(b >= 0, b, -b)
    return smt.If((a >= 0) == (b >= 0), q, -q)


def truncmod(a, b):
    """``torch.fmod``: the sign of the dividend."""
    if isinstance(a.sort(), smt.BitVecSortRef):
        return smt.SRem(a, b)
    return a - b * truncdiv(a, b)


def _const(v, sort) -> Tensor:
    return Tensor((), cast(v, sort), sort)


def _as(x, sort) -> Tensor:
    """A tensor or Python scalar operand, computed in ``sort``."""
    if not isinstance(x, Tensor):
        return _const(x, sort)
    if x.dtype == sort:
        return x
    return tensor.pointwise(lambda v: cast(v, sort), sort, x)


def _common(xs) -> smt.SortRef:
    """The sort of a comparison: the widest tensor sort; Python scalars adopt it."""
    sorts = [x.dtype for x in xs if isinstance(x, Tensor)]
    if IntSort in sorts:
        return IntSort
    bvs = [s for s in sorts if isinstance(s, smt.BitVecSortRef)]
    if bvs:
        return max(bvs, key=lambda s: s.size())
    if all(isinstance(x, bool) or isinstance(x, Tensor) for x in xs):
        return BoolSort
    return IntSort


def contract(a: Tensor, b: Tensor) -> Tensor:
    """``(..., n, k) @ (..., k, m)`` with equal batch dimensions."""

    def entry(ix):
        j = smt.FreshConst(IntSort, prefix="j")
        row = smt.Lambda(j, a.get(ix[:-1] + (j,)) * b.get(ix[:-2] + (j, ix[-1])))
        return fold("sum", row, a.shape[-1])

    return tabulate(a.shape[:-1] + b.shape[-1:], a.dtype, entry)


def reduce_axes(kind, a: Tensor, dims, keepdim: bool) -> Tensor:
    r = len(a.shape)
    dims = sorted({d % r for d in dims} if dims else range(r))
    for d in reversed(dims):
        a = tensor.reduce(kind, a, d)
    if keepdim:
        for d in dims:
            a = tensor.expand_dims(a, d)
    return a


@dataclass
class Program:
    """A translated ``ExportedProgram``.

    ``inputs`` are the placeholders, ``dims`` the size symbols, ``hyps`` the
    range constraints, ``asserts`` torch's runtime assertions.
    """

    ep: torch.export.ExportedProgram
    inputs: dict[str, Tensor]
    dims: dict[str, smt.ExprRef]
    hyps: list[smt.BoolRef]
    asserts: list[smt.BoolRef]
    outputs: list[Tensor]


class Translator:
    def __init__(self, ep: torch.export.ExportedProgram):
        self.ep = ep
        self.env: dict[str, smt.ExprRef] = {}  # size symbols
        self.vals: dict[str, object] = {}  # node values
        self.inputs: dict[str, Tensor] = {}
        self.asserts: list[smt.BoolRef] = []
        self.unbacked: set[str] = set()

    def size(self, d) -> smt.ArithRef:
        if isinstance(d, int):
            return smt.IntVal(d)
        e = from_sympy(d.node.expr, self.env)
        assert isinstance(e, smt.ArithRef), (d, e)
        return e

    def bind(self, node, t: Tensor | None = None):
        """Name the bare size symbols of ``node``: a fresh ``Int`` for an input,
        the computed dimension for a data-dependent size."""
        for k, d in enumerate(node.meta["val"].shape):
            if not (isinstance(d, torch.SymInt) and d.node.expr.is_Symbol):
                continue
            name = str(d.node.expr)
            if name in self.env:
                continue
            if t is None:
                self.env[name] = smt.Int(name)
            else:
                self.env[name] = t.shape[k]
                self.unbacked.add(name)

    def hyps(self) -> list[smt.BoolRef]:
        """Ranges of the input sizes. A data-dependent size's range is not a
        hypothesis: torch asserts it at run time, an obligation here."""
        out = []
        for sym, r in self.ep.range_constraints.items():
            if str(sym) not in self.env or str(sym) in self.unbacked:
                continue
            x = self.env[str(sym)]
            if r.lower.is_Integer:
                out.append(int(r.lower) <= x)
            if r.upper.is_Integer:
                out.append(x <= int(r.upper))
        return out

    def check_shape(self, node, t: Tensor):
        """``t`` has torch's shape for ``node``, under the hypotheses."""
        want = [self.size(d) for d in node.meta["val"].shape]
        assert len(want) == len(t.shape), (node.name, t.shape, want)
        for ours, theirs in zip(t.shape, want):
            if smt.is_true(simp(ours == theirs)):
                continue
            s = smt.Solver()
            s.set("timeout", 1000)
            s.add(self.hyps() + self.asserts + [ours != theirs])
            if s.check() != smt.unsat:
                raise AssertionError(f"{node.name}: shape {t.shape}, torch says {want}")

    def arg(self, a):
        if isinstance(a, torch.fx.Node):
            return self.vals[a.name]
        if isinstance(a, (list, tuple)):
            return [self.arg(x) for x in a]
        return a

    def run(self) -> Program:
        for node in self.ep.graph.nodes:
            if node.op == "placeholder":
                self.bind(node)
                val = node.meta["val"]
                shape = tuple(self.size(d) for d in val.shape)
                sort = sort_of(val.dtype)
                t = Tensor(
                    shape, smt.Const(node.name, data_sort(len(shape), sort)), sort
                )
                self.vals[node.name] = self.inputs[node.name] = t
            elif node.op == "call_function":
                args = [self.arg(a) for a in node.args]
                kwargs = {k: self.arg(v) for k, v in node.kwargs.items()}
                if node.target not in OPS:
                    raise NotImplementedError(f"{node.target} (node {node.name})")
                v = OPS[node.target](self, node, *args, **kwargs)
                if isinstance(v, Tensor):
                    self.bind(node, v)
                    self.check_shape(node, v)
                self.vals[node.name] = v
            elif node.op == "output":
                outputs = [self.arg(a) for a in node.args[0]]
        return Program(
            self.ep, self.inputs, self.env, self.hyps(), self.asserts, outputs
        )


def translate(ep: torch.export.ExportedProgram) -> Program:
    return Translator(ep.run_decompositions()).run()


# Ops. Each takes the translator, the node, then the node's arguments.


def out_sort(node) -> smt.SortRef:
    return sort_of(node.meta["val"].dtype)


def elementwise(f):
    """Operands cast to torch's result dtype, then ``f`` entrywise."""
    return lambda tr, node, *xs: tensor.pointwise(
        f, out_sort(node), *[_as(x, out_sort(node)) for x in xs]
    )


def compare(f):
    def op(tr, node, *xs):
        sort = _common(xs)
        return tensor.pointwise(f, BoolSort, *[_as(x, sort) for x in xs])

    return op


def add(tr, node, x, y, alpha=1):
    s = out_sort(node)
    return tensor.pointwise(
        lambda a, b: a + cast(alpha, s) * b, s, _as(x, s), _as(y, s)
    )


def sub(tr, node, x, y, alpha=1):
    s = out_sort(node)
    return tensor.pointwise(
        lambda a, b: a - cast(alpha, s) * b, s, _as(x, s), _as(y, s)
    )


def div(tr, node, x, y, rounding_mode=None):
    if rounding_mode is None:
        raise NotImplementedError("true division returns floats")
    f = floordiv if rounding_mode == "floor" else truncdiv
    return elementwise(f)(tr, node, x, y)


def clamp(tr, node, x, lo=None, hi=None):
    s = out_sort(node)
    x = _as(x, s)
    if lo is not None:
        x = tensor.pointwise(maximum, s, x, _as(lo, s))
    if hi is not None:
        x = tensor.pointwise(minimum, s, x, _as(hi, s))
    return x


def where(tr, node, c, x, y):
    s = out_sort(node)
    return tensor.pointwise(smt.If, s, _as(c, BoolSort), _as(x, s), _as(y, s))


def bitwise_not(tr, node, x):
    f = smt.Not if x.dtype == BoolSort else (lambda v: -v - 1)
    return tensor.pointwise(f, x.dtype, x)


def to_copy(tr, node, x, **kwargs):
    return _as(x, out_sort(node))


def identity(tr, node, x, *args, **kwargs):
    return x


def permute(tr, node, x, dims):
    return tensor.transpose(x, [d % len(x.shape) for d in dims])


def view(tr, node, x, shape):
    shape = [smt.IntVal(d) if isinstance(d, int) else d for d in shape]
    if any(smt.is_int_value(d) and d.as_long() == -1 for d in shape):
        known = math.prod(
            [d for d in shape if not (smt.is_int_value(d) and d.as_long() == -1)],
            start=smt.IntVal(1),
        )
        missing = simp(tensor.size(x) / known)
        shape = [
            missing if smt.is_int_value(d) and d.as_long() == -1 else d for d in shape
        ]
    return tensor.reshape(x, [simp(d) for d in shape])


def _int(d):
    return smt.IntVal(d) if isinstance(d, int) else d


def expand(tr, node, x, sizes):
    pad = len(sizes) - len(x.shape)
    shape = [
        x.shape[k - pad] if isinstance(d, int) and d == -1 else _int(d)
        for k, d in enumerate(sizes)
    ]
    return tabulate(shape, x.dtype, lambda ix: x.get(broadcast_index(x.shape, ix)))


def unsqueeze(tr, node, x, dim):
    return tensor.expand_dims(x, dim % (len(x.shape) + 1))


def squeeze(tr, node, x, dims=None):
    r = len(x.shape)
    dims = range(r) if dims is None else [dims] if isinstance(dims, int) else dims
    for d in sorted((d % r for d in dims), reverse=True):
        n = x.shape[d]
        if isinstance(n, smt.IntNumRef) and n.as_long() == 1:
            x = tensor.take(x, d, smt.IntVal(0))
    return x


def slice_(tr, node, x, dim=0, start=None, end=None, step=1):
    dim %= len(x.shape)
    start, step, length = normalize_slice(x.shape[dim], slice(start, end, step))
    return tensor.slice_axis(x, dim, start, step, length)


def select(tr, node, x, dim, index):
    dim %= len(x.shape)
    return tensor.take(x, dim, normalize_index(x.shape[dim], index))


def cat(tr, node, xs, dim=0):
    s = out_sort(node)
    out = _as(xs[0], s)
    dim %= len(out.shape)
    for x in xs[1:]:
        out = tensor.concat(out, _as(x, s), dim)
    return out


def flip(tr, node, x, dims):
    for d in dims:
        d %= len(x.shape)
        n = x.shape[d]
        x = tensor.slice_axis(x, d, simp(n - 1), -1, n)
    return x


def index(tr, node, x, indices):
    if len(indices) != 1:
        raise NotImplementedError("indexing by more than one tensor")
    (i,) = indices
    if i.dtype == BoolSort:
        if len(i.shape) != len(x.shape):
            raise NotImplementedError("a boolean mask of lower rank")
        return tensor.compress(
            tensor.reshape(x, [tensor.size(x)]), tensor.reshape(i, [tensor.size(i)])
        )
    return tensor.gather(x, i)


def gather(tr, node, x, dim, idx, sparse_grad=False):
    dim %= len(x.shape)
    return tabulate(
        idx.shape,
        x.dtype,
        lambda ix: x.get(ix[:dim] + (to_index(idx.get(ix)),) + ix[dim + 1 :]),
    )


def embedding(tr, node, weight, idx, *args):
    r = len(idx.shape)
    return tabulate(
        idx.shape + weight.shape[1:],
        weight.dtype,
        lambda ix: weight.get((to_index(idx.get(ix[:r])),) + ix[r:]),
    )


def addmm(tr, node, bias, a, b, beta=1, alpha=1):
    s = out_sort(node)
    return tensor.pointwise(
        lambda c, p: cast(beta, s) * c + cast(alpha, s) * p,
        s,
        _as(bias, s),
        contract(a, b),
    )


def sum_(tr, node, x, dims=None, keepdim=False, dtype=None):
    return reduce_axes("sum", _as(x, out_sort(node)), dims, keepdim)


def amax(kind):
    return lambda tr, node, x, dims=(), keepdim=False: reduce_axes(
        kind, x, dims, keepdim
    )


def argmax(kind):
    def op(tr, node, x, dim=None, keepdim=False):
        if dim is None:
            x, dim = tensor.reshape(x, [tensor.size(x)]), 0
        out = tensor.reduce(kind, x, dim % len(x.shape))
        return tensor.expand_dims(out, dim % len(x.shape)) if keepdim else out

    return op


def max_dim(kind):
    def op(tr, node, x, dim, keepdim=False):
        args = (tr, node, x, dim, keepdim)
        return (amax(kind)(tr, node, x, [dim], keepdim), argmax("arg" + kind)(*args))

    return op


def cumsum(tr, node, x, dim, dtype=None):
    return tensor.cumsum(_as(x, out_sort(node)), dim % len(x.shape))


def full(tr, node, size, value, **kwargs):
    s = out_sort(node)
    return tensor.full([_int(d) for d in size], cast(value, s), s)


def scalar_tensor(tr, node, value, **kwargs):
    return _const(value, out_sort(node))


def arange(tr, node, start, end=None, step=1, **kwargs):
    if end is None:
        start, end = 0, start
    start, end = _int(start), _int(end)
    assert isinstance(step, int) and step > 0
    n = simp(smt.If(end > start, (end - start + step - 1) / step, 0))
    s = out_sort(node)
    return tabulate((n,), s, lambda ix: cast(start + step * ix[0], s))


def assert_scalar(tr, node, cond, msg):
    tr.asserts.append(cond)


def sym(f):
    """An operation on sizes, which may be Python ints."""
    return lambda tr, node, *args: f(*map(_int, args))


OPS = {
    aten.add.Tensor: add,
    aten.add.Scalar: add,
    aten.sub.Tensor: sub,
    aten.sub.Scalar: sub,
    aten.mul.Tensor: elementwise(operator.mul),
    aten.mul.Scalar: elementwise(operator.mul),
    aten.neg.default: elementwise(operator.neg),
    aten.abs.default: elementwise(lambda v: smt.If(v < 0, -v, v)),
    aten.relu.default: elementwise(lambda v: maximum(v, cast(0, v.sort()))),
    aten.maximum.default: elementwise(maximum),
    aten.minimum.default: elementwise(minimum),
    aten.clamp.default: clamp,
    aten.where.self: where,
    aten.div.Tensor_mode: div,
    aten.div.Scalar_mode: div,
    aten.remainder.Tensor: elementwise(mod),
    aten.remainder.Scalar: elementwise(mod),
    aten.fmod.Tensor: elementwise(truncmod),
    aten.fmod.Scalar: elementwise(truncmod),
    aten.eq.Tensor: compare(operator.eq),
    aten.eq.Scalar: compare(operator.eq),
    aten.ne.Tensor: compare(operator.ne),
    aten.ne.Scalar: compare(operator.ne),
    aten.lt.Tensor: compare(operator.lt),
    aten.lt.Scalar: compare(operator.lt),
    aten.le.Tensor: compare(operator.le),
    aten.le.Scalar: compare(operator.le),
    aten.gt.Tensor: compare(operator.gt),
    aten.gt.Scalar: compare(operator.gt),
    aten.ge.Tensor: compare(operator.ge),
    aten.ge.Scalar: compare(operator.ge),
    aten.logical_and.default: compare(smt.And),
    aten.logical_or.default: compare(smt.Or),
    aten.logical_not.default: lambda tr, node, x: tensor.pointwise(
        smt.Not, BoolSort, _as(x, BoolSort)
    ),
    aten.bitwise_not.default: bitwise_not,
    aten._to_copy.default: to_copy,
    aten.clone.default: identity,
    aten.alias.default: identity,
    aten.permute.default: permute,
    aten.view.default: view,
    aten._unsafe_view.default: view,
    aten.reshape.default: view,
    aten.expand.default: expand,
    aten.unsqueeze.default: unsqueeze,
    aten.squeeze.dim: squeeze,
    aten.squeeze.dims: squeeze,
    aten.slice.Tensor: slice_,
    aten.select.int: select,
    aten.cat.default: cat,
    aten.flip.default: flip,
    aten.index.Tensor: index,
    aten.gather.default: gather,
    aten.embedding.default: embedding,
    aten.mm.default: lambda tr, node, a, b: contract(a, b),
    aten.bmm.default: lambda tr, node, a, b: contract(a, b),
    aten.addmm.default: addmm,
    aten.sum.dim_IntList: sum_,
    aten.sum.default: sum_,
    aten.amax.default: amax("max"),
    aten.amin.default: amax("min"),
    aten.argmax.default: argmax("argmax"),
    aten.argmin.default: argmax("argmin"),
    aten.max.dim: max_dim("max"),
    aten.min.dim: max_dim("min"),
    aten.cumsum.default: cumsum,
    aten.full.default: full,
    aten.scalar_tensor.default: scalar_tensor,
    aten.arange.start_step: arange,
    aten.arange.default: arange,
    aten.sym_size.int: lambda tr, node, x, dim: x.shape[dim],
    aten._assert_scalar.default: assert_scalar,
    operator.getitem: lambda tr, node, xs, k: xs[k],
    operator.add: sym(operator.add),
    operator.sub: sym(operator.sub),
    operator.mul: sym(operator.mul),
    operator.floordiv: sym(floordiv),
    operator.mod: sym(mod),
    operator.ge: sym(operator.ge),
    operator.gt: sym(operator.gt),
    operator.le: sym(operator.le),
    operator.lt: sym(operator.lt),
    operator.eq: sym(operator.eq),
    operator.ne: sym(operator.ne),
}


# Running a program through wasm.


def literal(t: Tensor, value: torch.Tensor) -> smt.ExprRef:
    elems = [cast(v, t.dtype) for v in value.flatten().tolist()]
    return tensor.literal(tuple(value.shape), elems, t.dtype)


def run(prog: Program, *args: torch.Tensor):
    """The outputs on ``args`` through wasm, as ``(shape, flat values)``, and
    whether each runtime assertion held."""
    sig = prog.ep.graph_signature
    values = dict(zip(sig.user_inputs, args))
    state = {**prog.ep.state_dict, **prog.ep.constants}
    for spec in sig.input_specs:
        if spec.target is not None:
            values[spec.arg.name] = state[spec.target]
    inputs, sizes = [], {}
    for name, t in prog.inputs.items():
        v = values[name]
        assert len(t.shape) == v.dim(), (name, t.shape, v.shape)
        for d, n in zip(t.shape, v.shape):
            if isinstance(d, smt.IntNumRef) and d.as_long() != n:
                raise ValueError(f"{name}: size {n}, exported with {d}")
            if smt.is_const(d) and not smt.is_int_value(d):
                if d.decl().name() not in sizes:
                    sizes[d.decl().name()] = n
                    inputs.append((d, smt.IntVal(n)))
                assert sizes[d.decl().name()] == n, (d, n)
        inputs.append((t.data, literal(t, v)))
    outs = [evaluate_tensor(o, inputs) for o in prog.outputs]
    checks = {f"a{k}": closed(inputs, [], a) for k, a in enumerate(prog.asserts)}
    held = []
    if checks:
        m = Module(checks)
        held = [m(f"a{k}") for k in range(len(prog.asserts))]
        m.close()
    return outs, held


def eager(model, *args):
    outs = torch.utils._pytree.tree_leaves(model(*args))
    return [(tuple(o.shape), o.flatten().tolist()) for o in outs]
