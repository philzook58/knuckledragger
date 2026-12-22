"""
Print blocks defined with `kd.define` as MLIR, and read them back.

As in `kdrag.contrib.ir`, each basic block is a function of its live variables, and a jump is a
call to a block in tail position. It prints as a branch with block arguments, and the rest prints
in the SMT dialect https://mlir.llvm.org/docs/Dialects/SMT/ .

>>> i, k = smt.Ints("i k")
>>> loop = smt.Function("mlir_smt_loop", smt.IntSort(), smt.IntSort(), smt.IntSort())
>>> done = kd.define("mlir_smt_done", [i, k], i + k)
>>> loop = kd.define("mlir_smt_loop", [i, k], smt.If(k < 100, loop(i, k + 1), done(i, k)))
>>> print(emit([loop, done]))
func.func @mlir_smt_loop(%arg0: !smt.int, %arg1: !smt.int) -> !smt.int {
  cf.br ^mlir_smt_loop(%arg0, %arg1 : !smt.int, !smt.int)
^mlir_smt_loop(%i: !smt.int, %k: !smt.int):
  %0 = smt.int.constant 100
  %1 = smt.int.cmp lt %k, %0
  %2 = builtin.unrealized_conversion_cast %1 : !smt.bool to i1
  %3 = smt.int.constant 1
  %4 = smt.int.add %k, %3
  cf.cond_br %2, ^mlir_smt_loop(%i, %4 : !smt.int, !smt.int), ^mlir_smt_done(%i, %k : !smt.int, !smt.int)
^mlir_smt_done(%i_1: !smt.int, %k_1: !smt.int):
  %5 = smt.int.add %i_1, %k_1
  return %5 : !smt.int
}
<BLANKLINE>

The first block is the entry. The entry block of a `func.func` cannot be a branch target, so the
function starts with a jump to it. Pass a list of lists of blocks for several functions. A call to
the first block of a function is a `func.call` unless it is a jump; other blocks must be called in
tail position. Other function symbols become `smt.declare_fun`, so a definition outside the
emitted blocks is not printed. The SMT dialect has no reals, datatypes or sequences.

The SMT dialect is meant for building queries, so `cf.cond_br` cannot take an `!smt.bool`.
The cast to `i1` says that this is a program over SMT values.

`read` reads this text back into terms, and `check` proves for each block that the terms are its
definition. They also read the output of `mlir-opt`, which renames values and blocks but keeps
their order.
"""

import re
from collections.abc import Sequence
from typing import Any

import z3

import kdrag as kd
from kdrag import smt

type Blocks = Sequence[smt.FuncDeclRef]
type Env = dict[str, Any]  # SSA values: terms, and symbols from smt.declare_fun


def mlir_sort(s: smt.SortRef) -> str:
    """
    The SMT dialect type of a sort.

    >>> mlir_sort(smt.ArraySort(smt.IntSort(), smt.BitVecSort(8)))
    '!smt.array<[!smt.int -> !smt.bv<8>]>'
    """
    if s == smt.BoolSort():
        return "!smt.bool"
    elif s == smt.IntSort():
        return "!smt.int"
    elif isinstance(s, smt.BitVecSortRef):
        return f"!smt.bv<{s.size()}>"
    elif (
        isinstance(s, smt.ArraySortRef)
        and z3.Z3_get_array_arity(s.ctx_ref(), s.as_ast()) == 1
    ):
        return f"!smt.array<[{mlir_sort(s.domain())} -> {mlir_sort(s.range())}]>"
    elif s.kind() == z3.Z3_UNINTERPRETED_SORT:
        return f'!smt.sort<"{s.name()}">'
    raise ValueError(f"The SMT dialect has no type for the sort {s}")


def _func_sort(f: smt.FuncDeclRef) -> str:
    dom = ", ".join(mlir_sort(f.domain(i)) for i in range(f.arity()))
    return f"!smt.func<({dom}) {mlir_sort(f.range())}>"


def _ident(name: str) -> str:
    """A valid MLIR identifier for a name."""
    name = re.sub(r"[^\w$.-]", "_", name)
    return name if re.match(r"[A-Za-z_$.-]", name) else "_" + name


_CORE = {
    z3.Z3_OP_AND: "smt.and",
    z3.Z3_OP_OR: "smt.or",
    z3.Z3_OP_XOR: "smt.xor",
    z3.Z3_OP_NOT: "smt.not",
    z3.Z3_OP_IMPLIES: "smt.implies",
    z3.Z3_OP_ADD: "smt.int.add",
    z3.Z3_OP_MUL: "smt.int.mul",
    z3.Z3_OP_IDIV: "smt.int.div",
    z3.Z3_OP_MOD: "smt.int.mod",
    z3.Z3_OP_ABS: "smt.int.abs",
}
_TYPED = {  # operations printed with their type after a colon
    z3.Z3_OP_EQ: "smt.eq",
    z3.Z3_OP_DISTINCT: "smt.distinct",
    z3.Z3_OP_BNOT: "smt.bv.not",
    z3.Z3_OP_BNEG: "smt.bv.neg",
}
_BV_BINARY = {  # binary in MLIR, possibly n-ary in z3
    z3.Z3_OP_BADD: "add",
    z3.Z3_OP_BMUL: "mul",
    z3.Z3_OP_BAND: "and",
    z3.Z3_OP_BOR: "or",
    z3.Z3_OP_BXOR: "xor",
    z3.Z3_OP_BUDIV: "udiv",
    z3.Z3_OP_BSDIV: "sdiv",
    z3.Z3_OP_BUREM: "urem",
    z3.Z3_OP_BSREM: "srem",
    z3.Z3_OP_BSMOD: "smod",
    z3.Z3_OP_BSHL: "shl",
    z3.Z3_OP_BLSHR: "lshr",
    z3.Z3_OP_BASHR: "ashr",
}
_INT_CMP = {z3.Z3_OP_LT: "lt", z3.Z3_OP_LE: "le", z3.Z3_OP_GT: "gt", z3.Z3_OP_GE: "ge"}
_BV_CMP = {
    z3.Z3_OP_SLT: "slt",
    z3.Z3_OP_SLEQ: "sle",
    z3.Z3_OP_SGT: "sgt",
    z3.Z3_OP_SGEQ: "sge",
    z3.Z3_OP_ULT: "ult",
    z3.Z3_OP_ULEQ: "ule",
    z3.Z3_OP_UGT: "ugt",
    z3.Z3_OP_UGEQ: "uge",
}


class _Func:
    """The text of one `func.func`, built one block at a time."""

    def __init__(self, blocks: Blocks, entries: dict[smt.FuncDeclRef, str]):
        self.blocks = list(blocks)
        self.entries = entries  # first blocks of all emitted functions, by symbol
        self.labels = {f: _ident(f.name()) for f in self.blocks}
        if len(set(self.labels.values())) != len(self.labels):
            raise ValueError(f"Blocks with the same label: {self.blocks}")
        self.names: set[str] = set()
        self.decls: dict[smt.FuncDeclRef, str] = {}  # declare_fun values
        self.count = 0
        self.lines: list[str] = []  # of the block being printed
        self.memo: dict[int, str] = {}  # values visible in the block being printed
        self.text: list[list[str]] = []  # finished blocks
        self.pending: list[
            tuple[str, smt.ExprRef, dict[int, str]]
        ] = []  # blocks to print

    def fresh(self, name: str) -> str:
        name = _ident(name)
        n, k = name, 0
        while n in self.names or n.isdigit():
            k += 1
            n = f"{name}_{k}"
        self.names.add(n)
        return "%" + n

    def op(self, rhs: str) -> str:
        res = f"%{self.count}"
        self.count += 1
        self.lines.append(f"  {res} = {rhs}")
        return res

    def is_jump(self, e: smt.ExprRef) -> bool:
        return smt.is_app(e) and e.decl() in self.labels

    def is_control(self, e: smt.ExprRef) -> bool:
        return self.is_jump(e) or (
            smt.is_if(e) and any(self.is_control(c) for c in e.children()[1:])
        )

    def value(self, e: smt.ExprRef) -> str:
        res = self.memo.get(e.get_id())
        if res is None and smt.is_const(e) and e.decl() in self.decls:
            res = self.decls[e.decl()]
        elif res is None:
            res = self.op(self.rhs(e))
            self.memo[e.get_id()] = res
        return res

    def rhs(self, e: smt.ExprRef) -> str:
        """The operation computing `e`, after printing those of its arguments."""
        if smt.is_var(e) or smt.is_quantifier(e):
            raise ValueError(f"The SMT dialect printer does not support binders: {e}")
        f, k, typ = e.decl(), e.decl().kind(), mlir_sort(e.sort())
        if smt.is_true(e) or smt.is_false(e):
            return f"smt.constant {str(e).lower()}"
        elif isinstance(e, smt.IntNumRef):
            return f"smt.int.constant {e.as_long()}"
        elif isinstance(e, smt.BitVecNumRef):
            return f"smt.bv.constant #smt.bv<{e.as_long()}> : {typ}"
        elif k == z3.Z3_OP_UNINTERPRETED or f in self.labels:
            return self.call(e)
        args = [self.value(c) for c in e.children()]

        def fold(name: str, xs: list[str], suffix: str = "") -> str:
            acc = xs[0]
            for x in xs[1:-1]:
                acc = self.op(f"{name} {acc}, {x}{suffix}")
            return f"{name} {acc}, {xs[-1]}{suffix}"

        if k in _CORE:
            return f"{_CORE[k]} {', '.join(args)}"
        elif k == z3.Z3_OP_ITE:
            return f"smt.ite {', '.join(args)} : {typ}"
        elif k in _TYPED:
            return f"{_TYPED[k]} {', '.join(args)} : {mlir_sort(e.arg(0).sort())}"
        elif k == z3.Z3_OP_SUB:
            return fold("smt.int.sub", args)
        elif k == z3.Z3_OP_UMINUS:
            return f"smt.int.sub {self.value(smt.IntVal(0))}, {args[0]}"
        elif k in _INT_CMP:
            return f"smt.int.cmp {_INT_CMP[k]} {args[0]}, {args[1]}"
        elif k in _BV_BINARY:
            return fold(f"smt.bv.{_BV_BINARY[k]}", args, f" : {typ}")
        elif k == z3.Z3_OP_BSUB:  # there is no bv.sub
            neg = [self.op(f"smt.bv.neg {x} : {typ}") for x in args[1:]]
            return fold("smt.bv.add", [args[0], *neg], f" : {typ}")
        elif k in _BV_CMP:
            ty = mlir_sort(e.arg(0).sort())
            return f"smt.bv.cmp {_BV_CMP[k]} {args[0]}, {args[1]} : {ty}"
        elif k == z3.Z3_OP_CONCAT:
            acc, sizes = args[0], [c.sort().size() for c in e.children()]
            for x, n in zip(args[1:-1], sizes[1:-1]):
                ty = f"!smt.bv<{sizes[0]}>, !smt.bv<{n}>"
                acc = self.op(f"smt.bv.concat {acc}, {x} : {ty}")
                sizes[0] += n
            return f"smt.bv.concat {acc}, {args[-1]} : !smt.bv<{sizes[0]}>, !smt.bv<{sizes[-1]}>"
        elif k == z3.Z3_OP_EXTRACT:
            lo = f.params()[1]
            return f"smt.bv.extract {args[0]} from {lo} : ({mlir_sort(e.arg(0).sort())}) -> {typ}"
        elif k == z3.Z3_OP_REPEAT:
            return f"smt.bv.repeat {f.params()[0]} times {args[0]} : {mlir_sort(e.arg(0).sort())}"
        elif k == z3.Z3_OP_ZERO_EXT:
            zero = self.value(smt.BitVecVal(0, f.params()[0]))
            return f"smt.bv.concat {zero}, {args[0]} : !smt.bv<{f.params()[0]}>, {mlir_sort(e.arg(0).sort())}"
        elif k == z3.Z3_OP_BV2INT:
            return f"smt.bv2int {args[0]} : {mlir_sort(e.arg(0).sort())}"
        elif k == z3.Z3_OP_INT2BV:
            return f"smt.int2bv {args[0]} : {typ}"
        elif k == z3.Z3_OP_SELECT and len(args) == 2:
            return (
                f"smt.array.select {args[0]}[{args[1]}] : {mlir_sort(e.arg(0).sort())}"
            )
        elif k == z3.Z3_OP_STORE and len(args) == 3:
            return f"smt.array.store {args[0]}[{args[1]}], {args[2]} : {typ}"
        elif k == z3.Z3_OP_CONST_ARRAY:
            return f"smt.array.broadcast {args[0]} : {typ}"
        raise ValueError(f"The SMT dialect printer does not support {f}: {e}")

    def call(self, e: smt.ExprRef) -> str:
        f = e.decl()
        args = [self.value(c) for c in e.children()]
        if f in self.entries:
            doms = ", ".join(mlir_sort(f.domain(i)) for i in range(f.arity()))
            return f"func.call @{self.entries[f]}({', '.join(args)}) : ({doms}) -> {mlir_sort(f.range())}"
        elif f in self.labels:
            raise ValueError(f"Call to block {f} outside tail position: {e}")
        return f"smt.apply_func {self.decls[f]}({', '.join(args)}) : {_func_sort(f)}"

    def jump(self, e: smt.ExprRef) -> str:
        label = "^" + self.labels[e.decl()]
        if e.num_args() == 0:
            return label
        args = ", ".join(self.value(c) for c in e.children())
        return (
            f"{label}({args} : {', '.join(mlir_sort(c.sort()) for c in e.children())})"
        )

    def target(self, e: smt.ExprRef) -> str:
        """A successor of a `cf.cond_br` computing `e`. Jumps without arguments get their own block."""
        if self.is_jump(e) and e.num_args() > 0:
            return self.jump(e)
        label = f"bb{len(self.text) + len(self.pending)}"
        self.pending.append((label, e, dict(self.memo)))
        return "^" + label

    def terminator(self, e: smt.ExprRef):
        if self.is_jump(e):
            self.lines.append(f"  cf.br {self.jump(e)}")
        elif smt.is_if(e) and self.is_control(e):
            c, t, f = e.children()
            cond = self.op(
                f"builtin.unrealized_conversion_cast {self.value(c)} : !smt.bool to i1"
            )
            self.lines.append(
                f"  cf.cond_br {cond}, {self.target(t)}, {self.target(f)}"
            )
        else:
            self.lines.append(f"  return {self.value(e)} : {mlir_sort(e.sort())}")

    def finish(self, header: str):
        self.text.append([header, *self.lines])
        while self.pending:
            label, e, self.memo = self.pending.pop(0)
            self.lines = []
            self.terminator(e)
            self.text.append([f"^{label}:", *self.lines])

    def emit(self) -> str:
        entry = self.blocks[0]
        sorts = [mlir_sort(entry.domain(i)) for i in range(entry.arity())]
        params = [f"%arg{i}" for i in range(entry.arity())]
        self.names |= {p[1:] for p in params}
        defns = []
        for f in self.blocks:
            defn = kd.kernel.defns.get(f)
            if defn is None:
                raise ValueError(f"Block {f} is not defined with kd.define")
            if f.range() != entry.range():
                raise ValueError(f"Block {f} returns {f.range()}, not {entry.range()}")
            defns.append(defn)
        # Declare the other symbols first, where every block sees them
        syms = set().union(*(kd.utils.decls(d.body) for d in defns))
        syms -= {a.decl() for d in defns for a in d.args}
        for d in sorted(syms, key=lambda d: d.name()):
            if (
                d.kind() == z3.Z3_OP_UNINTERPRETED
                and d not in self.labels | self.entries
            ):
                typ = mlir_sort(d.range()) if d.arity() == 0 else _func_sort(d)
                self.decls[d] = self.fresh(d.name())
                self.lines.append(
                    f'  {self.decls[d]} = smt.declare_fun "{d.name()}" : {typ}'
                )
        jump = f"  cf.br ^{self.labels[entry]}"
        self.lines.append(
            jump + (f"({', '.join(params)} : {', '.join(sorts)})" if params else "")
        )
        sig = ", ".join(f"{p}: {s}" for p, s in zip(params, sorts))
        self.finish(
            f"func.func @{self.entries[entry]}({sig}) -> {mlir_sort(entry.range())} {{"
        )
        for f, defn in zip(self.blocks, defns):
            thm, args = defn.ax.thm, []  # its binders keep the names given to kd.define
            if isinstance(thm, smt.QuantifierRef):
                args = [self.fresh(thm.var_name(n)) for n in range(thm.num_vars())]
            self.memo = {a.get_id(): n for a, n in zip(defn.args, args)}
            self.lines = []
            self.terminator(defn.body)
            sig = ", ".join(
                f"{n}: {mlir_sort(a.sort())}" for n, a in zip(args, defn.args)
            )
            self.finish(f"^{self.labels[f]}({sig}):" if args else f"^{self.labels[f]}:")
        return "\n".join(line for block in self.text for line in block) + "\n}\n"


def _funcs(funcs: Blocks | Sequence[Blocks]) -> list[list[smt.FuncDeclRef]]:
    if all(isinstance(f, smt.FuncDeclRef) for f in funcs):
        return [[f for f in funcs if isinstance(f, smt.FuncDeclRef)]]
    return [list(fs) for fs in funcs if not isinstance(fs, smt.FuncDeclRef)]


def emit(funcs: Blocks | Sequence[Blocks]) -> str:
    """
    Print one `func.func` per list of blocks, whose first block is the entry.
    A single list of blocks is one function.
    """
    funcs = _funcs(funcs)
    entries = {blocks[0]: _ident(blocks[0].name()) for blocks in funcs}
    return "\n".join(_Func(blocks, entries).emit() for blocks in funcs)


# Reading


def _split(s: str) -> list[str]:
    """Split at commas outside brackets."""
    res, depth, start = [], 0, 0
    for i, c in enumerate(s):
        if c in "(<[":
            depth += 1
        elif c in ")>]" and s[i - 1] != "-":  # not the arrow of an array type
            depth -= 1
        elif c == "," and depth == 0:
            res.append(s[start:i].strip())
            start = i + 1
    rest = s[start:].strip()
    return res + [rest] if rest else res


def parse_sort(t: str) -> smt.SortRef:
    """
    The sort of an SMT dialect type.

    >>> parse_sort("!smt.array<[!smt.int -> !smt.bv<8>]>")
    Array(Int, BitVec(8))
    """
    t = t.strip()
    if t in ("!smt.bool", "i1"):
        return smt.BoolSort()
    elif t == "!smt.int":
        return smt.IntSort()
    elif m := re.fullmatch(r"!smt\.bv<(\d+)>", t):
        return smt.BitVecSort(int(m[1]))
    elif m := re.fullmatch(r"!smt\.array<\[(.*)\]>", t):
        dom, ran = m[1].split(" -> ", 1)
        return smt.ArraySort(parse_sort(dom), parse_sort(ran))
    elif m := re.fullmatch(r'!smt\.sort<"([^"]*)">', t):
        return smt.DeclareSort(m[1])
    raise ValueError(f"Unsupported MLIR type {t}")


def _width(t: str) -> int:
    m = re.fullmatch(r"!smt\.bv<(\d+)>", t.strip())
    if m is None:
        raise ValueError(f"Expected a bitvector type, got {t}")
    return int(m[1])


_VAL = r"%[\w$.-]+"
_HEADER = re.compile(r"\^([\w$.-]+)(?:\((.*)\))?:")
_FUNC = re.compile(r"func\.func @([\w$.-]+)\((.*)\)\s*->\s*(.*?)\s*\{")
_READ_BINARY = {
    "smt.implies": smt.Implies,
    "smt.int.sub": lambda x, y: x - y,
    "smt.int.div": lambda x, y: x / y,
    "smt.int.mod": lambda x, y: x % y,
    "smt.bv.add": lambda x, y: x + y,
    "smt.bv.mul": lambda x, y: x * y,
    "smt.bv.and": lambda x, y: x & y,
    "smt.bv.or": lambda x, y: x | y,
    "smt.bv.xor": lambda x, y: x ^ y,
    "smt.bv.udiv": smt.UDiv,
    "smt.bv.sdiv": lambda x, y: x / y,
    "smt.bv.urem": smt.URem,
    "smt.bv.srem": smt.SRem,
    "smt.bv.smod": lambda x, y: x % y,
    "smt.bv.shl": lambda x, y: x << y,
    "smt.bv.lshr": smt.LShR,
    "smt.bv.ashr": lambda x, y: x >> y,
    "smt.bv.concat": smt.Concat,
}
_READ_CMP = {
    "lt": lambda x, y: x < y,
    "le": lambda x, y: x <= y,
    "gt": lambda x, y: x > y,
    "ge": lambda x, y: x >= y,
    "slt": lambda x, y: x < y,
    "sle": lambda x, y: x <= y,
    "sgt": lambda x, y: x > y,
    "sge": lambda x, y: x >= y,
    "ult": smt.ULT,
    "ule": smt.ULE,
    "ugt": smt.UGT,
    "uge": smt.UGE,
}


def _targets(s: str) -> list[tuple[str, list[str]]]:
    """The successors of a branch: labels and argument values."""
    res = []
    for t in _split(s):
        m = re.fullmatch(r"\^([\w$.-]+)(?:\((.*)\))?", t)
        if m:
            res.append((m[1], re.findall(_VAL, (m[2] or "").split(" : ")[0])))
    return res


def _read_op(op: str, rest: str, env: Env) -> Any:
    """The term of one operation, given the terms of the values before it."""
    head, _, typ = rest.partition(" : ")
    args = [env[v] for v in re.findall(_VAL, head)]
    if op == "smt.constant":
        return smt.BoolVal(rest.strip() == "true")
    elif op == "smt.int.constant":
        return smt.IntVal(int(rest))
    elif op == "smt.bv.constant":
        m = re.fullmatch(r"#smt\.bv<(-?(?:0x[0-9a-fA-F]+|\d+))>", head.strip())
        assert m is not None, rest
        return smt.BitVecVal(int(m[1], 0), _width(typ))
    elif op == "smt.declare_fun":
        name = re.fullmatch(r'"([^"]*)"', head.strip())
        if name is None:
            raise ValueError(f"Expected a named smt.declare_fun: {rest}")
        if m := re.fullmatch(r"!smt\.func<\((.*)\) (.*)>", typ.strip()):
            return smt.Function(
                name[1], *map(parse_sort, _split(m[1])), parse_sort(m[2])
            )
        return smt.Const(name[1], parse_sort(typ))
    elif op == "smt.apply_func":
        f = env[re.findall(_VAL, head)[0]]
        return f(*args[1:])
    elif op in ("smt.and", "smt.or", "smt.xor", "smt.int.add", "smt.int.mul"):
        if op == "smt.xor" and len(args) != 2:
            raise ValueError("Only binary smt.xor is supported")
        fun = {"smt.and": smt.And, "smt.or": smt.Or, "smt.xor": smt.Xor}.get(op)
        return (
            fun(*args)
            if fun
            else smt.Sum(*args)
            if op == "smt.int.add"
            else smt.Product(*args)
        )
    elif op == "smt.not":
        return smt.Not(args[0])
    elif op == "smt.eq":
        return (
            smt.And(*[args[0] == a for a in args[1:]])
            if len(args) > 2
            else args[0] == args[1]
        )
    elif op == "smt.distinct":
        return smt.Distinct(*args)
    elif op == "smt.ite":
        return smt.If(*args)
    elif op in _READ_BINARY:
        return _READ_BINARY[op](*args)
    elif op in ("smt.int.cmp", "smt.bv.cmp"):
        return _READ_CMP[head.split()[0]](*args)
    elif op == "smt.int.abs":
        return smt.Abs(args[0])
    elif op == "smt.bv.not":
        return ~args[0]
    elif op == "smt.bv.neg":
        return -args[0]
    elif op == "smt.bv.extract":
        lo = int(re.findall(r"from (\d+)", head)[0])
        return smt.Extract(lo + _width(typ.split("->")[1]) - 1, lo, args[0])
    elif op == "smt.bv.repeat":
        return smt.RepeatBitVec(int(head.split()[0]), args[0])
    elif op == "smt.bv2int":
        if "signed" in head:
            raise ValueError("Signed smt.bv2int is not supported")
        return smt.BV2Int(args[0])
    elif op == "smt.int2bv":
        return smt.Int2BV(args[0], _width(typ))
    elif op == "smt.array.select":
        return smt.Select(*args)
    elif op == "smt.array.store":
        return smt.Store(*args)
    elif op == "smt.array.broadcast":
        sort = parse_sort(typ)
        assert isinstance(sort, smt.ArraySortRef)
        return smt.K(sort.domain(), args[0])
    elif (
        op == "builtin.unrealized_conversion_cast" and typ.strip() == "!smt.bool to i1"
    ):
        return args[0]
    raise ValueError(f"Unsupported MLIR operation {op} {rest}")


def read(
    text: str, funcs: Blocks | Sequence[Blocks]
) -> list[list[tuple[list[smt.ExprRef], smt.ExprRef]]]:
    """
    Read text printed by `emit`, or by `mlir-opt` from it, back into terms.

    For each block it returns fresh parameters and the body in terms of them, in which jumps and
    `func.call` are calls to `funcs`.

    >>> x = smt.Int("x")
    >>> f = kd.define("mlir_smt_read_f", [x], smt.If(x > 0, x - 1, -x))
    >>> [[(ps, body)]] = read(emit([f]), [f])
    >>> smt.substitute(body, (ps[0], x))
    If(0 < x, x - 1, 0 - x)
    """
    funcs = _funcs(funcs)
    entries = {f.name(): f for f in (blocks[0] for blocks in funcs)}
    parsed: list[
        list[tuple[str, list[smt.ExprRef], str]]
    ] = []  # label, parameters, terminator
    envs: list[Env] = []  # SSA names are local to a function
    env: Env = {}
    for line in text.splitlines():
        line = re.sub(r"//[^\"]*$", "", line).strip()
        if not line or line in ("}", "module {"):
            continue
        if m := _FUNC.fullmatch(line):
            block_args, label = m[2], "entry"
            parsed.append([])
            env = {}
            envs.append(env)
        elif m := _HEADER.fullmatch(line):
            label, block_args = m[1], m[2] or ""
        else:
            m = re.fullmatch(rf"(?:({_VAL}) = )?([\w.]+)\s*(.*)", line)
            assert m is not None, line
            res, op, rest = m.groups()
            op = op.removeprefix("func.")
            if op in ("cf.br", "cf.cond_br", "return"):
                label, ps, _ = parsed[-1][-1]
                parsed[-1][-1] = (label, ps, line)
            elif op == "call":
                f = re.fullmatch(r"@([\w$.-]+)\((.*?)\) : .*", rest)
                assert f is not None and res is not None, line
                env[res] = entries[f[1]](*[env[v] for v in re.findall(_VAL, f[2])])
            elif res is not None:
                env[res] = _read_op(op, rest, env)
            else:
                raise ValueError(f"Unsupported MLIR line: {line}")
            continue
        params = []
        for arg in _split(block_args):
            name, typ = arg.split(":", 1)
            env[name.strip()] = smt.FreshConst(parse_sort(typ), prefix=name.strip()[1:])
            params.append(env[name.strip()])
        parsed[-1].append((label, params, ""))
    if len(parsed) != len(funcs):
        raise ValueError(f"Expected {len(funcs)} functions, read {len(parsed)}")
    return [
        _read_func(blocks, fun[1:], env)
        for blocks, fun, env in zip(funcs, parsed, envs)
    ]


def _read_func(
    blocks: Blocks,
    fun: list[tuple[str, list[smt.ExprRef], str]],
    env: Env,
):
    """The parameters and bodies of the blocks of one function, without its entry block."""
    index = {label: n for n, (label, _, _) in enumerate(fun)}
    # Blocks without arguments that a cond_br goes to are part of the branch.
    # `emit` makes these for nested branches and for blocks without parameters.
    inline = {
        t
        for _, _, term in fun
        if term.startswith("cf.cond_br")
        for t, args in _targets(term.partition(",")[2])
        if not args
    }
    real = [n for n, (label, _, _) in enumerate(fun) if label not in inline]
    if len(real) != len(blocks):
        raise ValueError(f"Expected {len(blocks)} blocks, read {len(real)}")
    decl = {fun[n][0]: f for n, f in zip(real, blocks)}

    def worker(term: str) -> smt.ExprRef:
        if term.startswith(("return", "func.return")):
            return env[re.findall(_VAL, term)[0]]
        elif term.startswith("cf.br"):
            [target] = _targets(term.removeprefix("cf.br"))
            return goto(*target)
        elif term.startswith("cf.cond_br"):
            cond, _, rest = term.removeprefix("cf.cond_br").partition(",")
            then, else_ = _targets(rest)
            return smt.If(env[cond.strip()], goto(*then), goto(*else_))
        raise ValueError(f"Block without a terminator: {term!r}")

    def goto(label: str, args: list[str]) -> smt.ExprRef:
        if label in decl:
            return decl[label](*[env[a] for a in args])
        return worker(fun[index[label]][2])

    return [(fun[n][1], worker(fun[n][2])) for n in real]


def check(text: str, funcs: Blocks | Sequence[Blocks]) -> list[kd.Proof]:
    """
    Read `text` back and prove for each block that the result is its definition.

    >>> x = smt.BitVec("x", 8)
    >>> f = kd.define("mlir_smt_check_f", [x], smt.Concat(x - 1, smt.Extract(3, 0, x)))
    >>> check(emit([f]), [f])
    [|= ForAll(x!..., mlir_smt_check_f(x!...) == Concat(x!... + -1, Extract(3, 0, x!...)))]
    """
    res = []
    for blocks, read_blocks in zip(_funcs(funcs), read(text, funcs)):
        for f, (params, body) in zip(blocks, read_blocks):
            ax = kd.kernel.defns[f].ax
            if not params:
                res.append(kd.prove(f() == body, by=[ax]))
                continue
            # xs fresh, |= P(xs) → ∀ps. P(ps), and P(xs) from one instance of the definition
            xs, ab = kd.kernel.herb(smt.ForAll(params, f(*params) == body))
            res.append(kd.kernel.modus(ab, kd.prove(ab.thm.arg(0), by=[ax(*xs)])))
    return res
