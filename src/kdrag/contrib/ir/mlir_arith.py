"""
Print bitvector blocks defined with `kd.define` as MLIR, check the text, and run it with IREE.

As in `kdrag.contrib.ir`, each basic block is a function of its live variables, and a jump is a
call to a block in tail position. Jumps print as `cf` branches with block arguments, and the
rest in the `arith` dialect, with `BitVec(n)` as `in` and `Bool` as `i1`.

>>> i, k = smt.BitVecs("i k", 64)
>>> loop = smt.Function("mlir_arith_loop", *[smt.BitVecSort(64)] * 3)
>>> done = kd.define("mlir_arith_done", [i, k], i + k)
>>> loop = kd.define("mlir_arith_loop", [i, k], smt.If(k < 100, loop(i, k + 1), done(i, k)))
>>> print(emit([loop, done]))
func.func @mlir_arith_loop(%arg0: i64, %arg1: i64) -> i64 {
  cf.br ^mlir_arith_loop(%arg0, %arg1 : i64, i64)
^mlir_arith_loop(%i: i64, %k: i64):
  %0 = arith.constant 100 : i64
  %1 = arith.cmpi slt, %k, %0 : i64
  %2 = arith.constant 1 : i64
  %3 = arith.addi %k, %2 : i64
  cf.cond_br %1, ^mlir_arith_loop(%i, %3 : i64, i64), ^mlir_arith_done(%i, %k : i64, i64)
^mlir_arith_done(%i_1: i64, %k_1: i64):
  %4 = arith.addi %i_1, %k_1 : i64
  return %4 : i64
}
<BLANKLINE>
>>> compile([loop, done])["mlir_arith_loop"](3, 4)
103

Given a function, or a list of them, `contify` finds which defined functions they call become
`func.func`s and which become blocks: a function that is only ever tail called from one group
is a block. Or pass a list of lists of blocks, first block first, to choose. The entry block of a
`func.func` cannot be a branch target, so the function starts with a jump to it. A call to the
first block of a function is a `func.call` unless it is a jump; other blocks must be called in
tail position. A conditional whose arms call functions is an `scf.if`, which runs one arm, and
other conditionals are `arith.select`.

Division by zero, shifts past the width and signed overflow are undefined in `arith` but not in
SMT-LIB, so these operations are printed with guards. `read` also gives the condition under which
a block runs an undefined operation, and `check` proves it never holds, so it proves the guards
along with the meaning of the text.

`compile` builds the functions with IREE https://iree.dev . IREE runs scalar code in its
bytecode interpreter and compiles only tensor operations to native code, so each function
is wrapped in a `linalg.generic` on 0-dimensional tensors, after inlining the calls. A function
that calls itself outside tail position cannot be inlined, and IREE then rejects the call.
"""

import re
from collections.abc import Callable, Sequence

import z3

import kdrag as kd
from kdrag import smt

type Blocks = Sequence[smt.FuncDeclRef]


def mlir_type(s: smt.SortRef) -> str:
    """
    The MLIR type of a sort.

    >>> mlir_type(smt.BitVecSort(8))
    'i8'
    """
    if s == smt.BoolSort():
        return "i1"
    return f"i{_width(s)}"


def _width(s: smt.SortRef) -> int:
    if isinstance(s, smt.BitVecSortRef) and s.size() > 1:
        return s.size()
    elif isinstance(s, smt.BitVecSortRef):
        raise ValueError("BitVec(1) would share the MLIR type i1 with Bool")
    raise ValueError(f"Only bitvectors and Booleans have MLIR integer types, not {s}")


def _ident(name: str) -> str:
    """A valid MLIR identifier for a name."""
    name = re.sub(r"[^\w$.-]", "_", name)
    return name if re.match(r"[A-Za-z_$.-]", name) else "_" + name


_FOLD = {  # binary in arith, possibly n-ary in z3
    z3.Z3_OP_AND: "andi",
    z3.Z3_OP_OR: "ori",
    z3.Z3_OP_BADD: "addi",
    z3.Z3_OP_BSUB: "subi",
    z3.Z3_OP_BMUL: "muli",
    z3.Z3_OP_BAND: "andi",
    z3.Z3_OP_BOR: "ori",
    z3.Z3_OP_BXOR: "xori",
    z3.Z3_OP_XOR: "xori",
}
_CMP = {
    z3.Z3_OP_EQ: "eq",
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

    def __init__(
        self, blocks: Blocks, entries: dict[smt.FuncDeclRef, str], regions: bool
    ):
        self.blocks = list(blocks)
        self.regions = regions  # wrap calls in scf.execute_region
        self.entries = entries  # first blocks of all emitted functions, by symbol
        self.labels = {f: _ident(f.name()) for f in self.blocks}
        if len(set(self.labels.values())) != len(self.labels):
            raise ValueError(f"Blocks with the same label: {self.blocks}")
        self.names: set[str] = set()
        self.count = 0
        self.lines: list[str] = []  # of the block being printed
        # Values visible in the block being printed. Keeping the terms alive keeps their ids
        # from being reused for other terms.
        self.memo: dict[int, tuple[smt.ExprRef, str]] = {}
        self.text: list[list[str]] = []  # finished blocks
        self.pending: list[
            tuple[str, smt.ExprRef, dict[int, tuple[smt.ExprRef, str]]]
        ] = []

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
        if e.get_id() in self.memo:
            return self.memo[e.get_id()][1]
        res = self.rhs(e)
        res = res if res.startswith("%") else self.op(res)
        self.memo[e.get_id()] = (e, res)
        return res

    def const(self, v: int, s: smt.SortRef) -> str:
        if s == smt.BoolSort():
            return self.value(smt.BoolVal(bool(v)))
        return self.value(smt.BitVecVal(v, _width(s)))

    def rhs(self, e: smt.ExprRef) -> str:
        """The operation computing `e`, after printing those of its arguments, or an existing value."""
        if not smt.is_app(e):
            raise ValueError(f"The arith printer does not support binders: {e}")
        f, k, typ = e.decl(), e.decl().kind(), mlir_type(e.sort())
        if smt.is_true(e) or smt.is_false(e):
            return f"arith.constant {str(e).lower()}"
        elif isinstance(e, smt.BitVecNumRef):
            return f"arith.constant {e.as_signed_long()} : {typ}"
        elif f in self.labels or f in self.entries:
            return self.call(e)
        elif k == z3.Z3_OP_ITE and any(self.calls(c) for c in e.children()[1:]):
            return self.scf_if(e)
        args = [self.value(c) for c in e.children()]
        if k in _FOLD:
            acc = args[0]
            for x in args[1:-1]:
                acc = self.op(f"arith.{_FOLD[k]} {acc}, {x} : {typ}")
            return f"arith.{_FOLD[k]} {acc}, {args[-1]} : {typ}"
        elif k == z3.Z3_OP_NOT or k == z3.Z3_OP_BNOT:
            return f"arith.xori {args[0]}, {self.const(-1, e.sort())} : {typ}"
        elif k == z3.Z3_OP_BNEG:
            return f"arith.subi {self.const(0, e.sort())}, {args[0]} : {typ}"
        elif k == z3.Z3_OP_IMPLIES:
            neg = self.op(f"arith.xori {args[0]}, {self.const(1, e.sort())} : i1")
            return f"arith.ori {neg}, {args[1]} : i1"
        elif k == z3.Z3_OP_ITE:
            return f"arith.select {', '.join(args)} : {typ}"
        elif k in _CMP:
            return f"arith.cmpi {_CMP[k]}, {args[0]}, {args[1]} : {mlir_type(e.arg(0).sort())}"
        elif k == z3.Z3_OP_DISTINCT and len(args) == 2:
            return f"arith.cmpi ne, {args[0]}, {args[1]} : {mlir_type(e.arg(0).sort())}"
        elif k in (z3.Z3_OP_BUDIV, z3.Z3_OP_BUREM, z3.Z3_OP_BSDIV, z3.Z3_OP_BSREM):
            return self.div(k, e, *args)
        elif k in (z3.Z3_OP_BSHL, z3.Z3_OP_BLSHR, z3.Z3_OP_BASHR):
            return self.shift(k, e, *args)
        elif k == z3.Z3_OP_CONCAT:
            acc, n = args[0], _width(e.arg(0).sort())
            for c, x in zip(e.children()[1:], args[1:]):
                m = _width(c.sort())
                t, ty = f"i{n + m}", smt.BitVecSort(n + m)
                hi = self.op(f"arith.extui {acc} : i{n} to {t}")
                hi = self.op(f"arith.shli {hi}, {self.const(m, ty)} : {t}")
                lo = self.op(f"arith.extui {x} : i{m} to {t}")
                acc, n = f"arith.ori {hi}, {lo} : {t}", n + m
                if c is not e.children()[-1]:
                    acc = self.op(acc)
            return acc
        elif k == z3.Z3_OP_EXTRACT:
            hi, lo = f.params()
            src, x = mlir_type(e.arg(0).sort()), args[0]
            if lo > 0:
                x = self.op(
                    f"arith.shrui {x}, {self.const(lo, e.arg(0).sort())} : {src}"
                )
            return x if src == typ else f"arith.trunci {x} : {src} to {typ}"
        elif k == z3.Z3_OP_ZERO_EXT:
            return f"arith.extui {args[0]} : {mlir_type(e.arg(0).sort())} to {typ}"
        elif k == z3.Z3_OP_SIGN_EXT:
            return f"arith.extsi {args[0]} : {mlir_type(e.arg(0).sort())} to {typ}"
        raise ValueError(f"The arith printer does not support {f}: {e}")

    def calls(self, e: smt.ExprRef) -> bool:
        return any(f in self.entries or f in self.labels for f in kd.utils.decls(e))

    def scf_if(self, e: smt.ExprRef) -> str:
        """
        A conditional whose arms call functions. Unlike `arith.select`, `scf.if` runs only one
        arm, so a call in the other cannot loop forever or run an undefined operation.
        """
        c, t, f = e.children()
        cond, typ = self.value(c), mlir_type(e.sort())
        res = f"%{self.count}"
        self.count += 1
        lines, memo = self.lines, self.memo
        arms = []
        for arm in (t, f):
            self.lines, self.memo = [], dict(memo)  # values of an arm stay in it
            v = self.value(arm)
            arms.append(
                ["  " + line for line in self.lines] + [f"    scf.yield {v} : {typ}"]
            )
        self.lines, self.memo = lines, memo
        self.lines += [
            f"  {res} = scf.if {cond} -> ({typ}) {{",
            *arms[0],
            "  } else {",
            *arms[1],
            "  }",
        ]
        return res

    def div(self, k: int, e: smt.ExprRef, x: str, y: str) -> str:
        """Division, guarded where `arith` is undefined: a zero divisor and signed overflow."""
        a, b = e.children()
        assert isinstance(a, smt.BitVecRef) and isinstance(b, smt.BitVecRef)
        bad = zero = b == 0
        if k in (z3.Z3_OP_BSDIV, z3.Z3_OP_BSREM):
            bad = smt.Or(zero, smt.And(a == 1 << (a.size() - 1), b == -1))
        y1 = self.value(smt.If(bad, smt.BitVecVal(1, b.size()), b))
        name = {
            z3.Z3_OP_BUDIV: "divui",
            z3.Z3_OP_BUREM: "remui",
            z3.Z3_OP_BSDIV: "divsi",
        }
        q = self.op(f"arith.{name.get(k, 'remsi')} {x}, {y1} : {mlir_type(e.sort())}")
        # SMT-LIB: x / 0 is -1, or 1 for negative signed x; x % 0 is x. Overflow wraps.
        by_zero = {
            z3.Z3_OP_BUDIV: smt.BitVecVal(-1, a.size()),
            z3.Z3_OP_BSDIV: smt.If(
                a < 0, smt.BitVecVal(1, a.size()), smt.BitVecVal(-1, a.size())
            ),
        }.get(k, a)
        return f"arith.select {self.value(zero)}, {self.value(by_zero)}, {q} : {mlir_type(e.sort())}"

    def shift(self, k: int, e: smt.ExprRef, x: str, y: str) -> str:
        """A shift, guarded where `arith` is undefined: amounts of at least the width."""
        b = e.arg(1)
        assert isinstance(b, smt.BitVecRef)
        n, typ = b.size(), mlir_type(e.sort())
        big = smt.UGE(b, n)
        if k == z3.Z3_OP_BASHR:  # shifting by n - 1 fills with the sign bit
            y1 = self.value(smt.If(big, smt.BitVecVal(n - 1, n), b))
            return f"arith.shrsi {x}, {y1} : {typ}"
        y1 = self.value(smt.If(big, smt.BitVecVal(0, n), b))
        r = self.op(
            f"arith.{'shli' if k == z3.Z3_OP_BSHL else 'shrui'} {x}, {y1} : {typ}"
        )
        return f"arith.select {self.value(big)}, {self.const(0, e.sort())}, {r} : {typ}"

    def call(self, e: smt.ExprRef) -> str:
        f = e.decl()
        if f not in self.entries:
            raise ValueError(f"Call to block {f} outside tail position: {e}")
        args = ", ".join(self.value(c) for c in e.children())
        doms = ", ".join(mlir_type(f.domain(i)) for i in range(f.arity()))
        typ = mlir_type(f.range())
        call = f"func.call @{self.entries[f]}({args}) : ({doms}) -> {typ}"
        if not self.regions:
            return call
        res, inner = f"%{self.count}", f"%{self.count + 1}"
        self.count += 2
        self.lines += [
            f"  {res} = scf.execute_region -> {typ} {{",
            f"    {inner} = {call}",
            f"    scf.yield {inner} : {typ}",
            "  }",
        ]
        return res

    def jump(self, e: smt.ExprRef) -> str:
        label = "^" + self.labels[e.decl()]
        if e.num_args() == 0:
            return label
        args = ", ".join(self.value(c) for c in e.children())
        return (
            f"{label}({args} : {', '.join(mlir_type(c.sort()) for c in e.children())})"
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
            cond = self.value(c)
            self.lines.append(
                f"  cf.cond_br {cond}, {self.target(t)}, {self.target(f)}"
            )
        else:
            self.lines.append(f"  return {self.value(e)} : {mlir_type(e.sort())}")

    def finish(self, header: str):
        self.text.append([header, *self.lines])
        while self.pending:
            label, e, self.memo = self.pending.pop(0)
            self.lines = []
            self.terminator(e)
            self.text.append([f"^{label}:", *self.lines])

    def emit(self, visibility: str = "") -> str:
        entry = self.blocks[0]
        types = [mlir_type(entry.domain(i)) for i in range(entry.arity())]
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
        jump = f"  cf.br ^{self.labels[entry]}"
        self.lines = [
            jump + (f"({', '.join(params)} : {', '.join(types)})" if params else "")
        ]
        sig = ", ".join(f"{p}: {t}" for p, t in zip(params, types))
        name = (
            f"{visibility} @{self.entries[entry]}"
            if visibility
            else f"@{self.entries[entry]}"
        )
        self.finish(f"func.func {name}({sig}) -> {mlir_type(entry.range())} {{")
        for f, defn in zip(self.blocks, defns):
            thm, args = defn.ax.thm, []  # its binders keep the names given to kd.define
            if isinstance(thm, smt.QuantifierRef):
                args = [self.fresh(thm.var_name(n)) for n in range(thm.num_vars())]
            self.memo = {a.get_id(): (a, n) for a, n in zip(defn.args, args)}
            self.lines = []
            self.terminator(defn.body)
            sig = ", ".join(
                f"{n}: {mlir_type(a.sort())}" for n, a in zip(args, defn.args)
            )
            self.finish(f"^{self.labels[f]}({sig}):" if args else f"^{self.labels[f]}:")
        return "\n".join(line for block in self.text for line in block) + "\n}\n"


def _calls(body: smt.ExprRef) -> tuple[list[smt.FuncDeclRef], list[smt.FuncDeclRef]]:
    """The defined functions that a body calls in tail position, and those it calls elsewhere."""
    tail, other = [], []
    seen = set()

    def worker(e: smt.ExprRef, is_tail: bool):
        if (e.get_id(), is_tail) in seen:
            return
        seen.add((e.get_id(), is_tail))
        if smt.is_if(e):
            c, t, f = e.children()
            worker(c, False)
            worker(t, is_tail)
            worker(f, is_tail)
        elif smt.is_app(e):
            if e.decl() in kd.kernel.defns:
                (tail if is_tail else other).append(e.decl())
            for c in e.children():
                worker(c, False)

    worker(body, True)
    return tail, other


def contify(funcs: smt.FuncDeclRef | Blocks) -> list[list[smt.FuncDeclRef]]:
    """
    Group the defined functions that `funcs` call into MLIR functions, first block first.

    The first of `funcs` is a function. So is any function called outside tail position, which
    must return to its caller. A function called only in tail position, and only from one
    group, becomes a block of that group: a call to it is a jump. This is contification, as
    in MLton. A function tail called from several groups becomes a function of its own.

    >>> n, acc = smt.BitVecs("n acc", 8)
    >>> loop = smt.Function("mlir_arith_sum", *[smt.BitVecSort(8)] * 3)
    >>> loop = kd.define("mlir_arith_sum", [n, acc], smt.If(n == 0, acc, loop(n - 1, acc + n)))
    >>> sum_to = kd.define("mlir_arith_sum_to", [n], loop(n, 0))
    >>> contify(sum_to)
    [[mlir_arith_sum_to, mlir_arith_sum]]
    >>> twice = kd.define("mlir_arith_twice", [n], sum_to(n) + sum_to(n + 1))
    >>> contify(twice)
    [[mlir_arith_twice], [mlir_arith_sum_to, mlir_arith_sum]]
    """
    funcs = [funcs] if isinstance(funcs, smt.FuncDeclRef) else list(funcs)
    # Every reachable function, the listed ones first, with the calls of its body
    order, tail, other = [], {}, {}
    todo = list(funcs)
    while todo:
        f = todo.pop(0)
        if f in tail:
            continue
        if f not in kd.kernel.defns:
            raise ValueError(f"Block {f} is not defined with kd.define")
        order.append(f)
        tail[f], other[f] = _calls(kd.kernel.defns[f].body)
        todo += tail[f] + other[f]
    callers = {f: [g for g in order if f in tail[g]] for f in order}
    roots = {funcs[0]} | {f for g in order for f in other[g]}
    while True:
        # A block belongs to the group of its tail callers
        owner = {r: r for r in roots}
        changed = True
        while changed:
            changed = False
            for f in order:
                known = {owner[g] for g in callers[f] if g in owner}
                if f not in owner and len(known) == 1:
                    owner[f], changed = known.pop(), True
        # Promote the first block without one group of callers, and start over
        bad = [
            f
            for f in order
            if f not in roots and len({owner.get(g) for g in callers[f]}) != 1
        ]
        if not bad:
            break
        roots.add(bad[0])
    return [[r] + [f for f in order if owner[f] == r != f] for r in order if r in roots]


type Funcs = smt.FuncDeclRef | Blocks | Sequence[Blocks]


def _funcs(funcs: Funcs) -> list[list[smt.FuncDeclRef]]:
    """Explicit lists of blocks, or the groups `contify` finds."""
    if isinstance(funcs, smt.FuncDeclRef) or all(
        isinstance(f, smt.FuncDeclRef) for f in funcs
    ):
        return contify(funcs)  # ty: ignore[invalid-argument-type]
    return [list(fs) for fs in funcs if not isinstance(fs, smt.FuncDeclRef)]


def emit(funcs: Funcs, visibility: str = "", regions: bool = False) -> str:
    """
    Print one `func.func` per list of blocks, whose first block is the entry. Given a function
    or a list of them, `contify` finds the functions and their blocks.

    With `regions`, each call is in an `scf.execute_region`, where inlining can put a function
    of several blocks. `compile` needs this, since `scf.if` and `linalg.generic` take one block.
    """
    funcs = _funcs(funcs)
    entries = {blocks[0]: _ident(blocks[0].name()) for blocks in funcs}
    return "\n".join(
        _Func(blocks, entries, regions).emit(visibility) for blocks in funcs
    )


# Reading


def _split(s: str) -> list[str]:
    """Split at commas outside brackets."""
    res, depth, start = [], 0, 0
    for i, c in enumerate(s):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif c == "," and depth == 0:
            res.append(s[start:i].strip())
            start = i + 1
    rest = s[start:].strip()
    return res + [rest] if rest else res


def parse_type(t: str) -> smt.SortRef:
    """
    The sort of an MLIR integer type.

    >>> parse_type("i1"), parse_type("i24")
    (Bool, BitVec(24))
    """
    m = re.fullmatch(r"i(\d+)", t.strip())
    if m is None:
        raise ValueError(f"Expected an integer type, got {t}")
    return smt.BoolSort() if m[1] == "1" else smt.BitVecSort(int(m[1]))


_VAL = r"%[\w$.-]+"
_HEADER = re.compile(r"\^([\w$.-]+)(?:\((.*)\))?:")
_FUNC = re.compile(r"func\.func (?:private )?@([\w$.-]+)\((.*)\)\s*->\s*(.*?)\s*\{")
_BIN = {
    "addi": lambda x, y: x + y,
    "subi": lambda x, y: x - y,
    "muli": lambda x, y: x * y,
}
_LOGIC = {  # on i1 and on wider integers
    "andi": (smt.And, lambda x, y: x & y),
    "ori": (smt.Or, lambda x, y: x | y),
    "xori": (smt.Xor, lambda x, y: x ^ y),
}
_READ_CMP = {
    "eq": lambda x, y: x == y,
    "ne": lambda x, y: x != y,
    "slt": lambda x, y: x < y,
    "sle": lambda x, y: x <= y,
    "sgt": lambda x, y: x > y,
    "sge": lambda x, y: x >= y,
    "ult": smt.ULT,
    "ule": smt.ULE,
    "ugt": smt.UGT,
    "uge": smt.UGE,
}


def _or(*cs: smt.BoolRef) -> smt.BoolRef:
    cs = tuple(c for c in cs if not smt.is_false(c))
    return smt.Or(*cs) if len(cs) > 1 else cs[0] if cs else smt.BoolVal(False)


def _undefined(op: str, x: smt.ExprRef, y: smt.ExprRef) -> smt.BoolRef | None:
    """
    When `arith` leaves an operation undefined. Division by zero and signed overflow are
    undefined behavior even when a `select` drops the result. A shift past the width is only
    poison, but `emit` never makes one, so it counts as undefined too.
    """
    if not (isinstance(x, smt.BitVecRef) and isinstance(y, smt.BitVecRef)):
        return None
    n = x.size()
    zero = smt.Eq(y, smt.BitVecVal(0, n))
    if op in ("divui", "remui"):
        return zero
    elif op in ("divsi", "remsi"):
        return smt.Or(zero, smt.And(x == 1 << (n - 1), y == -1))
    elif op in ("shli", "shrui", "shrsi"):
        return smt.UGE(y, n)
    return None


def _read_op(op: str, rest: str, env: dict[str, smt.ExprRef]) -> smt.ExprRef:
    """The term of one `arith` operation, given the terms of the values before it."""
    head, _, typ = rest.partition(" : ")
    if op == "arith.constant":
        if head.strip() in ("true", "false"):
            return smt.BoolVal(head.strip() == "true")
        s = parse_type(typ)
        if s == smt.BoolSort():
            return smt.BoolVal(int(head) % 2 == 1)
        return smt.BitVecVal(int(head) % 2 ** _width(s), _width(s))
    if op == "arith.cmpi":
        pred, head = head.split(",", 1)
        x, y = [env[v] for v in re.findall(_VAL, head)]
        return _READ_CMP[pred.strip()](x, y)
    args = [env[v] for v in re.findall(_VAL, head)]
    name = op.removeprefix("arith.")
    if name in ("extui", "extsi", "trunci"):
        src, dst = [parse_type(t) for t in typ.split(" to ")]
        n, m = _width(src), _width(dst)
        if name == "trunci":
            return smt.Extract(m - 1, 0, args[0])
        return (smt.ZeroExt if name == "extui" else smt.SignExt)(m - n, args[0])
    elif name == "select":
        return smt.If(*args)
    elif name in _LOGIC:
        bool_op, bv_op = _LOGIC[name]
        return bool_op(*args) if parse_type(typ) == smt.BoolSort() else bv_op(*args)
    x, y = args
    assert isinstance(x, smt.BitVecRef) and isinstance(y, smt.BitVecRef)
    if name in _BIN:
        return _BIN[name](x, y)
    # Where `_undefined` holds, these are the SMT-LIB operations, which is as good as any value
    ops = {
        "divui": smt.UDiv,
        "remui": smt.URem,
        "divsi": lambda x, y: x / y,
        "remsi": smt.SRem,
        "shli": lambda x, y: x << y,
        "shrui": smt.LShR,
        "shrsi": lambda x, y: x >> y,
    }
    if name in ops:
        return ops[name](x, y)
    raise ValueError(f"Unsupported MLIR operation {op} {rest}")


def _targets(s: str) -> list[tuple[str, list[str]]]:
    """The successors of a branch: labels and argument values."""
    res = []
    for t in _split(s):
        m = re.fullmatch(r"\^([\w$.-]+)(?:\((.*)\))?", t)
        if m:
            res.append((m[1], re.findall(_VAL, (m[2] or "").split(" : ")[0])))
    return res


# label, parameters, terminator, and when it runs an undefined operation
type Block = tuple[str, list[smt.ExprRef], str, list[smt.BoolRef]]


def read(
    text: str, funcs: Funcs
) -> list[list[tuple[list[smt.ExprRef], smt.ExprRef, smt.BoolRef]]]:
    """
    Read text printed by `emit`, or by an MLIR printer from it, back into terms.

    For each block it returns fresh parameters, the body in terms of them, in which jumps and
    `func.call` are calls to `funcs`, and when the block runs an operation that `arith` leaves
    undefined.

    >>> x = smt.BitVec("x", 8)
    >>> f = kd.define("mlir_arith_read_f", [x], smt.If(x > 0, x - 1, -x))
    >>> [[(ps, body, undefined)]] = read(emit([f]), [f])
    >>> smt.substitute(body, (ps[0], x)), undefined
    (If(0 < x, x - 1, 0 - x), False)
    """
    funcs = _funcs(funcs)
    entries = {f.name(): f for f in (blocks[0] for blocks in funcs)}
    parsed: list[list[Block]] = []
    envs: list[dict[str, smt.ExprRef]] = []  # SSA names are local to a function
    env: dict[str, smt.ExprRef] = {}
    # Open scf.if and scf.execute_region (with condition None): result, condition, and the
    # values and undefined conditions of the arms
    ifs: list[
        tuple[str, smt.BoolRef | None, list[smt.ExprRef], list[list[smt.BoolRef]]]
    ] = []
    for line in text.splitlines():
        line = re.sub(r"//.*$", "", line).strip()
        undef = (
            ifs[-1][3][-1]
            if ifs
            else parsed[-1][-1][3]
            if parsed and parsed[-1]
            else []
        )
        if m := re.fullmatch(rf"({_VAL}) = scf\.if ({_VAL}) -> \(.*\) \{{", line):
            c = env[m[2]]
            assert isinstance(c, smt.BoolRef)
            ifs.append((m[1], c, [], [[]]))
            continue
        elif m := re.fullmatch(
            rf"({_VAL}) = scf\.execute_region -> \(?[\w ,]*\)? \{{", line
        ):
            ifs.append((m[1], None, [], [[]]))
            continue
        elif line.startswith("scf.yield") and ifs:
            ifs[-1][2].append(env[re.findall(_VAL, line)[0]])
            continue
        elif line == "} else {" and ifs:
            ifs[-1][3].append([])
            continue
        elif line == "}" and ifs:
            res, c, vs, us = ifs.pop()
            outer = ifs[-1][3][-1] if ifs else parsed[-1][-1][3]
            if c is None:
                env[res] = vs[0]
                outer.extend(us[0])
                continue
            env[res] = smt.If(c, *vs)
            ut, ue = _or(*us[0]), _or(*us[1])
            if not (smt.is_false(ut) and smt.is_false(ue)):
                outer.append(smt.If(c, ut, ue))
            continue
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
            if m is None:
                raise ValueError(f"Unsupported MLIR line: {line}")
            res, op, rest = m.groups()
            op = op.removeprefix("func.")
            if op in ("cf.br", "cf.cond_br", "return"):
                label, ps, _, undef = parsed[-1][-1]
                parsed[-1][-1] = (label, ps, line, undef)
            elif op == "call" and res is not None:
                f = re.fullmatch(r"@([\w$.-]+)\((.*?)\) : .*", rest)
                assert f is not None, line
                env[res] = entries[f[1]](*[env[v] for v in re.findall(_VAL, f[2])])
            elif res is not None:
                env[res] = _read_op(op, rest, env)
                args = [env[v] for v in re.findall(_VAL, rest.partition(" : ")[0])]
                if (
                    len(args) == 2
                    and (u := _undefined(op.removeprefix("arith."), *args)) is not None
                ):
                    undef.append(u)
            else:
                raise ValueError(f"Unsupported MLIR line: {line}")
            continue
        params = []
        for arg in _split(block_args):
            name, typ = arg.split(":", 1)
            env[name.strip()] = smt.FreshConst(parse_type(typ), prefix=name.strip()[1:])
            params.append(env[name.strip()])
        parsed[-1].append((label, params, "", []))
    if len(parsed) != len(funcs):
        raise ValueError(f"Expected {len(funcs)} functions, read {len(parsed)}")
    return [_read_func(bs, fun[1:], env) for bs, fun, env in zip(funcs, parsed, envs)]


def _read_func(blocks: Blocks, fun: list[Block], env: dict[str, smt.ExprRef]):
    """The parameters and bodies of the blocks of one function, without its entry block."""
    index = {block[0]: n for n, block in enumerate(fun)}
    # Blocks without arguments that a cond_br goes to are part of the branch.
    # `emit` makes these for nested branches and for blocks without parameters.
    inline = {
        t
        for _, _, term, _ in fun
        if term.startswith("cf.cond_br")
        for t, args in _targets(term.partition(",")[2])
        if not args
    }
    real = [n for n, block in enumerate(fun) if block[0] not in inline]
    if len(real) != len(blocks):
        raise ValueError(f"Expected {len(blocks)} blocks, read {len(real)}")
    decl = {fun[n][0]: f for n, f in zip(real, blocks)}

    def worker(n: int) -> tuple[smt.ExprRef, smt.BoolRef]:
        """The value of a block and when it runs an undefined operation, up to the jumps."""
        _, _, term, undef = fun[n]
        here = _or(*undef)
        if term.startswith(("return", "func.return")):
            return env[re.findall(_VAL, term)[0]], here
        elif term.startswith("cf.br"):
            [target] = _targets(term.removeprefix("cf.br"))
            v, u = goto(*target)
            return v, _or(here, u)
        elif term.startswith("cf.cond_br"):
            cond, _, rest = term.removeprefix("cf.cond_br").partition(",")
            c = env[cond.strip()]
            (vt, ut), (ve, ue) = [goto(*t) for t in _targets(rest)]
            u = ut if ut.eq(ue) else smt.If(c, ut, ue)
            return smt.If(c, vt, ve), _or(here, u)
        raise ValueError(f"Block without a terminator: {term!r}")

    def goto(label: str, args: list[str]) -> tuple[smt.ExprRef, smt.BoolRef]:
        if label in decl:  # its own operations are checked with it
            return decl[label](*[env[a] for a in args]), smt.BoolVal(False)
        return worker(index[label])

    return [(fun[n][1], *worker(n)) for n in real]


def check(text: str, funcs: Funcs) -> list[kd.Proof]:
    """
    Read `text` back and prove for each block that it never runs an operation that `arith`
    leaves undefined, and that its result is its definition.

    >>> x = smt.BitVec("x", 8)
    >>> f = kd.define("mlir_arith_check_f", [x], smt.UDiv(x, x - 1))
    >>> check(emit([f]), [f])
    [|= ForAll(x!..., And(Not(If(...) == 0), mlir_arith_check_f(x!...) == If(...)))]
    """
    res = []
    for blocks, read_blocks in zip(_funcs(funcs), read(text, funcs)):
        for f, (params, body, undefined) in zip(blocks, read_blocks):
            ax = kd.kernel.defns[f].ax
            thm = f(*params) == body
            if not smt.is_false(undefined):
                thm = smt.And(smt.Not(undefined), thm)
            if not params:
                res.append(kd.prove(thm, by=[ax]))
                continue
            # xs fresh, |= P(xs) → ∀ps. P(ps), and P(xs) from one instance of the definition
            xs, ab = kd.kernel.herb(smt.ForAll(params, thm))
            res.append(kd.kernel.modus(ab, kd.prove(ab.thm.arg(0), by=[ax(*xs)])))
    return res


# Running with IREE

_DTYPES = {1: "bool", 8: "int8", 16: "int16", 32: "int32", 64: "int64"}


def _wrapper(f: smt.FuncDeclRef, name: str) -> str:
    """A public function on 0-dimensional tensors whose body IREE compiles to native code."""
    sorts = [f.domain(i) for i in range(f.arity())] + [f.range()]
    for s in sorts:
        if (1 if s == smt.BoolSort() else _width(s)) not in _DTYPES:
            raise ValueError(
                f"IREE functions take and return i1, i8, i16, i32 or i64, not {s}"
            )
    types = [mlir_type(s) for s in sorts]
    ts = [f"tensor<{t}>" for t in types]
    ins = [f"%in{i}" for i in range(f.arity())]
    scalars = [f"%x{i}" for i in range(f.arity())]
    call = f"func.call @{name}({', '.join(scalars)}) : ({', '.join(types[:-1])}) -> {types[-1]}"
    if not ins:  # nothing to map over: run in the interpreter
        return "\n".join(
            [
                f"func.func @{name}.run() -> {ts[-1]} {{",
                f"  %y = {call}",
                f"  %r = tensor.from_elements %y : {ts[-1]}",
                f"  return %r : {ts[-1]}",
                "}",
            ]
        )
    maps = ", ".join(["affine_map<() -> ()>"] * (f.arity() + 1))
    sig = ", ".join(f"{a}: {t}" for a, t in zip(ins, ts))
    bb = ", ".join(f"{x}: {t}" for x, t in zip(scalars, types))
    return "\n".join(
        [
            f"func.func @{name}.run({sig}) -> {ts[-1]} {{",
            f"  %init = tensor.empty() : {ts[-1]}",
            f"  %r = linalg.generic {{indexing_maps = [{maps}], iterator_types = []}}",
            f"      ins({', '.join(ins)} : {', '.join(ts[:-1])}) outs(%init : {ts[-1]}) {{",
            f"  ^bb0({bb}, %out: {types[-1]}):",
            # scf.execute_region can take the blocks of the function when it is inlined
            f"    %y = scf.execute_region -> {types[-1]} {{",
            f"      %c = {call}",
            f"      scf.yield %c : {types[-1]}",
            "    }",
            f"    linalg.yield %y : {types[-1]}",
            f"  }} -> {ts[-1]}",
            f"  return %r : {ts[-1]}",
            "}",
        ]
    )


def compile(
    funcs: Funcs, target_cpu: str = "host"
) -> dict[str, Callable[..., int | bool]]:
    """
    Compile the functions with IREE for this CPU. Returns callables by function name that
    take and return Python integers (bitvectors as unsigned) and Booleans.
    """
    import iree.compiler as ic
    import iree.runtime as rt
    import numpy as np
    from iree.compiler import ir
    from iree.compiler.passmanager import PassManager  # ty: ignore[missing-module-member]

    funcs = _funcs(funcs)
    entries = [blocks[0] for blocks in funcs]
    names = [_ident(f.name()) for f in entries]
    src = emit(funcs, visibility="private", regions=True)
    src += "\n".join(_wrapper(f, name) for f, name in zip(entries, names))
    with ir.Context():  # ty: ignore[missing-attribute]
        module = ir.Module.parse(src)  # ty: ignore[missing-attribute]
        # Without the canonicalizer, which would fold away the scf.execute_region
        PassManager.parse("builtin.module(inline{default-pipeline=}, symbol-dce)").run(
            module.operation
        )
        src = str(module)
    if "func.call" in src:
        raise ValueError(
            "IREE compiles only calls that inlining removes, not recursion outside tail position"
        )
    vmfb = ic.compile_str(
        src,
        target_backends=["llvm-cpu"],
        extra_args=[f"--iree-llvmcpu-target-cpu={target_cpu}"],
    )
    ctx = rt.SystemContext(config=rt.Config("local-sync"))
    ctx.add_vm_module(rt.VmModule.copy_buffer(ctx.instance, vmfb))

    def runner(f: smt.FuncDeclRef, run) -> Callable[..., int | bool]:
        sorts = [f.domain(i) for i in range(f.arity())]

        def to_numpy(v: int | bool, s: smt.SortRef):
            if s == smt.BoolSort():
                return np.array(bool(v))
            n = _width(s)
            v %= 1 << n
            return np.array(v - (1 << n) if v >> (n - 1) else v, dtype=_DTYPES[n])

        def call(*args: int | bool) -> int | bool:
            if len(args) != f.arity():
                raise TypeError(
                    f"{f.name()} takes {f.arity()} arguments, got {len(args)}"
                )
            r = run(*[to_numpy(v, s) for v, s in zip(args, sorts)]).to_host()
            if f.range() == smt.BoolSort():
                return bool(r)
            return int(r) % (1 << _width(f.range()))

        return call

    return {
        f.name(): runner(f, ctx.modules.module[f"{name}.run"])
        for f, name in zip(entries, names)
    }
