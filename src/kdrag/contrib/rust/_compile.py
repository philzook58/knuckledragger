"""Translate Knuckledragger terms to Rust, with one rule for memory.

The last use of a value moves it, and any other use clones it, which is a reference count. To know which
use is last, code is printed from its end to its start, and ``live`` has the variables used later.
``rustc`` checks this: a mistake is a compile error, not a wrong answer. Moving is what makes arrays fast,
because ``store`` writes in place when it gets the only reference.

Two things make more uses the last one:

- A value whose fields are used, but not the whole of it, is taken apart: ``let S { a, b } = s;``.
- A parameter that a function only looks at is a ``&T``.

Arithmetic, equality, and what a node or a table is are the business of the Rust types in ``common.rs``.
"""

import ctypes
import re
from dataclasses import dataclass, field

import z3

import kdrag as kd
import kdrag.smt as smt

Term = smt.ExprRef

KEYWORDS = set(
    "as async await become box break const continue crate do dyn else enum extern false final fn for if impl"
    " in let loop macro match mod move mut override priv pub ref return self Self static struct super trait"
    " true try type typeof unsafe unsized use virtual where while yield gen abstract".split()
)
RESERVED = set(
    "B U8 U16 U32 U64 U128 Bits Int Char F32 F64 In P Seq Dense Map Array Clone Debug PartialEq Eq Hash"
    " bit ch store text trap distinct main rt".split()
)

# Operators: how to print one applied to {0} and {1}. {R} is the Rust type of the result, {p} a parameter.
# {b0} is {0} without parentheses around it. With more than two arguments, an operator associates to the left.
_OPS = {
    z3.Z3_OP_TRUE: "true", z3.Z3_OP_FALSE: "false", z3.Z3_OP_NOT: "(!{0})", z3.Z3_OP_XOR: "({0} ^ {1})",
    z3.Z3_OP_ADD: "({0} + {1})", z3.Z3_OP_SUB: "({0} - {1})", z3.Z3_OP_MUL: "({0} * {1})",
    z3.Z3_OP_IDIV: "({0} / {1})", z3.Z3_OP_MOD: "({0} % {1})", z3.Z3_OP_UMINUS: "(-{0})",
    z3.Z3_OP_LE: "({0} <= {1})", z3.Z3_OP_LT: "({0} < {1})", z3.Z3_OP_GE: "({0} >= {1})", z3.Z3_OP_GT: "({0} > {1})",
    z3.Z3_OP_BADD: "({0} + {1})", z3.Z3_OP_BSUB: "({0} - {1})", z3.Z3_OP_BMUL: "({0} * {1})",
    z3.Z3_OP_BUDIV: "({0} / {1})", z3.Z3_OP_BUREM: "({0} % {1})", z3.Z3_OP_BNEG: "(-{0})", z3.Z3_OP_BNOT: "(!{0})",
    z3.Z3_OP_BAND: "({0} & {1})", z3.Z3_OP_BOR: "({0} | {1})", z3.Z3_OP_BXOR: "({0} ^ {1})",
    z3.Z3_OP_BNAND: "(!({0} & {1}))", z3.Z3_OP_BNOR: "(!({0} | {1}))", z3.Z3_OP_BXNOR: "(!({0} ^ {1}))",
    z3.Z3_OP_BSHL: "({0} << {1})", z3.Z3_OP_BLSHR: "({0} >> {1})", z3.Z3_OP_BASHR: "{0}.ashr({b1})",
    z3.Z3_OP_BSDIV: "{0}.sdiv({b1})", z3.Z3_OP_BSREM: "{0}.srem({b1})", z3.Z3_OP_BSMOD: "{0}.smod({b1})",
    z3.Z3_OP_EXT_ROTATE_LEFT: "{0}.rotl({b1})", z3.Z3_OP_EXT_ROTATE_RIGHT: "{0}.rotr({b1})",
    z3.Z3_OP_ROTATE_LEFT: "{0}.rotl(<{R}>::new({p}))", z3.Z3_OP_ROTATE_RIGHT: "{0}.rotr(<{R}>::new({p}))",
    z3.Z3_OP_ULEQ: "({0} <= {1})", z3.Z3_OP_ULT: "({0} < {1})", z3.Z3_OP_UGEQ: "({0} >= {1})",
    z3.Z3_OP_UGT: "({0} > {1})", z3.Z3_OP_SLEQ: "({0}.signed() <= {1}.signed())",
    z3.Z3_OP_SLT: "({0}.signed() < {1}.signed())", z3.Z3_OP_SGEQ: "({0}.signed() >= {1}.signed())",
    z3.Z3_OP_SGT: "({0}.signed() > {1}.signed())", z3.Z3_OP_BCOMP: "bit::<{R}>({0} == {1})",
    z3.Z3_OP_BREDOR: "bit::<{R}>({0} != ({0} ^ {0}))", z3.Z3_OP_BREDAND: "bit::<{R}>(!{0} == ({0} ^ {0}))",
    z3.Z3_OP_ZERO_EXT: "{0}.zext::<{R}>()", z3.Z3_OP_SIGN_EXT: "{0}.sext::<{R}>()",
    z3.Z3_OP_BV2INT: "{0}.to_int()", z3.Z3_OP_SBV2INT: "{0}.to_sint()", z3.Z3_OP_INT2BV: "{0}.bits::<{R}>()",
    z3.Z3_OP_CHAR_TO_INT: "{0}.to_int()", z3.Z3_OP_CHAR_TO_BV: "{0}", z3.Z3_OP_CHAR_FROM_BV: "{0}.to_char()", z3.Z3_OP_CHAR_LE: "({0} <= {1})",
    z3.Z3_OP_CHAR_IS_DIGIT: "(ch('0') <= {0} && {0} <= ch('9'))",
    z3.Z3_OP_FPA_ADD: "({0} + {1})", z3.Z3_OP_FPA_SUB: "({0} - {1})", z3.Z3_OP_FPA_MUL: "({0} * {1})",
    z3.Z3_OP_FPA_DIV: "({0} / {1})", z3.Z3_OP_FPA_NEG: "(-{0})", z3.Z3_OP_FPA_ABS: "{R}({0}.0.abs())",
    z3.Z3_OP_FPA_SQRT: "{R}({0}.0.sqrt())", z3.Z3_OP_FPA_EQ: "{0}.feq({b1})", z3.Z3_OP_FPA_MIN: "{0}.min({b1})", z3.Z3_OP_FPA_MAX: "{0}.max({b1})", z3.Z3_OP_FPA_LT: "({0} < {1})",
    z3.Z3_OP_FPA_GT: "({0} > {1})", z3.Z3_OP_FPA_LE: "({0} <= {1})", z3.Z3_OP_FPA_GE: "({0} >= {1})",
    z3.Z3_OP_FPA_IS_NAN: "{0}.0.is_nan()", z3.Z3_OP_FPA_IS_INF: "{0}.0.is_infinite()",
    z3.Z3_OP_FPA_IS_ZERO: "({0}.0 == 0.0)", z3.Z3_OP_FPA_IS_NORMAL: "{0}.0.is_normal()",
    z3.Z3_OP_FPA_IS_SUBNORMAL: "{0}.0.is_subnormal()", z3.Z3_OP_FPA_IS_NEGATIVE: "{0}.negative()",
    z3.Z3_OP_FPA_IS_POSITIVE: "{0}.positive()", z3.Z3_OP_FPA_TO_IEEE_BV: "{0}.to_bits::<{R}>()",
    z3.Z3_OP_FPA_TO_FP_UNSIGNED: "{R}({0}.get() as {f})", z3.Z3_OP_CONST_ARRAY: "<{R}>::k({b0})",
    z3.Z3_OP_SEQ_EMPTY: "<{R}>::from(vec![])", z3.Z3_OP_SEQ_UNIT: "Seq::from(vec![{0}])",
    z3.Z3_OP_SEQ_LENGTH: "{0}.length()", z3.Z3_OP_SEQ_NTH: "{0}.at({b1})",
    z3.Z3_OP_SEQ_AT: "{0}.extract({b1}, Int(1))", z3.Z3_OP_SEQ_EXTRACT: "{0}.extract({b1}, {b2})",
    z3.Z3_OP_SEQ_CONTAINS: "{0}.contains_seq({b1})",
}  # fmt: skip
_NAMED = {  # what z3 makes when it knows the divisor is not 0 or the index is in range
    "bvudiv_i": z3.Z3_OP_BUDIV, "bvurem_i": z3.Z3_OP_BUREM, "bvsdiv_i": z3.Z3_OP_BSDIV,
    "bvsrem_i": z3.Z3_OP_BSREM, "bvsmod_i": z3.Z3_OP_BSMOD, "seq.nth_i": z3.Z3_OP_SEQ_NTH,
}  # fmt: skip
_LAZY = (z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_IMPLIES)
_IS = (z3.Z3_OP_DT_IS, z3.Z3_OP_DT_RECOGNISER)
_HIGHER = {z3.Z3_OP_SEQ_MAP: "map", z3.Z3_OP_SEQ_MAPI: "mapi", z3.Z3_OP_SEQ_FOLDL: "foldl"}  # fmt: skip

# How a value is wanted: to keep, as a `&T`, or as anything one can call a `&self` method on
OWN, REF, READ = "own", "ref", "read"
_LOOKS = {  # the arguments these only look at
    z3.Z3_OP_SELECT: 1, z3.Z3_OP_SEQ_LENGTH: 1, z3.Z3_OP_SEQ_NTH: 1, z3.Z3_OP_SEQ_AT: 1,
    z3.Z3_OP_SEQ_EXTRACT: 1, z3.Z3_OP_DT_IS: 1, z3.Z3_OP_DT_RECOGNISER: 1,
}  # fmt: skip


def _kind(t: Term) -> int:
    if not smt.is_app(t):
        return -1
    kind = t.decl().kind()
    return _NAMED.get(t.decl().name(), kind) if kind == z3.Z3_OP_INTERNAL else kind


def _scalar(sort: smt.SortRef) -> bool:
    return not isinstance(sort, (smt.DatatypeSortRef, smt.SeqSortRef, smt.ArraySortRef))


def _word(name: str) -> str:
    """``name`` as an identifier. ``open_binder`` and ``define`` end theirs in ``!n``."""
    name = (
        re.sub(r"\W", "_", re.sub(r"!\d+$", "", name), flags=re.ASCII).lstrip("_")
        or "x"
    )
    return "_" + name if name[0].isdigit() or name in KEYWORDS else name


def _bare(code: str) -> str:
    """``code`` without parentheses around the whole of it."""
    depth = 0
    for i, c in enumerate(code):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            return code[1:-1] if i > 0 and i == len(code) - 1 else code
    return code


def _list(codes: list[str]) -> str:
    return ", ".join(map(_bare, codes))


def _braces(code: str) -> str:
    return code if code.startswith("{") else f"{{ {_bare(code)} }}"


def _char(c: int) -> str:
    """A character of a literal. Without parentheses, so that ``_bare`` can count them."""
    plain = chr(c).isascii() and chr(c).isprintable() and chr(c) not in "\"'\\()"
    return chr(c) if plain else f"\\u{{{c:x}}}"


def _atom(code: str) -> str:
    return f"({code})" if code.startswith(("if ", "{")) else code


@dataclass(eq=False)
class Var:
    """``kind`` is OWN, REF for a ``&T``, or READ for what a closure captured, which others still use."""

    name: str
    term: Term
    kind: str = OWN


@dataclass(eq=False)
class Function:
    name: str
    decl: smt.FuncDeclRef | None
    params: list[Term]
    body: Term
    borrows: list[bool] = field(default_factory=list)


class Program:
    """The Rust types and functions needed so far."""

    def __init__(self, dense: int = 16, clone: bool = True):
        self.dense, self.clone = dense, clone
        self.globals: set[str] = set(RESERVED)
        self.locals: set[str] = set()
        self.types: dict[int, str] = {}
        self.datatypes: list[smt.DatatypeSortRef] = []
        self.parts: dict[
            int, tuple[int, str]
        ] = {}  # of a constructor or accessor: its number, and its name
        self.functions: dict[int, Function] = {}
        self.pending: list[Function] = []
        self.definitions: list[kd.kernel.Unfolding] = []
        self.code: list[str] = []
        self.keep_alive: list = []  # z3 reuses the id of a term that was freed

    def fresh(self, name: str) -> str:
        """A name for a type or function, which no variable has: a variable would hide it."""
        name = base = _word(name)
        n = 2
        while name in self.globals or name in self.locals:
            name, n = f"{base}_{n}", n + 1
        self.globals.add(name)
        return name

    # Types

    def rust(self, sort: smt.SortRef) -> str:
        """The Rust type of ``sort``."""
        if isinstance(sort, smt.BitVecSortRef):
            w = sort.size()
            bits = next((b for b in (8, 16, 32, 64, 128) if w <= b), None)
            if bits is None:
                raise NotImplementedError(f"no Rust integer has {w} bits")
            return f"U{w}" if w == bits else f"B<u{bits}, {w}>"
        if isinstance(sort, smt.FPSortRef) and (sort.ebits(), sort.sbits()) in (
            (8, 24),
            (11, 53),
        ):
            return f"F{sort.ebits() + sort.sbits()}"
        if isinstance(sort, smt.CharSortRef):
            return "Char"
        if isinstance(sort, smt.DatatypeSortRef):
            return self.types.get(sort.get_id()) or self.declare(sort)
        if isinstance(sort, smt.SeqSortRef):
            return f"Seq<{self.rust(sort.basis())}>"
        if isinstance(sort, smt.ArraySortRef):
            domains = smt.domains(sort)
            key = ", ".join(self.rust(d) for d in domains)
            small = (
                isinstance(domains[0], smt.BitVecSortRef)
                and domains[0].size() <= self.dense
            )
            if len(domains) == 1 and small and _scalar(sort.range()):
                return f"Dense<{key}, {self.rust(sort.range())}>"
            return f"Map<{key if len(domains) == 1 else f'({key})'}, {self.rust(sort.range())}>"
        if sort.kind() in (z3.Z3_BOOL_SORT, z3.Z3_INT_SORT):
            return "bool" if sort.kind() == z3.Z3_BOOL_SORT else "Int"
        raise NotImplementedError(f"no Rust type for sort {sort}")

    def declare(self, sort: smt.DatatypeSortRef) -> str:
        """Print the type of ``sort``: a struct if it has one constructor, else an enum with a struct for
        the fields of each constructor, behind a pointer if it is recursive."""
        self.keep_alive.append(sort)
        name = self.types[sort.get_id()] = self.fresh(sort.name())
        constructors = [sort.constructor(i) for i in range(sort.num_constructors())]
        derive = "Debug, PartialEq, Eq, Hash" + (
            ", Clone" * (self.clone or not self._has_array(sort, set()))
        )
        derive = f"#[derive({derive})]\n" if self.clone or "Clone" in derive else ""
        variants = []
        for i, c in enumerate(constructors):
            struct = name
            if len(constructors) > 1:
                struct = self.fresh(f"{name}_{c.name()}") if c.arity() else ""
                recursive = any(
                    self._reaches(c.domain(j), sort, set()) for j in range(c.arity())
                )
                box = "P" if recursive else "In"
                variants.append(
                    _word(c.name()) + (f"({box}<{struct}>)" if struct else "")
                )
                variant = f"{name}::{_word(c.name())}"
                self.parts[c.get_id()] = (
                    i,
                    f"{variant}({box}::new({struct} {{0}}))" if struct else variant,
                )
                self.parts[sort.recognizer(i).get_id()] = (
                    i,
                    f"{variant}(..)" if struct else variant,
                )
            else:
                self.parts[c.get_id()] = i, f"{name} {{0}}"
                self.parts[sort.recognizer(i).get_id()] = i, "_"
            fields: list[str] = []
            for j in range(c.arity()):
                f = _word(sort.accessor(i, j).name())
                fields.append(f if f not in fields else f"{f}_{j}")
                self.parts[sort.accessor(i, j).get_id()] = i, fields[-1]
            types = [self.rust(c.domain(j)) for j in range(c.arity())]
            if struct:
                inside = "".join(f"pub {f}: {t}, " for f, t in zip(fields, types))
                self.code.append(f"{derive}pub struct {struct} {{ {inside} }}\n")
        if variants:
            self.code.append(f"{derive}pub enum {name} {{ {', '.join(variants)} }}\n")
        return name

    def _reaches(self, source, target, seen: set[int]) -> bool:
        """Is a value of ``target`` stored inside one of ``source``? Seq and Array are pointers already."""
        if not isinstance(source, smt.DatatypeSortRef) or source.get_id() in seen:
            return False
        seen.add(source.get_id())
        parts = [c.domain(j) for i in range(source.num_constructors()) for c in [source.constructor(i)] for j in range(c.arity())]  # fmt: skip
        return source == target or any(self._reaches(p, target, seen) for p in parts)

    def _has_array(self, sort, seen: set[int]) -> bool:
        if not isinstance(sort, smt.DatatypeSortRef) or sort.get_id() in seen:
            return isinstance(sort, smt.ArraySortRef)
        seen.add(sort.get_id())
        parts = [c.domain(j) for i in range(sort.num_constructors()) for c in [sort.constructor(i)] for j in range(c.arity())]  # fmt: skip
        return any(self._has_array(p, seen) for p in parts)

    # Functions

    def add(self, name: str, params: list[Term], body: Term, decl=None) -> Function:
        """Compile ``params |-> body`` into a function called ``name``, or something like it."""
        body = self.expand(body)
        f = Function(self.fresh(name), decl, params, body)
        self.keep_alive.append((params, body, decl))
        if decl is not None:
            self.functions[decl.get_id()] = f
        # Borrow each parameter, until one turns out to be consumed.
        f.borrows = [not _scalar(p.sort()) for p in params]
        while consumed := [i for i in self.consumes(f) if f.borrows[i]]:
            for i in consumed:
                f.borrows[i] = False
        self.pending.append(f)
        return f

    def function(self, decl: smt.FuncDeclRef) -> Function | None:
        """The Rust function of a defined symbol."""
        if decl.get_id() not in self.functions:
            equation = kd.definitions.code_definition(decl)
            if equation is None:
                return None
            self.definitions.append(equation)
            self.add(decl.name(), equation.args, equation.body, decl)
        return self.functions[decl.get_id()]

    def consumes(self, f: Function) -> set[int]:
        """The parameters that ``f`` keeps, or parts of which it does."""
        params = {p.get_id(): i for i, p in enumerate(f.params)}
        out: set[int] = set()
        todo, seen = [(f.body, OWN)], set()

        def root(t: Term) -> int | None:
            while _kind(t) == z3.Z3_OP_DT_ACCESSOR:
                t = t.arg(0)
            return params.get(t.get_id())

        while todo:
            t, mode = todo.pop()
            if (
                (t.get_id(), mode) in seen
                or _scalar(t.sort())
                and root(t) is not None
                or not smt.is_app(t)
            ):
                continue
            seen.add((t.get_id(), mode))
            i = root(t)
            if i is not None:
                if mode == OWN:
                    out.add(i)
                continue
            if _kind(t) == z3.Z3_OP_ITE:
                todo += [(t.arg(0), OWN), (t.arg(1), mode), (t.arg(2), mode)]
                continue
            todo += zip(t.children(), self.modes(t))
            if (
                f.decl is not None and t.decl() == f.decl
            ):  # in a loop, `&T` can only become a part of itself
                out |= {
                    i
                    for i, a in enumerate(t.children())
                    if f.borrows[i] and root(a) != i
                }
        return out

    def modes(self, t: Term) -> list[str]:
        """How ``t`` wants its arguments."""
        kind, args = _kind(t), t.children()
        if kind in (z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT):
            return [OWN if _scalar(a.sort()) else REF for a in args]
        if kind in _HIGHER:
            return [OWN] * (len(args) - 1) + [READ]
        if kind == z3.Z3_OP_SEQ_CONCAT:
            return [OWN] + [
                OWN if _kind(a) == z3.Z3_OP_SEQ_UNIT else REF for a in args[1:]
            ]
        if kind == z3.Z3_OP_SEQ_CONTAINS:
            return [READ, REF]
        if (
            kind == z3.Z3_OP_UNINTERPRETED
            and (f := self.function(t.decl())) is not None
        ):
            return [REF if b else OWN for b in f.borrows]
        looks = _LOOKS.get(kind, 0)
        return [READ] * looks + [OWN] * (len(args) - looks)

    def expand(self, body: Term) -> Term:
        """Field updates as constructors. A value built by another constructor stays the same."""
        done: dict[int, Term] = {}

        def go(t: Term) -> Term:
            if t.get_id() not in done:
                new = t
                if smt.is_app(t):
                    args = [go(a) for a in t.children()]
                    if any(not a.eq(b) for a, b in zip(args, t.children())):
                        new = t.decl()(*args)
                    if _kind(t) == z3.Z3_OP_DT_UPDATE_FIELD:
                        sort, x = t.sort(), args[0]
                        self.rust(sort)
                        accessor = t.decl().params()[0]
                        i, _ = self.parts[accessor.get_id()]
                        fields = [
                            sort.accessor(i, k)
                            for k in range(sort.constructor(i).arity())
                        ]
                        new = sort.constructor(i)(
                            *(args[1] if f.eq(accessor) else f(x) for f in fields)
                        )
                        if sort.num_constructors() > 1:
                            new = smt.If(sort.recognizer(i)(x), new, x)
                done[t.get_id()] = new
                self.keep_alive.append(new)
            return done[t.get_id()]

        return go(body)

    def source(self) -> str:
        """All the types and functions."""
        while self.pending:
            f = self.pending.pop()
            printer = _Printer(self, f.decl)
            params = [
                printer.variable(p.decl().name(), p, REF if b else OWN)
                for p, b in zip(f.params, f.borrows)
            ]
            printer.loops = printer.jumps(f.body)
            body = printer.block(f.body, set(), tail=True)
            types = ["&" * b + self.rust(p.sort()) for p, b in zip(f.params, f.borrows)]
            if printer.loops:
                body = f"{{ loop {_braces(body)} }}"
            mut = "mut " if printer.loops else ""
            head = ", ".join(f"{mut}{v.name}: {t}" for v, t in zip(params, types))
            self.code.append(
                f"#[inline]\npub fn {f.name}({head}) -> {self.rust(f.body.sort())} {_braces(body)}\n"
            )
        return "\n".join(self.code)


class _Printer:
    """The code of one function. ``live`` has the names of the variables used after what is printed, and
    printing a term adds what it uses."""

    def __init__(self, program: Program, decl: smt.FuncDeclRef | None = None):
        self.program, self.decl = program, decl
        self.env: dict[int, Var] = {}
        self.names: set[str] = set()
        self._depth: dict[int, int] = {}
        self._strict: dict[int, dict[int, Term]] = {}
        self.loops = False

    def variable(self, name: str, t: Term, kind: str = OWN) -> Var:
        name = base = _word(name)
        n = 2
        while name in self.program.globals or name in self.names:
            name, n = f"{base}{n}", n + 1
        self.names.add(name)
        self.program.locals.add(name)
        self.program.keep_alive.append(t)
        self.env[t.get_id()] = var = Var(name, t, kind)
        return var

    def jumps(self, t: Term) -> bool:
        """Is a call of the function itself in tail position?"""
        if _kind(t) == z3.Z3_OP_ITE:
            return any(map(self.jumps, t.children()[1:]))
        return self.decl is not None and smt.is_app(t) and t.decl() == self.decl

    # What a block binds

    def reads(self, t: Term) -> bool:
        """Is ``t`` a scalar found by looking at a value that may be moved?"""
        if not _scalar(t.sort()) or _kind(t) in _IS:
            return False
        if _kind(t) in (z3.Z3_OP_ITE, *_LAZY):
            return self.depth(t) > 0
        roots = [self.root(a) for a in t.children() if not _scalar(a.sort())]
        return any(v is not None and v.kind == OWN for v in roots)

    def depth(self, t: Term) -> int:
        """How many heap values are made one from the other to get ``t``, with a variable as the first."""
        if t.get_id() not in self._depth:
            below = max((self.depth(a) for a in t.children()), default=0)
            self._depth[t.get_id()] = below + (
                not _scalar(t.sort()) and _kind(t) != z3.Z3_OP_DT_ACCESSOR
            )
        return self._depth[t.get_id()]

    def strict(self, t: Term) -> dict[int, Term]:
        """What is evaluated whenever ``t`` is, arguments first."""
        key = t.get_id()
        if key not in self._strict:
            out: dict[int, Term] = {}
            if _kind(t) == z3.Z3_OP_ITE:
                cond, then, other = map(self.strict, t.children())
                out = cond | {k: v for k, v in then.items() if k in other}
            elif smt.is_app(t):
                for a in t.children()[: 1 if _kind(t) in _LAZY else None]:
                    out |= self.strict(a)
            self._strict[key] = out | {key: t}
        return self._strict[key]

    def parents(self, t: Term) -> dict[int, list[Term]]:
        """What each term in ``t`` is used by, leaving out what is inside a variable."""
        out: dict[int, list[Term]] = {t.get_id(): []}
        todo = [t]
        while todo:
            t = todo.pop()
            if t.get_id() in self.env:
                continue
            for a in t.children():
                if a.get_id() not in out:
                    out[a.get_id()] = []
                    todo.append(a)
                out[a.get_id()].append(t)
        return out

    def block(self, t: Term, live: set[str], tail: bool = False) -> str:
        """``{ let ...; t }``."""
        outer = self.env
        strict, parents = self.strict(t), self.parents(t)
        self.env = dict(outer)
        after = set(live)
        lets: list[
            tuple[Var, list[Var]]
        ] = []  # a variable and its value, or its fields

        def take_apart(x: Var) -> None:
            """Bind the fields of ``x`` if nothing uses the whole of it, and a field is kept."""
            sort, users = x.term.sort(), parents.get(x.term.get_id(), [])
            if (
                x.kind != OWN
                or x.name in after
                or not isinstance(sort, smt.DatatypeSortRef)
            ):
                return
            if any(_kind(u) != z3.Z3_OP_DT_ACCESSOR for u in users) or all(
                _scalar(u.sort()) for u in users
            ):
                return
            self.program.rust(sort)
            known = [
                u for u in users if u.get_id() in strict or sort.num_constructors() == 1
            ]
            if known:
                i, _ = self.program.parts[known[0].decl().get_id()]
                accessors = [
                    sort.accessor(i, j) for j in range(sort.constructor(i).arity())
                ]
                fields = [self.variable(f.name(), f(x.term)) for f in accessors]
                lets.append((x, fields))
                for f in fields:
                    take_apart(f)

        def bind(a: Term) -> None:
            """Bind ``a`` if it is shared or reads something, after what is in it."""
            key = a.get_id()
            if key in done or key in self.env or key not in parents:
                return
            done.add(key)
            for b in a.children():
                bind(b)
            shared = key in strict and (len(parents[key]) > 1 or self.reads(a))
            if not a.eq(t) and shared and a.children():
                if not self.is_place(a) or _scalar(a.sort()):
                    x = self.variable("t", a)
                    lets.append((x, []))
                    take_apart(x)

        for x in list(self.env.values()):
            take_apart(x)
        done: set[int] = set()
        # What reads a value goes before what may consume it.
        for a in sorted(strict.values(), key=self.depth):
            bind(a)

        if (
            lets and _kind(t) == z3.Z3_OP_ITE
        ):  # a condition bound just before its only use
            x, fields = lets[-1]
            if (
                not fields
                and x.term.eq(t.arg(0))
                and len(parents[x.term.get_id()]) == 1
            ):
                lets.pop()
                del self.env[x.term.get_id()]

        lines = [self.expr(t, live, OWN, tail)]
        new = t.get_id() not in self.env
        if (
            tail
            and self.loops
            and not (new and (_kind(t) == z3.Z3_OP_ITE or self.jumps(t)))
        ):
            lines = [f"return {_bare(lines[0])}"]
        for x, fields in reversed(lets):
            if fields:
                used = [f for f in fields if f.name in live]
                if used:
                    live.difference_update(f.name for f in used)
                    lines.append(self.destructure(x, fields, used))
                    live.add(x.name)
            elif x.name in live:
                live.discard(x.name)
                lines.append(
                    f"let {x.name} = {_bare(self.app(x.term, live, OWN, False))};"
                )
        self.env = outer
        if len(lines) == 1:
            return lines[0]
        lines[0] = lines[0][2:-2] if lines[0].startswith("{ ") else _bare(lines[0])
        return "{ " + "\n".join(reversed(lines)) + " }"

    def destructure(self, x: Var, fields: list[Var], used: list[Var]) -> str:
        parts = self.program.parts
        i, _ = parts[fields[0].term.decl().get_id()]
        names = [(parts[f.term.decl().get_id()][1], f.name) for f in used]
        inside = ", ".join(a if a == b else f"{a}: {b}" for a, b in names)
        dots = "" if len(used) == len(fields) else ", .."
        sort = x.term.sort()
        struct = self.program.rust(sort)
        value = x.name
        if sort.num_constructors() > 1:
            variant, struct = self.variant(sort, i)
            value = f"open!({variant}, {x.name})"
        return f"let {struct} {{ {inside}{dots} }} = {value};"

    def variant(self, sort, i: int) -> tuple[str, str]:
        """The names of a constructor and of the struct of its fields."""
        code = self.program.parts[sort.constructor(i).get_id()][1]
        return code.split("(")[0], code.split("::new(")[1].split(" ")[0]

    # Terms

    def root(self, t: Term) -> Var | None:
        """The variable that ``t`` is, or is a part of."""
        while _kind(t) == z3.Z3_OP_DT_ACCESSOR and t.get_id() not in self.env:
            t = t.arg(0)
        return self.env.get(t.get_id())

    def is_place(self, t: Term) -> bool:
        return self.root(t) is not None

    def expr(self, t: Term, live: set[str], mode: str = OWN, tail: bool = False) -> str:
        """The code of ``t``, which is used as ``mode`` says."""
        var = self.env.get(t.get_id())
        if var is None:
            return self.app(t, live, mode, tail)
        later = var.name in live
        live.add(var.name)
        if _scalar(t.sort()) or mode == READ:
            return var.name
        if mode == REF:
            return var.name if var.kind == REF else f"&{var.name}"
        return var.name if var.kind == OWN and not later else f"{var.name}.clone()"

    def args(
        self, terms: list[Term], modes: list[str], live: set[str], sort: bool = False
    ) -> list[str]:
        """Arguments run from left to right, so they are printed from right to left. With ``sort``, the caller
        prints scalars first. What is borrowed is so until the last argument is there."""
        order = sorted(
            range(len(terms)), key=lambda i: sort and not _scalar(terms[i].sort())
        )
        for a, mode in zip(terms, modes):
            if mode != OWN and self.is_place(a):
                self.expr(a, live, mode)
        out = {i: _atom(self.expr(terms[i], live, modes[i])) for i in reversed(order)}
        return [out[i] for i in range(len(terms))]

    def app(self, t: Term, live: set[str], mode: str, tail: bool) -> str:
        kind = _kind(t)
        if kind == z3.Z3_OP_DT_ACCESSOR:
            return self.accessor(t, live, mode)
        if kind == z3.Z3_OP_ITE:
            code = self.ite(t, live, tail)
        elif isinstance(t, smt.QuantifierRef) and t.is_lambda():
            typ = self.program.rust(t.sort())
            code = self.closure(
                t,
                live,
                "{0}" if typ.startswith("Dense") else "move {0}",
                f"<{typ}>::lambda({{0}})",
            )
        elif not smt.is_app(t):
            raise NotImplementedError(f"cannot compile the quantifier {t}")
        elif kind in _LAZY:
            code = self.lazy(t, kind, live)
        else:
            code = self.call(t, kind, live, tail)
        return f"&{_atom(code)}" if mode == REF and not _scalar(t.sort()) else code

    def accessor(self, t: Term, live: set[str], mode: str) -> str:
        """A field, of a place if ``t.arg(0)`` is one, or else of a value that is thrown away."""
        x, sort = t.arg(0), t.arg(0).sort()
        self.program.rust(sort)
        i, name = self.program.parts[t.decl().get_id()]
        place = self.is_place(x)
        code = _atom(self.expr(x, live, READ if place else OWN))
        if sort.num_constructors() > 1:
            code = f"{'get' if place else 'open'}!({self.variant(sort, i)[0]}, {code})"
        code = f"{code}.{name}"
        if _scalar(t.sort()) or mode == READ:
            return code
        return f"&{code}" if mode == REF else code + ".clone()" * place

    def ite(self, t: Term, live: set[str], tail: bool) -> str:
        cond, then, other = t.children()
        inside = set(live)
        yes, no = self.block(then, inside, tail), self.block(other, live, tail)
        live |= inside
        yes, no = _braces(yes), _braces(no)
        if no.startswith("{ if ") and _kind(other) == z3.Z3_OP_ITE:
            no = no[2:-2]
        test = _atom(self.expr(cond, live))
        return f"if {test if '{' in test else _bare(test)} {yes} else {no}"

    def lazy(self, t: Term, kind: int, live: set[str]) -> str:
        """``&&`` or ``||``: only the first part always runs."""
        codes = []
        for a in reversed(t.children()[1:]):
            inside = set(live)
            codes.append(_atom(self.block(a, inside)))
            live |= inside
        if t.num_args():
            first = _atom(self.expr(t.arg(0), live))
            codes.append(f"!{first}" if kind == z3.Z3_OP_IMPLIES else first)
        op = " && " if kind == z3.Z3_OP_AND else " || "
        return (
            f"({op.join(reversed(codes))})"
            if codes
            else str(kind == z3.Z3_OP_AND).lower()
        )

    def closure(self, t: Term, live: set[str], head: str, wrap: str) -> str:
        """``wrap`` around a closure for the function ``t``. One that moves its variables gets its own."""
        if not (isinstance(t, smt.QuantifierRef) and t.is_lambda()):
            f = _atom(self.expr(t, live, READ))
            names = ", ".join(f"x{i}" for i in range(len(smt.domains(t.sort()))))
            return wrap.format(
                f"|{names}| {f}.select({f'({names})' if ',' in names else names})"
            )
        variables, body = kd.utils.open_binder(t)
        body = self.program.expand(body)
        self.program.keep_alive += [variables, body]
        outer, decl, self.decl = self.env, self.decl, None
        moves = head.startswith("move")
        self.env = {
            k: Var(v.name, v.term, REF if v.kind == REF and not moves else READ)
            for k, v in outer.items()
        }
        names = [self.variable(x.decl().name(), x).name for x in variables]
        inside: set[str] = set()
        code = self.block(body, inside)
        self.env, self.decl = outer, decl
        params = (
            f"({', '.join(names)})"
            if len(names) > 1 and "lambda" in wrap
            else ", ".join(names)
        )
        code = wrap.format(head.format(f"|{params}| {_bare(code)}"))
        captured = {v.name: v for v in outer.values() if v.name in inside}
        lets = "" if not moves else "".join(
            f"let {v.name} = {self.expr(v.term, live)}; " for v in captured.values() if not _scalar(v.term.sort())
        )  # fmt: skip
        live |= set(captured)
        return f"{{ {lets}{code} }}" if lets else code

    def call(self, t: Term, kind: int, live: set[str], tail: bool) -> str:
        args, modes = t.children(), self.program.modes(t)
        if kind == z3.Z3_OP_UNINTERPRETED:
            f = self.program.function(t.decl())
            if f is None:
                raise NotImplementedError(
                    f"{t} is neither a parameter nor a defined function"
                )
            if tail and self.decl is not None and t.decl() == self.decl:
                return self.again(f, args, modes, live)
            return f"{f.name}({_list(self.args(args, modes, live))})"
        if kind in _HIGHER:
            *codes, s = self.args(args[1:], modes[1:], live)
            return f"{s}.{_HIGHER[kind]}({_list([*codes, self.closure(args[0], live, '{0}', '{0}')])})"
        if kind == z3.Z3_OP_DT_CONSTRUCTOR:
            sort = t.sort()
            self.program.rust(sort)
            i, code = self.program.parts[t.decl().get_id()]
            names = [
                self.program.parts[sort.accessor(i, j).get_id()][1]
                for j in range(len(args))
            ]
            codes = self.args(args, modes, live, sort=True)
            order = sorted(range(len(args)), key=lambda j: not _scalar(args[j].sort()))
            fields = [
                names[j] if names[j] == codes[j] else f"{names[j]}: {_bare(codes[j])}"
                for j in order
            ]
            return (
                code.replace("{0}", f"{{ {', '.join(fields)} }}")
                if args or sort.num_constructors() == 1
                else code
            )
        if kind in _IS:
            self.program.rust(args[0].sort())
            return f"matches!({self.args(args, modes, live)[0]}, {self.program.parts[self.recognizer(t)][1]})"
        if kind == z3.Z3_OP_SELECT:
            a, *key = self.args(args, modes, live)
            return f"{a}.select({_list(key) if len(key) == 1 else f'({_list(key)})'})"
        if (
            kind == z3.Z3_OP_STORE
        ):  # the array comes last, so the others can still read it
            *key, v, a = self.args([*args[1:], args[0]], modes, live)
            return f"store({_list(key) if len(key) == 1 else f'({_list(key)})'}, {_bare(v)}, {a})"
        if kind == z3.Z3_OP_EQ:
            return "({} == {})".format(*self.args(args, modes, live))
        if kind == z3.Z3_OP_DISTINCT:
            return f"distinct(&[{_list(self.args(args, modes, live))}])"
        if kind == z3.Z3_OP_SEQ_CONCAT:
            units = [
                _kind(a) == z3.Z3_OP_SEQ_UNIT and a.get_id() not in self.env
                for a in args
            ]
            units[0] = False
            parts = [a.arg(0) if unit else a for a, unit in zip(args, units)]
            modes = [OWN if unit or i == 0 else REF for i, unit in enumerate(units)]
            first, *codes = self.args(parts, modes, live)
            return first + "".join(
                f".push({_bare(c)})" if u else f".concat({c})"
                for c, u in zip(codes, units[1:])
            )
        return self.operator(t, kind, live)

    def recognizer(self, t: Term) -> int:
        """The id of the recognizer. z3 has two forms of it."""
        sort = t.arg(0).sort()
        recognizers = [sort.recognizer(i) for i in range(sort.num_constructors())]
        return next(
            r.get_id() for r in recognizers if r(t.arg(0)).eq(t) or r == t.decl()
        )

    def again(
        self, f: Function, args: list[Term], modes: list[str], live: set[str]
    ) -> str:
        """A call of the function itself in tail position: give the parameters new values and go on."""
        names = [self.env[p.get_id()].name for p in f.params]
        same = [a.eq(p) for a, p in zip(args, f.params)]
        live |= {n for n, s in zip(names, same) if s}
        order = [
            i
            for i in sorted(range(len(args)), key=lambda i: not _scalar(args[i].sort()))
            if not same[i]
        ]
        codes = self.args([args[i] for i in order], [modes[i] for i in order], live)
        if not order:
            return "continue"
        return f"{{ ({', '.join(names[i] for i in order)},) = ({_list(codes)},); }}"

    def operator(self, t: Term, kind: int, live: set[str]) -> str:
        args, sort = t.children(), t.sort()
        if args and args[0].sort().kind() == z3.Z3_ROUNDING_MODE_SORT:
            if _kind(args[0]) != z3.Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN:
                raise NotImplementedError(
                    f"cannot compile {t}: Rust rounds to nearest even"
                )
            args = args[1:]
        modes = self.program.modes(t)[-len(args) :] if args else []
        params = {"R": self.program.rust(sort), "p": "", "f": ""}
        code = _OPS.get(kind)
        if isinstance(t, smt.IntNumRef):
            if not -(1 << 63) <= t.as_long() < 1 << 63:
                raise NotImplementedError(f"{t} does not fit in i64")
            return f"Int({t})"
        if isinstance(t, smt.BitVecNumRef):
            return f"<{params['R']}>::new({t})".replace("<U", "U").replace(
                ">::", "::", params["R"][0] == "U"
            )
        if isinstance(t, smt.SeqRef) and t.is_string_value():
            return f'text("{_string(t)}")'
        if smt.is_fp_value(t):
            typ = params["R"]
            bits = smt.simplify(smt.fpToIEEEBV(t)).as_long() if not t.isNaN() else None  # type: ignore
            return f"{typ}({typ.lower()}::{'NAN' if bits is None else f'from_bits({bits:#x})'})"
        if t.decl().name() == "seq.nth_u":
            return 'trap("index out of range")'
        if isinstance(sort, smt.FPSortRef):
            params["f"] = params["R"].lower()
            if (
                kind == z3.Z3_OP_FPA_FP
                or kind == z3.Z3_OP_FPA_TO_FP
                and t.num_args() == 1
            ):
                bits = smt.Concat(*args) if len(args) > 1 else args[0]
                self.program.keep_alive.append(bits)
                return f"{params['R']}::of_bits({self.expr(bits, live)})"
            if (
                kind == z3.Z3_OP_FPA_TO_FP
                and _scalar(args[0].sort())
                and len(args) == 1
            ):
                signed = isinstance(args[0].sort(), smt.BitVecSortRef)
                code = "{R}({0}.signed() as {f})" if signed else "{R}({0}.0 as {f})"
        if kind == z3.Z3_OP_CONCAT:
            width, (code, *rest) = args[0].sort().size(), self.args(args, modes, live)
            for c, a in zip(rest, args[1:]):
                width += a.sort().size()
                code = (
                    f"{code}.concat::<{self.program.rust(smt.BitVecSort(width))}>({c})"
                )
            return code
        if kind == z3.Z3_OP_EXTRACT:
            return f"{self.args(args, modes, live)[0]}.extract::<{params['R']}>({t.params()[1]})"
        if kind == z3.Z3_OP_REPEAT:
            return self.expr(
                smt.Concat(*args * t.params()[0]) if t.params()[0] > 1 else args[0],
                live,
            )
        if kind == z3.Z3_OP_CHAR_CONST:
            c = t.params()[0]
            if c > 0x2FFFF:
                raise NotImplementedError(f"{c} is not a Char")
            return f"Char::new({c})" if 0xD800 <= c < 0xE000 else f"ch('{_char(c)}')"
        if code is None:
            raise NotImplementedError(f"cannot compile {t}")
        if "{p}" in code:
            params["p"] = str(t.params()[0])
        first, *rest = self.args(args, modes, live) or [""]
        for i in range(0, max(len(rest), 1), 2 if "{b2}" in code else 1):
            xs = [first, *rest[i : i + 2]]
            first = code.format(
                *xs, **params, **{f"b{k}": _bare(x) for k, x in enumerate(xs)}
            )
        return first


def _string(t: smt.SeqRef) -> str:
    size = z3.Z3_get_string_length(t.ctx_ref(), t.as_ast())
    chars = (ctypes.c_uint * size)()
    z3.Z3_get_string_contents(t.ctx_ref(), t.as_ast(), size, chars)
    if any(0xD800 <= c < 0xE000 or c > 0x2FFFF for c in chars):
        raise NotImplementedError(f"a character in the string literal {t}")
    return "".join(map(_char, chars))
