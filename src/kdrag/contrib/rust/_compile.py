"""Translate Knuckledragger terms to Rust.

There are three passes.

1. ``_Builder`` turns a body into blocks of ``let`` statements. A term z3 shares is bound once, in the
   innermost block that always evaluates it. What reads a heap value goes before what may consume it.
2. ``_borrow`` decides which parameters are ``&T``: those a function only looks at (Lean's inference).
3. ``_Emitter`` prints blocks from the last statement to the first, so it knows what is used later.
   The last use of a heap value moves it, and any other use clones it, which is a reference count.
   ``rustc`` checks this: a mistake is a compile error, not a wrong answer.

Moving is what makes arrays fast. ``store`` writes in place when it gets the only reference.

Representation:

- ``Bool`` is ``bool``, ``Int`` is ``i64`` and panics on overflow, ``Char`` is ``u32``, floats are ``f32``/``f64``.
- ``BitVec(w)`` is the smallest of ``u8`` to ``u128`` that holds it, with zeros above ``w``.
- A datatype with one constructor is a ``struct``. Others are an ``enum``, where the fields of each
  constructor are a struct of their own, behind a pointer ``P`` if the constructor is recursive.
- ``Seq`` is a slice of a shared buffer. Adding to the end is amortized O(1) and a subsequence is O(1).
- ``Array(BitVec(w), V)`` for ``w <= dense`` and scalar ``V`` is a table. Other functions are a closure or
  constant with a hash table of what was stored over it.
- A function that calls itself in tail position is a loop. Other calls in tail position use stack.
"""

import heapq
import re
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field

import z3

import kdrag as kd
import kdrag.smt as smt

Term = smt.ExprRef

# Sorts


def container(width: int) -> int:
    """The width of the Rust integer that holds a ``BitVec(width)``."""
    for bits in (8, 16, 32, 64, 128):
        if width <= bits:
            return bits
    raise NotImplementedError(f"no Rust integer has {width} bits")


def _is_bool(sort: smt.SortRef) -> bool:
    return sort.kind() == z3.Z3_BOOL_SORT


def _is_int(sort: smt.SortRef) -> bool:
    return sort.kind() == z3.Z3_INT_SORT


KEYWORDS = set(
    "as async await become box break const continue crate do dyn else enum extern false final fn for if impl"
    " in let loop macro match mod move mut override priv pub ref return self Self static struct super trait"
    " true try type typeof unsafe unsized use virtual where while yield"
    " P Seq Dense Map main rt text store insert trap Some None Ok Err Vec Box String"
    " add sub mul neg div modulo to_int to_char u8 u16 u32 u64 u128 i64 bool f32 f64".split()
)


class Sorts:
    """The Rust types of the sorts a program uses."""

    def __init__(self, dense: int, clone: bool = True):
        self.dense, self.clone = dense, clone  # can arrays be cloned?
        self.names: dict[int, str] = {}
        self.used = set(KEYWORDS)
        self.locals: set[str] = set()  # a variable would shadow a function
        self.datatypes: list[smt.DatatypeSortRef] = []
        self.positions: dict[int, tuple[int, int]] = {}  # decl id -> constructor, field
        self.fields: dict[tuple[int, int], list[str]] = {}
        self.payloads: dict[tuple[int, int], str] = {}
        self.recursive: set[tuple[int, int]] = set()
        self._copy: dict[int, bool] = {}

    def fresh(self, name: str) -> str:
        """An unused Rust identifier like ``name``."""
        base = re.sub(r"\W", "_", name, flags=re.ASCII) or "_"
        if base[0].isdigit() or base == "_":
            base = "_" + base
        candidate, n = base, 1
        while candidate in self.used or candidate in self.locals:
            n += 1
            candidate = f"{base}_{n}"
        self.used.add(candidate)
        return candidate

    def declare(self, sort: smt.DatatypeSortRef) -> str:
        """The name of a datatype, after registering it."""
        key = sort.get_id()
        if key in self.names:
            return self.names[key]
        self.names[key] = self.fresh(sort.name())
        self.datatypes.append(sort)
        for i in range(sort.num_constructors()):
            constructor = sort.constructor(i)
            self.positions[constructor.get_id()] = (i, -1)
            self.positions[sort.recognizer(i).get_id()] = (i, -1)
            names: list[str] = []
            for j in range(constructor.arity()):
                accessor = sort.accessor(i, j)
                self.positions[accessor.get_id()] = (i, j)
                name = re.sub(r"\W", "_", accessor.name(), flags=re.ASCII)
                if name[0].isdigit() or name in KEYWORDS or name == "_":
                    name = "_" + name
                names.append(name if name not in names else f"{name}_{j}")
                part = constructor.domain(j)
                if isinstance(part, smt.DatatypeSortRef):
                    self.declare(part)
            self.fields[key, i] = names
            if sort.num_constructors() > 1:
                self.payloads[key, i] = self.fresh(
                    f"{self.names[key]}_{constructor.name()}"
                )
        for i in range(sort.num_constructors()):
            if sort.num_constructors() > 1 and any(
                self._reaches(sort.constructor(i).domain(j), sort, set())
                for j in range(sort.constructor(i).arity())
            ):
                self.recursive.add((key, i))
        return self.names[key]

    def _reaches(self, source, target, seen: set[int]) -> bool:
        """Is a value of ``target`` stored inside one of ``source``? Seq and Array are pointers already."""
        if not isinstance(source, smt.DatatypeSortRef) or source.get_id() in seen:
            return False
        seen.add(source.get_id())
        return source == target or any(
            self._reaches(source.constructor(i).domain(j), target, seen)
            for i in range(source.num_constructors())
            for j in range(source.constructor(i).arity())
        )

    def variant(self, sort: smt.DatatypeSortRef, i: int) -> str:
        return f"{self.declare(sort)}::{re.sub(r'\W', '_', sort.constructor(i).name(), flags=re.ASCII)}"

    def is_struct(self, sort: smt.SortRef) -> bool:
        return isinstance(sort, smt.DatatypeSortRef) and sort.num_constructors() == 1

    def is_dense(self, sort: smt.ArraySortRef) -> bool:
        key = smt.domains(sort)
        return (
            len(key) == 1
            and isinstance(key[0], smt.BitVecSortRef)
            and key[0].size() <= self.dense
            and self.is_copy(sort.range())
        )

    def is_copy(self, sort: smt.SortRef) -> bool:
        """Is a value of ``sort`` plain bits?"""
        key = sort.get_id()
        if key not in self._copy:
            self._copy[key] = False  # recursive ones are not
            if isinstance(sort, smt.DatatypeSortRef):
                self.declare(sort)
                self._copy[key] = all(
                    self.is_copy(sort.constructor(i).domain(j))
                    for i in range(sort.num_constructors())
                    for j in range(sort.constructor(i).arity())
                )
            else:
                self._copy[key] = not isinstance(
                    sort, (smt.SeqSortRef, smt.ArraySortRef)
                )
        return self._copy[key]

    def rust(self, sort: smt.SortRef) -> str:
        """The Rust type of ``sort``."""
        if _is_bool(sort):
            return "bool"
        if _is_int(sort):
            return "i64"
        if isinstance(sort, smt.BitVecSortRef):
            return f"u{container(sort.size())}"
        if isinstance(sort, smt.CharSortRef):
            return "u32"
        if isinstance(sort, smt.FPSortRef):
            kinds = {(8, 24): "f32", (11, 53): "f64"}
            if (sort.ebits(), sort.sbits()) in kinds:
                return kinds[sort.ebits(), sort.sbits()]
        if isinstance(sort, smt.DatatypeSortRef):
            return self.declare(sort)
        if isinstance(sort, smt.SeqSortRef):
            return f"Seq<{self.rust(sort.basis())}>"
        if isinstance(sort, smt.ArraySortRef):
            kind = "Dense" if self.is_dense(sort) else "Map"
            return f"{kind}<{self.key(sort)}, {self.rust(sort.range())}>"
        raise NotImplementedError(f"no Rust type for sort {sort}")

    def key(self, sort: smt.ArraySortRef) -> str:
        keys = [self.rust(d) for d in smt.domains(sort)]
        return keys[0] if len(keys) == 1 else f"({', '.join(keys)})"

    def _contains(self, sort: smt.SortRef, kind: type, seen: set[int]) -> bool:
        if isinstance(sort, kind):
            return True
        if sort.get_id() in seen:
            return False
        seen.add(sort.get_id())
        if isinstance(sort, smt.SeqSortRef):
            return self._contains(sort.basis(), kind, seen)
        if isinstance(sort, smt.ArraySortRef):
            parts = [*smt.domains(sort), sort.range()]
            return any(self._contains(p, kind, seen) for p in parts)
        return isinstance(sort, smt.DatatypeSortRef) and any(
            self._contains(sort.constructor(i).domain(j), kind, seen)
            for i in range(sort.num_constructors())
            for j in range(sort.constructor(i).arity())
        )

    def has_float(self, sort: smt.SortRef) -> bool:
        return self._contains(sort, smt.FPSortRef, set())

    def declarations(self) -> str:
        """The structs and enums."""
        out = []
        for sort in self.datatypes:
            key, name = sort.get_id(), self.names[sort.get_id()]
            derive = "Clone, Debug" + (", Copy" if self.is_copy(sort) else "")
            if not self.has_float(sort):
                derive += ", PartialEq, Eq, Hash"
            derive = f"#[derive({derive})]\n"
            if not self.clone and self._contains(sort, smt.ArraySortRef, set()):
                derive = ""

            def struct(i: int, name: str) -> str:
                sorts = [
                    sort.constructor(i).domain(j)
                    for j in range(sort.constructor(i).arity())
                ]
                fields = "".join(
                    f"    pub {f}: {self.rust(s)},\n"
                    for f, s in zip(self.fields[key, i], sorts)
                )
                return f"{derive}pub struct {name} {{\n{fields}}}\n"

            if self.is_struct(sort):
                out.append(struct(0, name))
                continue
            variants = ""
            for i in range(sort.num_constructors()):
                variant = self.variant(sort, i).split("::")[1]
                if sort.constructor(i).arity() > 0:
                    payload = self.payloads[key, i]
                    out.append(struct(i, payload))
                    boxed = (key, i) in self.recursive
                    variant += f"(P<{payload}>)" if boxed else f"({payload})"
                variants += f"    {variant},\n"
            out.append(f"{derive}pub enum {name} {{\n{variants}}}\n")
        return "\n".join(out)


# Intermediate form


@dataclass(eq=False)
class Var:
    """A Rust variable. ``source`` is the place it points into, if it is a constructor's fields."""

    name: str
    sort: smt.SortRef | None
    ref: bool = False
    source: "Place | None" = None


@dataclass(eq=False)
class Node:
    """Something evaluated; ``sort`` is None for the fields of a constructor."""


@dataclass(eq=False)
class Place(Node):
    var: Var
    path: tuple[str, ...]
    copy: bool


@dataclass(eq=False)
class Prim(Node):
    """``code(*args)``. ``modes`` says how each argument is passed: "own" or "ref"."""

    code: Callable[..., str]
    args: list[Node]
    modes: list[str]


@dataclass(eq=False)
class Call(Node):
    function: "Function"
    args: list[Node]


@dataclass(eq=False)
class Again(Node):
    """A call in tail position of the function itself."""

    function: "Function"
    args: list[Node]


@dataclass(eq=False)
class Match(Node):
    """``arms`` are pairs of patterns and a block. A constructor pattern is its number."""

    scrutinee: Node
    enum: smt.DatatypeSortRef | None
    arms: list[tuple[list, "Block"]]
    default: "Block | None"


@dataclass(eq=False)
class Cond(Node):
    """``if``, ``&&`` or ``||``: the first part always runs."""

    op: str
    first: Node
    rest: list["Block"]


@dataclass(eq=False)
class Closure(Node):
    """``wrap(|params| body)``. ``keep``: it outlives this function, so it clones what it captures."""

    params: list[tuple[Var, str]]
    body: "Block"
    wrap: Callable[[str], str]
    captured: dict[int, tuple[Var, Var]]
    keep: bool


@dataclass(eq=False)
class Let:
    var: Var
    value: Node
    copy: bool


@dataclass(eq=False)
class Fields:
    """``let C(var) = source else { trap }``."""

    var: Var
    source: Place
    enum: smt.DatatypeSortRef
    constructor: int
    copy: bool = False


@dataclass(eq=False)
class Block:
    stmts: "list[Let | Fields]"
    result: Node


@dataclass(eq=False)
class Function:
    name: str
    params: list[Var]
    result: smt.SortRef
    body: Block | None = None
    loops: bool = False
    owned: set[int] = field(default_factory=set)  # parameters that are not `&T`


# Terms to blocks

_READS = {
    z3.Z3_OP_SELECT,
    z3.Z3_OP_SEQ_LENGTH,
    z3.Z3_OP_SEQ_NTH,
    z3.Z3_OP_SEQ_CONTAINS,
    z3.Z3_OP_SEQ_FOLDL,
    z3.Z3_OP_DT_IS,
    z3.Z3_OP_DT_RECOGNISER,
    z3.Z3_OP_EQ,
    z3.Z3_OP_UNINTERPRETED,
}
_IS = (z3.Z3_OP_DT_IS, z3.Z3_OP_DT_RECOGNISER)


def _kind(term: Term) -> int:
    return term.decl().kind() if smt.is_app(term) else -1


def _local(x: Term) -> str:
    """A variable name for a constant. ``open_binder`` and ``define`` end theirs in ``!n``."""
    name = re.sub(r"!\d+$", "", x.decl().name())
    name = re.sub(r"\W", "_", name, flags=re.ASCII).strip("_") or "x"
    return "_" + name if name[0].isdigit() or name in KEYWORDS else name


class Program:
    """The Rust functions needed so far."""

    def __init__(self, dense: int = 16, clone: bool = True):
        self.sorts = Sorts(dense, clone)
        self.functions: list[Function] = []
        self.of_decl: dict[int, Function] = {}
        self.pending: list[tuple[Function, smt.FuncDeclRef | None, list, Term]] = []
        self.definitions: list[kd.kernel.Unfolding] = []
        self.words: dict[int, str | None] = {}
        self.steps: list[tuple[Function, str, list[Var], Block]] = []
        self.keep_alive: list = []  # z3 reuses the id of a term that was freed

    def add(self, name: str, params: list[Term], body: Term, decl=None) -> Function:
        """Compile ``params |-> body`` into a function called ``name``, or something like it."""
        names: set[str] = set()
        variables = []
        for p in params:
            base = _local(p)
            while base in names or base in self.sorts.used:
                base += "_"
            names.add(base)
            self.sorts.locals.add(base)
            variables.append(Var(base, p.sort()))
        f = Function(self.sorts.fresh(name), variables, body.sort())
        self.functions.append(f)
        self.pending.append((f, decl, params, body))
        return f

    def function(self, decl: smt.FuncDeclRef) -> Function | None:
        """The Rust function of a defined symbol."""
        if decl.get_id() not in self.of_decl:
            equation = kd.definitions.code_definition(decl)
            if equation is None:
                return None
            self.keep_alive.append(decl)
            self.definitions.append(equation)
            self.of_decl[decl.get_id()] = self.add(
                decl.name(), equation.args, equation.body, decl
            )
        return self.of_decl[decl.get_id()]

    def word(self, decl: smt.FuncDeclRef) -> str | None:
        """``load4`` if ``decl(a, i)`` is defined as the 4 bytes of the table ``a`` from ``i`` on as one
        number, little-endian, and ``store4`` if ``decl(a, i, x)`` is ``a`` with ``x`` there."""
        if decl.get_id() not in self.words:
            self.keep_alive.append(decl)
            self.words[decl.get_id()] = _word(
                kd.definitions.code_definition(decl), self.sorts
            )
        return self.words[decl.get_id()]

    def add_step(
        self, name: str, state: str, scalars: dict[int, tuple[str, Term]], arrays, new
    ) -> str:
        """``fn name(s: &mut state, arrays) -> arrays``, which gives the variables that ``new`` maps to a term
        their next value, all at once. ``scalars`` maps a variable's id to its field and itself."""
        s = Var("s", None, ref=True)
        f = Function(self.sorts.fresh(name), [s], smt.BoolSort())
        self.sorts.locals.add("s")
        builder = _Builder(self, f, None, [], smt.BoolVal(True))
        builder.taken.add("s")
        mems = [Var(builder.fresh(_local(a)), a.sort()) for a in arrays]
        for key, (field_name, x) in scalars.items():
            builder.env[key] = Place(s, (field_name,), True)
        for a, v in zip(arrays, mems):
            builder.env[a.get_id()] = v
        changed = [(x, t) for x, t in new if x.get_id() in scalars]
        written = {x.get_id(): t for x, t in new}
        results = [t for _, t in changed] + [written.get(a.get_id(), a) for a in arrays]
        self.keep_alive.append(results)
        together = smt.Function("state", *[t.sort() for t in results], smt.BoolSort())(
            *results
        )
        builder.count(together)
        names = [builder.fresh("new_" + scalars[x.get_id()][0]) for x, _ in changed]
        names += [builder.fresh("new_" + v.name) for v in mems]
        arrays_after = names[len(changed) :]
        lets = builder.strict(together)
        block = builder.bind(lets, lambda: Prim(
            lambda *xs: "".join(f"let {n} = {x};\n" for n, x in zip(names, xs))
            + "".join(f"s.{scalars[x.get_id()][0]} = {n};\n" for n, (x, _) in zip(names, changed))
            + (arrays_after[0] if len(mems) == 1 else f"({', '.join(arrays_after)})"),
            [builder.node(t) for t in results], ["own"] * len(results)))  # fmt: skip
        self.steps.append((f, state, mems, block))
        return f.name

    def _steps(self) -> str:
        out = []
        for f, state, mems, block in self.steps:
            types = [self.sorts.rust(m.sort) for m in mems]
            params = "".join(f", {m.name}: {t}" for m, t in zip(mems, types))
            result = types[0] if len(types) == 1 else f"({', '.join(types)})"
            body = (
                _Emitter(self.sorts)
                .block(block, _Live())
                .removeprefix("{")
                .removesuffix("}")
            )
            out.append(
                f"pub fn {f.name}(s: &mut {state}{params}) -> {result} {{ {body} }}\n"
            )
        return "\n".join(out)

    def source(self) -> str:
        """All the types and functions."""
        while self.pending:
            f, decl, params, body = self.pending.pop()
            f.body = _Builder(self, f, decl, params, body).build()
        _borrow(self.functions)
        functions = [_Emitter(self.sorts).function(f) for f in self.functions]
        functions.append(self._steps())
        return self.sorts.declarations() + "\n" + "\n".join(functions)


def _expand_updates(body: Term, sorts: Sorts) -> Term:
    """Field updates of enums as an ``If``: a value built by another constructor stays the same."""
    done: dict[int, Term] = {}

    def go(t: Term) -> Term:
        if not smt.is_app(t) or t.num_args() == 0:
            return t
        if t.get_id() not in done:
            args = [go(a) for a in t.children()]
            new = (
                t
                if all(a.eq(b) for a, b in zip(args, t.children()))
                else t.decl()(*args)
            )
            if _kind(t) == z3.Z3_OP_DT_UPDATE_FIELD and not sorts.is_struct(t.sort()):
                sorts.declare(t.sort())
                sort, x = t.sort(), args[0]
                i, j = sorts.positions[t.decl().params()[0].get_id()]
                fields = [
                    args[1] if k == j else sort.accessor(i, k)(x)
                    for k in range(sort.constructor(i).arity())
                ]
                new = smt.If(sort.recognizer(i)(x), sort.constructor(i)(*fields), x)
            done[t.get_id()] = new
        return done[t.get_id()]

    todo, seen = [body], set()
    while todo:
        t = todo.pop()
        if t.get_id() not in seen and smt.is_app(t):
            seen.add(t.get_id())
            if _kind(t) == z3.Z3_OP_DT_UPDATE_FIELD and not sorts.is_struct(t.sort()):
                return go(body)
            todo += t.children()
    return body


def _word(defn, sorts: Sorts) -> str | None:
    """See ``Program.word``. Only if the definition is exactly this term."""
    if defn is None or len(defn.args) not in (2, 3):
        return None
    a, i, *rest = defn.args
    x = rest[0] if rest else defn.body
    if not (
        isinstance(a.sort(), smt.ArraySortRef)
        and sorts.is_dense(a.sort())
        and a.sort().range() == smt.BitVecSort(8)
        and i.sort() == a.sort().domain()
        and isinstance(x, smt.BitVecRef)
        and x.size() in (16, 32, 64)
    ):
        return None
    n = x.size() // 8
    at = [i + j if j else i for j in range(n)]
    if not rest:
        body = smt.Concat(*(smt.Select(a, j) for j in reversed(at)))
        return f"load{n}" if body.eq(defn.body) else None
    body = a
    for k, j in enumerate(at):
        body = smt.Store(body, j, smt.Extract(8 * k + 7, 8 * k, x))
    return f"store{n}" if body.eq(defn.body) else None


class _Builder:
    """Turns the body of one function into blocks."""

    def __init__(self, program: Program, f: Function, decl, params, body: Term):
        self.program, self.sorts, self.f, self.decl = program, program.sorts, f, decl
        self.body = body = _expand_updates(body, program.sorts)
        self.taken = {v.name for v in f.params}
        self.uses: dict[int, int] = {}
        self._flags: dict[int, tuple[bool, bool]] = {}
        self.env: dict = {p.get_id(): v for p, v in zip(params, f.params)}
        program.keep_alive += [params, body]
        self.count(body)

    def build(self) -> Block:
        return self.block(self.body, tail=True)

    def count(self, body: Term) -> None:
        todo = [body]
        while todo:
            t = todo.pop()
            n = self.uses[t.get_id()] = self.uses.get(t.get_id(), 0) + 1
            if n == 1 and not isinstance(t, smt.QuantifierRef):
                todo += t.children()

    def fresh(self, base: str) -> str:
        name, n = base, 1
        while name in self.taken or name in self.sorts.used:
            n += 1
            name = f"{base}{n}"
        self.taken.add(name)
        self.sorts.locals.add(name)
        return name

    # Which subterms get a `let`

    def copy(self, t: Term) -> bool:
        return self.sorts.is_copy(t.sort())

    def is_place(self, t: Term) -> bool:
        """A variable or a field of a place: nothing to evaluate."""
        while _kind(t) == z3.Z3_OP_DT_ACCESSOR:
            t = t.arg(0)
        return t.get_id() in self.env

    def flags(self, t: Term) -> tuple[bool, bool]:
        """Does ``t`` look inside a heap value, and does it use a whole struct?"""
        key = t.get_id()
        if key not in self._flags:
            if isinstance(t, smt.QuantifierRef) or not smt.is_app(t):
                self._flags[key] = (True, True)
            elif t.num_args() == 0:
                self._flags[key] = (
                    _kind(t) == z3.Z3_OP_UNINTERPRETED and key not in self.env,
                    self.sorts.is_struct(t.sort()) and not self.copy(t),
                )
            elif _kind(t) == z3.Z3_OP_DT_ACCESSOR:
                whole = self.sorts.is_struct(t.sort()) and not self.copy(t)
                self._flags[key] = (self.flags(t.arg(0))[0], whole)
            else:
                args = [(self.flags(a), self.copy(a)) for a in t.children()]
                reads = _kind(t) in _READS and not all(c for _, c in args)
                self._flags[key] = (
                    reads or any(f[0] for f, _ in args),
                    any(f[1] for f, _ in args),
                )
        return self._flags[key]

    def has_field(self, t: Term) -> bool:
        """Does ``t`` read a field?"""
        todo, seen = [t], set()
        while todo:
            t = todo.pop()
            if t.get_id() not in seen and smt.is_app(t):
                seen.add(t.get_id())
                if _kind(t) == z3.Z3_OP_DT_ACCESSOR:
                    return True
                todo += t.children()
        return False

    def early(self, t: Term) -> list[Term]:
        """Arguments of ``t`` to evaluate before it, since other arguments may consume what they read."""
        args = t.children()
        if _kind(t) == z3.Z3_OP_SEQ_CONCAT:  # its single elements are pushed
            args = [a.arg(0) if _kind(a) == z3.Z3_OP_SEQ_UNIT else a for a in args]
        if _kind(t) == z3.Z3_OP_ITE or all(self.copy(a) for a in args):
            return []
        whole = any(self.flags(a)[1] for a in args if not self.copy(a))
        return [
            a
            for a in args
            if self.copy(a)
            and a.num_args() > 0
            and (self.flags(a)[0] or (whole and self.has_field(a)))
            and not (self.is_place(a) and not whole)
        ]

    # Blocks

    def block(self, term: Term, tail: bool = False) -> Block:
        """``term`` evaluated on its own path. What it binds is not visible after it."""
        return self.bind(self.strict(term), lambda: self.node(term, tail))

    def bind(self, lets: list, result: Callable[[], Node]) -> Block:
        env = dict(self.env)
        stmts: list[Let | Fields] = []
        for t in lets:
            if isinstance(t, tuple):
                source, i = t
                place = self.node(source)
                assert isinstance(place, Place)
                sort = source.sort()
                name = re.sub(r"\W", "_", sort.constructor(i).name().lower())
                name = self.fresh(name)
                var = Var(name, None, source=place)
                self.env[source.get_id(), i] = var
                stmts.append(Fields(var, place, sort, i))
            else:
                value = self.node(t)
                var = Var(self.fresh("t"), t.sort())
                self.env[t.get_id()] = var
                stmts.append(Let(var, value, self.copy(t)))
        node = result()
        self.env = env
        return Block(_schedule(stmts), node)

    def strict(self, term: Term):
        """What to bind before ``term``, in order: terms, and (term, constructor) for its fields."""
        order: list = []
        seen: set = set()
        forced: set[int] = set()

        def visit(t: Term, top: bool = False) -> None:
            key = t.get_id()
            if key in seen or key in self.env:
                return
            seen.add(key)
            if not smt.is_app(t):
                if self.uses.get(key, 0) > 1 and not top:
                    order.append(t)
                return
            kind = _kind(t)
            args = t.children()
            if kind == z3.Z3_OP_DT_ACCESSOR:
                (arg,) = args
                visit(arg)
                if not _placed(arg):
                    force(arg)
                if not self.sorts.is_struct(arg.sort()):
                    self.sorts.declare(arg.sort())
                    i, _ = self.sorts.positions[t.decl().get_id()]
                    if (arg.get_id(), i) not in self.env and (
                        arg.get_id(),
                        i,
                    ) not in seen:
                        seen.add((arg.get_id(), i))
                        order.append((arg, i))
                return
            now = args
            if kind in (z3.Z3_OP_ITE, z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_IMPLIES):
                now = args[:1]
            for a in now:
                visit(a)
            if kind == z3.Z3_OP_ITE:
                # `match` looks at a place
                tested = self.tested(args[0])
                if tested is not None and not _placed(tested[0]):
                    force(tested[0])
            elif kind not in (z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_IMPLIES):
                if kind == z3.Z3_OP_DT_UPDATE_FIELD and not _placed(args[0]):
                    force(args[0])
                for a in self.early(t):
                    force(a)
            if self.uses.get(key, 0) > 1 and args and not top and key not in forced:
                forced.add(key)
                order.append(t)

        def _placed(t: Term) -> bool:
            while _kind(t) == z3.Z3_OP_DT_ACCESSOR:
                t = t.arg(0)
            return t.get_id() in self.env or t.get_id() in forced

        def force(t: Term) -> None:
            if t.get_id() not in forced and t.get_id() not in self.env:
                forced.add(t.get_id())
                order.append(t)

        visit(term, top=True)
        return order

    def tested(self, cond: Term):
        """``x, i`` if ``cond`` asks whether ``x`` is built by constructor ``i``."""
        if _kind(cond) in _IS and not self.sorts.is_struct(cond.arg(0).sort()):
            self.sorts.declare(cond.arg(0).sort())
            decl = cond.decl()
            sort = cond.arg(0).sort()
            for i in range(sort.num_constructors()):
                if decl == sort.recognizer(i) or (
                    decl.params() and decl.params()[0] == sort.constructor(i)
                ):
                    return cond.arg(0), i
        return None

    # Terms

    def node(self, t: Term, tail: bool = False) -> Node:
        """The code of ``t``, given that what ``strict`` found is bound."""
        key = t.get_id()
        if key in self.env:
            var = self.env[key]
            return var if isinstance(var, Place) else Place(var, (), self.copy(t))
        if isinstance(t, smt.QuantifierRef):
            if not t.is_lambda():
                raise NotImplementedError(f"cannot compile the quantifier {t}")
            return self.function_value(t)
        if not smt.is_app(t):
            raise NotImplementedError(f"cannot compile {t}")
        kind = _kind(t)
        args = t.children()
        if kind == z3.Z3_OP_UNINTERPRETED:
            word = self.program.word(t.decl())
            if word is not None:
                # `load(a, i)` looks at the array, `store(a, i, x)` consumes it and so takes it last
                nodes = [self.node(a) for a in args]
                if len(args) == 2:
                    return Prim(
                        lambda a, i: f"{_deref(a)}.{word}({i})", nodes, ["ref", "own"]
                    )
                return Prim(
                    lambda i, x, a: f"{word}({i}, {x}, {a})",
                    [*nodes[1:], nodes[0]],
                    ["own"] * 3,
                )
            f = self.program.function(t.decl())
            if f is None:
                raise NotImplementedError(
                    f"{t} is neither a parameter nor a defined function"
                )
            nodes = [self.node(a) for a in args]
            if tail and f is self.f:
                f.loops = True
                return Again(f, nodes)
            return Call(f, nodes)
        if kind == z3.Z3_OP_ITE:
            return self.ite(t, tail)
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_IMPLIES):
            if not args:
                return _literal("true" if kind == z3.Z3_OP_AND else "false")
            op = "&&" if kind == z3.Z3_OP_AND else "||"
            first = self.node(args[0])
            if kind == z3.Z3_OP_IMPLIES:
                first = Prim(lambda x: f"(!{x})", [first], ["own"])
            return Cond(op, first, [self.block(a) for a in args[1:]])
        if kind in (
            z3.Z3_OP_DT_CONSTRUCTOR,
            z3.Z3_OP_DT_ACCESSOR,
            z3.Z3_OP_DT_UPDATE_FIELD,
            *_IS,
        ):
            return self.datatype(t, kind, args)
        if kind in (z3.Z3_OP_SELECT, z3.Z3_OP_STORE, z3.Z3_OP_CONST_ARRAY):
            return self.array(t, kind, args)
        if isinstance(t.sort(), smt.SeqSortRef) or (
            args and isinstance(args[0].sort(), (smt.SeqSortRef, smt.ArraySortRef))
        ):
            if kind != z3.Z3_OP_EQ and kind != z3.Z3_OP_DISTINCT:
                return self.sequence(t, kind, args)
        code, modes = _scalar(self.sorts, t, kind, args)
        # Rust has one rounding mode, which `_scalar` checked
        args = [a for a in args if a.sort().kind() != z3.Z3_ROUNDING_MODE_SORT]
        return Prim(code, [self.node(a) for a in args], modes[: len(args)])

    def ite(self, t: Term, tail: bool) -> Node:
        """An ``if``, or a ``match`` for a chain of them that tests one value."""
        cond, then, other = t.children()
        test = self.tested(cond)
        if test is not None and self.is_place(test[0]):
            x, _ = test
            sort = x.sort()
            arms, left = [], set(range(sort.num_constructors()))
            while True:
                test = self.tested(t.arg(0)) if _kind(t) == z3.Z3_OP_ITE else None
                if (
                    test is None
                    or not test[0].eq(x)
                    or len(left) == 1
                    or t.get_id() in self.env
                ):
                    break
                if test[1] in left:
                    left.remove(test[1])
                    arms.append(([test[1]], self.block(t.arg(1), tail)))
                t = t.arg(2)
            last = self.block(t, tail)
            if len(left) == 1:
                arms.append(([left.pop()], last))
                return Match(self.node(x), sort, arms, None)
            return Match(self.node(x), sort, arms, last)
        x = None
        arms, seen = [], set()
        while _kind(t) == z3.Z3_OP_ITE and t.get_id() not in self.env:
            found = _literals(t.arg(0))
            if found is None or (x is not None and not found[0].eq(x)):
                break
            x = found[0]
            values = [v for v in found[1] if v not in seen]
            seen |= set(values)
            if values:
                arms.append((values, t.arg(1)))
            t = t.arg(2)
        if x is not None and len(arms) > 1:
            blocks = [(values, self.block(a, tail)) for values, a in arms]
            return Match(self.node(x), None, blocks, self.block(t, tail))
        return Cond(
            "if", self.node(cond), [self.block(then, tail), self.block(other, tail)]
        )

    def datatype(self, t: Term, kind: int, args: list[Term]) -> Node:
        sort = t.sort() if kind == z3.Z3_OP_DT_CONSTRUCTOR else args[0].sort()
        name = self.sorts.declare(sort)
        key = sort.get_id()
        if kind == z3.Z3_OP_DT_CONSTRUCTOR:
            i, _ = self.sorts.positions[t.decl().get_id()]
            return self.construct(sort, i, [self.node(a) for a in args])
        if kind in _IS:
            if self.sorts.is_struct(sort):
                return _literal("true")
            test = self.tested(t)
            assert test is not None
            dots = "(..)" if sort.constructor(test[1]).arity() else ""
            variant = self.sorts.variant(sort, test[1])
            return Prim(
                lambda x: f"matches!({x}, {variant}{dots})",
                [self.node(args[0])],
                ["ref"],
            )
        if kind == z3.Z3_OP_DT_ACCESSOR:
            i, j = self.sorts.positions[t.decl().get_id()]
            field_name = self.sorts.fields[key, i][j]
            if self.sorts.is_struct(sort):
                place = self.node(args[0])
                assert isinstance(place, Place), t
                return Place(place.var, (*place.path, field_name), self.copy(t))
            return Place(self.env[args[0].get_id(), i], (field_name,), self.copy(t))
        # An update of a struct is a struct with the other fields as they were.
        i, j = self.sorts.positions[t.decl().params()[0].get_id()]
        if not self.sorts.is_struct(sort):
            raise NotImplementedError(
                f"cannot compile {t}: {name} has other constructors"
            )
        base = self.node(args[0])
        assert isinstance(base, Place), t
        parts: list[Node] = []
        for k, f in enumerate(self.sorts.fields[key, 0]):
            copy = self.sorts.is_copy(sort.constructor(0).domain(k))
            parts.append(
                self.node(args[1]) if k == j else Place(base.var, (*base.path, f), copy)
            )
        return self.construct(sort, 0, parts)

    def construct(self, sort, i: int, args: list[Node]) -> Node:
        key = sort.get_id()
        fields = self.sorts.fields[key, i]
        struct = self.sorts.is_struct(sort)
        name = self.sorts.names[key] if struct else self.sorts.payloads[key, i]

        def code(*xs: str) -> str:
            inside = ", ".join(x if x == f else f"{f}: {x}" for f, x in zip(fields, xs))
            value = f"{name} {{ {inside} }}"
            if struct:
                return value
            if not xs:
                return self.sorts.variant(sort, i)
            if (key, i) in self.sorts.recursive:
                value = f"P::new({value})"
            return f"{self.sorts.variant(sort, i)}({value})"

        return Prim(code, args, ["own"] * len(args))

    def array(self, t: Term, kind: int, args: list[Term]) -> Node:
        sort = args[0].sort() if kind != z3.Z3_OP_CONST_ARRAY else t.sort()
        nodes = [self.node(a) for a in args]
        if kind == z3.Z3_OP_CONST_ARRAY:
            typ = self.sorts.rust(sort).replace("<", "::<", 1)
            bits = (
                f"{smt.domains(sort)[0].size()}, " if self.sorts.is_dense(sort) else ""
            )
            return Prim(lambda v: f"{typ}::k({bits}{v})", nodes, ["own"])

        def key(ks) -> str:
            return ks[0] if len(ks) == 1 else f"({', '.join(ks)})"

        modes = ["own"] * (len(args) - 1)
        if kind == z3.Z3_OP_SELECT:
            return Prim(
                lambda a, *ks: f"{_deref(a)}.select({key(ks)})", nodes, ["ref", *modes]
            )
        op = "store" if self.sorts.is_dense(sort) else "insert"
        # The array is the last argument, so it is moved after the others are evaluated
        return Prim(
            lambda *xs: f"{op}({key(xs[:-2])}, {xs[-2]}, {xs[-1]})",
            [*nodes[1:], nodes[0]],
            [*modes, "own"],
        )

    def function_value(self, t: smt.QuantifierRef) -> Node:
        """A closure as a value: a table if its sort is one."""
        sort = t.sort()
        typ = self.sorts.rust(sort).replace("<", "::<", 1)
        if self.sorts.is_dense(sort):
            bits = smt.domains(sort)[0].size()
            return self.closure(t, lambda f: f"{typ}::lambda({bits}, {f})", keep=False)
        return self.closure(t, lambda f: f"{typ}::lambda({f})", keep=True)

    def closure(self, t: Term, wrap, keep: bool, tupled: bool = True) -> Node:
        """``wrap`` around a Rust closure for the function ``t``."""
        if not (isinstance(t, smt.QuantifierRef) and t.is_lambda()):
            # Eta-expand
            place = self.node(t)
            names = [f"x{i}" for i in range(len(smt.domains(t.sort())))]
            inside = names[0] if len(names) == 1 else f"({', '.join(names)})"
            head = f"|{', '.join(names)}|"
            return Prim(
                lambda f: wrap(f"{head} {_deref(f)}.select({inside})"), [place], ["ref"]
            )
        variables, body = kd.utils.open_binder(t)
        body = _expand_updates(body, self.sorts)
        self.program.keep_alive += [variables, body]
        inner = _Builder.__new__(_Builder)
        inner.__dict__.update(self.__dict__)
        inner.uses, inner._flags = {}, {}
        inner.count(body)
        captured: dict[int, tuple[Var, Var]] = {}
        inner.env = {}
        for k, v in self.env.items():
            if keep:
                if v.sort is None:  # it takes the value apart again
                    continue
                if id(v) not in captured:
                    captured[id(v)] = (v, Var(v.name, v.sort))
                inner.env[k] = captured[id(v)][1]
            else:
                captured[id(v)] = (v, v)
                inner.env[k] = v
        params = []
        for x in variables:
            var = Var(self.fresh(_local(x)), x.sort())
            inner.env[x.get_id()] = var
            params.append((var, self.sorts.rust(x.sort())))
        inner.f = Function("", [], body.sort())  # no tail calls out of a closure
        block = inner.block(body)
        used = {id(_root(p.var)) for p, _ in _uses_block(block)}
        used |= {id(p.var) for p, _ in _uses_block(block)}
        captured = {k: v for k, v in captured.items() if id(v[1]) in used}
        closure = Closure(params, block, wrap, captured, keep)
        if not tupled:
            closure.tupled = False  # type: ignore
        return closure

    def sequence(self, t: Term, kind: int, args: list[Term]) -> Node:
        name = t.decl().name()
        if isinstance(t, smt.SeqRef) and t.is_string_value():
            chars = _string_chars(t)
            literal = "".join(_rust_char(c) for c in chars)
            return _literal(f'text("{literal}")')
        if (
            kind == z3.Z3_OP_SEQ_MAP
            or kind == z3.Z3_OP_SEQ_MAPI
            or kind == z3.Z3_OP_SEQ_FOLDL
        ):
            op = {z3.Z3_OP_SEQ_MAP: "map", z3.Z3_OP_SEQ_MAPI: "mapi"}.get(kind, "foldl")
            rest = [self.node(a) for a in args[1:]]
            f = self.closure(args[0], lambda f: f, keep=False, tupled=False)
            modes = ["own"] * (len(rest) - 1) + ["ref", "own"]

            def call(*xs: str) -> str:
                return f"{_deref(xs[-2])}.{op}({', '.join([*xs[:-2], xs[-1]])})"

            return Prim(call, [*rest, f], modes)
        if kind == z3.Z3_OP_SEQ_EMPTY:
            return _literal(f"Seq::<{self.sorts.rust(t.sort().basis())}>::from(vec![])")
        if kind == z3.Z3_OP_SEQ_CONCAT:
            return self.concat(args)
        nodes = [self.node(a) for a in args]
        if kind == z3.Z3_OP_SEQ_UNIT:
            return Prim(lambda x: f"Seq::from(vec![{x}])", nodes, ["own"])
        if kind == z3.Z3_OP_SEQ_LENGTH:
            return Prim(lambda s: f"{_deref(s)}.length()", nodes, ["ref"])
        if kind == z3.Z3_OP_SEQ_NTH or (
            kind == z3.Z3_OP_INTERNAL and name == "seq.nth_i"
        ):
            if self.copy(t):
                return Prim(
                    lambda s, i: f"(*{_deref(s)}.nth({i}))", nodes, ["ref", "own"]
                )
            return Prim(
                lambda s, i: f"{_deref(s)}.nth({i}).clone()", nodes, ["ref", "own"]
            )
        if kind == z3.Z3_OP_INTERNAL and name == "seq.nth_u":
            return _literal('trap("index out of range")')
        if kind == z3.Z3_OP_SEQ_AT:
            return Prim(
                lambda s, i: f"{_deref(s)}.extract({i}, 1)", nodes, ["ref", "own"]
            )
        if kind == z3.Z3_OP_SEQ_EXTRACT:
            return Prim(
                lambda s, i, n: f"{_deref(s)}.extract({i}, {n})",
                nodes,
                ["ref", "own", "own"],
            )
        if kind == z3.Z3_OP_SEQ_CONTAINS:
            _same(self.sorts, args[0].sort())  # refuses floats
            return Prim(
                lambda s, p: f"{_deref(s)}.contains_seq({p})", nodes, ["ref", "ref"]
            )
        raise NotImplementedError(f"cannot compile {t}")

    def concat(self, args: list[Term]) -> Node:
        """Literals at once, and single elements pushed."""
        flat: list[Term] = []
        for a in args:
            nested = _kind(a) == z3.Z3_OP_SEQ_CONCAT and a.get_id() not in self.env
            flat += _flatten(a, self.env) if nested else [a]
        unit = [
            _kind(a) == z3.Z3_OP_SEQ_UNIT and a.get_id() not in self.env for a in flat
        ]
        first = unit.index(False) if False in unit else len(flat)
        nodes, modes, codes = [], [], []
        if first:
            nodes += [self.node(a.arg(0)) for a in flat[:first]]
            modes += ["own"] * first
            start = lambda xs: f"Seq::from(vec![{', '.join(xs)}])"  # noqa: E731
        else:
            nodes, modes, first = [self.node(flat[0])], ["own"], 1
            start = lambda xs: xs[0]  # noqa: E731
        for a, single in zip(flat[first:], unit[first:]):
            nodes.append(self.node(a.arg(0) if single else a))
            modes.append("own" if single else "ref")
            codes.append(".push({})" if single else ".concat({})")

        def code(*xs: str) -> str:
            tail = "".join(c.format(x) for c, x in zip(codes, xs[first:]))
            return start(xs[:first]) + tail

        return Prim(code, nodes, modes)


def _flatten(t: Term, env) -> list[Term]:
    if _kind(t) != z3.Z3_OP_SEQ_CONCAT or t.get_id() in env:
        return [t]
    return [x for a in t.children() for x in _flatten(a, env)]


def _literal(code: str) -> Prim:
    return Prim(lambda: code, [], [])


def _deref(code: str) -> str:
    """A receiver: ``(&x).f()`` is ``x.f()``."""
    if code.startswith("&") and re.fullmatch(r"&[\w.]+", code):
        return code[1:]
    return code if re.fullmatch(r"[\w.]+", code) else f"({code})"


def _string_chars(t: smt.SeqRef) -> list[int]:
    import ctypes

    size = z3.Z3_get_string_length(t.ctx_ref(), t.as_ast())
    chars = (ctypes.c_uint * size)()
    z3.Z3_get_string_contents(t.ctx_ref(), t.as_ast(), size, chars)
    return list(chars)


def _rust_char(c: int) -> str:
    if chr(c).isascii() and chr(c).isprintable() and c not in (34, 92):
        return chr(c)
    if 0xD800 <= c < 0xE000 or c > 0x2FFFF:
        raise NotImplementedError(f"character {c:#x} in a string literal")
    return f"\\u{{{c:x}}}"


def _literals(cond: Term):
    """``x, values`` if ``cond`` asks whether ``x`` is one of some literals."""
    if _kind(cond) == z3.Z3_OP_OR:
        parts = [_literals(c) for c in cond.children()]
        if not parts or any(p is None or not p[0].eq(parts[0][0]) for p in parts):  # type: ignore
            return None
        return parts[0][0], [v for p in parts for v in p[1]]  # type: ignore
    if _kind(cond) != z3.Z3_OP_EQ:
        return None
    x, y = cond.children()
    for x, y in ((x, y), (y, x)):
        if isinstance(y, (smt.IntNumRef, smt.BitVecNumRef)):
            if smt.is_int_value(x) or smt.is_bv_value(x):
                return None
            return x, [str(y.as_long())]
        if _kind(y) == z3.Z3_OP_CHAR_CONST and _kind(x) != z3.Z3_OP_CHAR_CONST:
            return x, [str(y.params()[0])]
    return None


# Scalar operators

_COMPARE = {
    z3.Z3_OP_LE: "<=", z3.Z3_OP_LT: "<", z3.Z3_OP_GE: ">=", z3.Z3_OP_GT: ">",
    z3.Z3_OP_ULEQ: "<=", z3.Z3_OP_ULT: "<", z3.Z3_OP_UGEQ: ">=", z3.Z3_OP_UGT: ">",
    z3.Z3_OP_CHAR_LE: "<=",
    z3.Z3_OP_FPA_EQ: "==", z3.Z3_OP_FPA_LT: "<", z3.Z3_OP_FPA_GT: ">",
    z3.Z3_OP_FPA_LE: "<=", z3.Z3_OP_FPA_GE: ">=",
}  # fmt: skip
_SIGNED = {
    z3.Z3_OP_SLEQ: "<=",
    z3.Z3_OP_SLT: "<",
    z3.Z3_OP_SGEQ: ">=",
    z3.Z3_OP_SGT: ">",
}
_INT = {
    z3.Z3_OP_ADD: "add", z3.Z3_OP_SUB: "sub", z3.Z3_OP_MUL: "mul",
    z3.Z3_OP_IDIV: "div", z3.Z3_OP_MOD: "modulo",
}  # fmt: skip
_WRAPPING = {
    z3.Z3_OP_BADD: "wrapping_add",
    z3.Z3_OP_BSUB: "wrapping_sub",
    z3.Z3_OP_BMUL: "wrapping_mul",
}
_BITS = {z3.Z3_OP_BAND: "&", z3.Z3_OP_BOR: "|", z3.Z3_OP_BXOR: "^"}
_BV_METHOD = {  # name, and whether it needs the width
    z3.Z3_OP_BUDIV: ("udiv", False), z3.Z3_OP_BUREM: ("urem", False),
    z3.Z3_OP_BSDIV: ("sdiv", True), z3.Z3_OP_BSREM: ("srem", True), z3.Z3_OP_BSMOD: ("smod", True),
    z3.Z3_OP_BSHL: ("shl", True), z3.Z3_OP_BLSHR: ("lshr", True), z3.Z3_OP_BASHR: ("ashr", True),
    z3.Z3_OP_EXT_ROTATE_LEFT: ("rotl", True), z3.Z3_OP_EXT_ROTATE_RIGHT: ("rotr", True),
}  # fmt: skip
_BV_METHOD_NAMED = {  # what simplify makes when it knows the divisor is not 0
    "bvudiv_i": ("udiv", False), "bvurem_i": ("urem", False), "bvsdiv_i": ("sdiv", True),
    "bvsrem_i": ("srem", True), "bvsmod_i": ("smod", True),
}  # fmt: skip
_FLOAT = {
    z3.Z3_OP_FPA_ADD: "+",
    z3.Z3_OP_FPA_SUB: "-",
    z3.Z3_OP_FPA_MUL: "*",
    z3.Z3_OP_FPA_DIV: "/",
}
_CLASSIFY = {
    z3.Z3_OP_FPA_IS_NAN: "{}.is_nan()", z3.Z3_OP_FPA_IS_INF: "{}.is_infinite()",
    z3.Z3_OP_FPA_IS_ZERO: "({} == 0.0)", z3.Z3_OP_FPA_IS_NORMAL: "{}.is_normal()",
    z3.Z3_OP_FPA_IS_SUBNORMAL: "{}.is_subnormal()",
    z3.Z3_OP_FPA_IS_NEGATIVE: "same_sign({}, true)", z3.Z3_OP_FPA_IS_POSITIVE: "same_sign({}, false)",
}  # fmt: skip


def _scalar(sorts: Sorts, t: Term, kind: int, args: list[Term]):
    """The code of a scalar operator, and how it takes its arguments."""
    own = ["own"] * len(args)
    sort = t.sort()

    def folded(op: Callable[[str, str], str]):
        def code(*xs: str) -> str:
            result = xs[0]
            for x in xs[1:]:
                result = op(result, x)
            return result

        return code, own

    if kind in (z3.Z3_OP_TRUE, z3.Z3_OP_FALSE):
        return (lambda: "true" if kind == z3.Z3_OP_TRUE else "false"), own
    if kind == z3.Z3_OP_NOT:
        return (lambda x: f"(!{x})"), own
    if kind == z3.Z3_OP_XOR:
        return (lambda x, y: f"({x} != {y})"), own
    if kind in (z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT):
        same = _same(sorts, args[0].sort())
        mode = ["own" if sorts.is_copy(a.sort()) else "ref" for a in args]
        if kind == z3.Z3_OP_EQ:
            return same, mode
        if len(args) == 2:
            return (lambda x, y: f"(!{same(x, y)})"), mode

        def distinct(*xs: str) -> str:
            names = [f"d{i}" for i in range(len(xs))]
            pairs = [
                f"!{same(names[i], names[j])}"
                for i in range(len(xs))
                for j in range(i + 1, len(xs))
            ]
            return f"{{ let ({', '.join(names)}) = ({', '.join(xs)}); {' && '.join(pairs)} }}"

        return distinct, mode
    if kind in _COMPARE:
        return (lambda x, y: f"({_cast(x)} {_COMPARE[kind]} {y})"), own
    if kind in _SIGNED:
        w = args[0].sort().size()
        return (lambda x, y: f"({_signed(x, w)} {_SIGNED[kind]} {_signed(y, w)})"), own
    if kind == z3.Z3_OP_CHAR_IS_DIGIT:
        return (lambda x: f"(48..58).contains(&{x})"), own
    if kind in _CLASSIFY:
        if "same_sign" in _CLASSIFY[kind]:
            negative = "" if "true" in _CLASSIFY[kind] else "!"
            return (
                lambda x: f"({{ let x = {x}; !x.is_nan() && {negative}x.is_sign_negative() }})"
            ), own
        return (lambda x: _CLASSIFY[kind].format(x)), own
    if _is_int(sort):
        if isinstance(t, smt.IntNumRef):
            value = t.as_long()
            if not -(1 << 63) <= value < 1 << 63:
                raise NotImplementedError(f"{value} does not fit in i64")
            return (lambda: str(value) if value >= 0 else f"({value})"), own
        if kind in _INT:
            return folded(lambda x, y: f"{_INT[kind]}({x}, {y})")
        if kind == z3.Z3_OP_UMINUS:
            return (lambda x: f"neg({x})"), own
        if kind == z3.Z3_OP_CHAR_TO_INT:
            return (lambda x: f"i64::from({x})"), own
        if kind == z3.Z3_OP_BV2INT:
            w = args[0].sort().size()
            return (lambda x: f"i64::from({x})" if w <= 32 else f"to_int({x})"), own
        if kind == z3.Z3_OP_SBV2INT:
            w = args[0].sort().size()
            return (
                lambda x: f"to_int({_signed(x, w)})"
                if w > 64
                else f"({_signed(x, w)} as i64)"
            ), own
    if isinstance(sort, smt.CharSortRef):
        if kind == z3.Z3_OP_CHAR_CONST:
            (code,) = t.params()
            if code > 0x2FFFF:
                raise NotImplementedError(f"{code} is not a Char")
            return (lambda: str(code)), own
        if kind == z3.Z3_OP_CHAR_FROM_BV:
            return (lambda x: f"to_char({x})"), own
    if isinstance(sort, smt.BitVecSortRef):
        return _bitvec(sorts, t, kind, args, own, folded)
    if isinstance(sort, smt.FPSortRef):
        return _floating(sorts, t, kind, args, own)
    raise NotImplementedError(f"cannot compile {t}")


def _same(sorts: Sorts, sort: smt.SortRef):
    if isinstance(sort, smt.FPSortRef):
        return lambda x, y: f"same_{sorts.rust(sort)}({x}, {y})"
    if sorts.has_float(sort):
        raise NotImplementedError(f"equality on {sort}, which contains floats")
    if sorts.is_copy(sort):
        if isinstance(sort, smt.DatatypeSortRef):
            return lambda x, y: f"(({x}) == ({y}))"
        return lambda x, y: f"({_cast(x)} == {y})"
    return lambda x, y: f"(*{x} == *{y})"


def _cast(x: str) -> str:
    """``x as T < y`` would read ``T < y`` as a generic."""
    return f"({x})" if re.search(r" as \w+$", x) else x


def _signed(x: str, w: int) -> str:
    return f"({x} as i{w})" if w == container(w) else f"{x}.signed({w})"


def _bitvec(sorts: Sorts, t: Term, kind: int, args: list[Term], own, folded):
    width = t.sort().size()
    bits = container(width)
    typ = f"u{bits}"

    def mask(x: str) -> str:
        return x if width == bits else f"({x} & {hex((1 << width) - 1)})"

    def convert(x: str, source: int, target: int = bits) -> str:
        return x if container(source) == target else f"({x} as u{target})"

    if isinstance(t, smt.BitVecNumRef):
        value = t.as_long()
        return (
            lambda: f"{value if value < 256 else hex(value)}{'_' if value >= 256 else ''}{typ}"
        ), own
    if kind in _WRAPPING:
        return folded(lambda x, y: mask(f"{x}.{_WRAPPING[kind]}({y})"))
    if kind in _BITS:
        return folded(lambda x, y: f"({x} {_BITS[kind]} {y})")
    if kind == z3.Z3_OP_BNOT:
        return (lambda x: mask(f"(!{x})")), own
    if kind in (z3.Z3_OP_BNAND, z3.Z3_OP_BNOR, z3.Z3_OP_BXNOR):
        op = {z3.Z3_OP_BNAND: "&", z3.Z3_OP_BNOR: "|", z3.Z3_OP_BXNOR: "^"}[kind]
        return (lambda *xs: mask(f"(!({f' {op} '.join(xs)}))")), own
    if kind == z3.Z3_OP_BNEG:
        return (lambda x: mask(f"{x}.wrapping_neg()")), own
    name = t.decl().name()
    if kind in _BV_METHOD or name in _BV_METHOD_NAMED:
        op, wide = _BV_METHOD.get(kind) or _BV_METHOD_NAMED[name]
        amount = args[1]
        if op in ("shl", "lshr") and isinstance(amount, smt.BitVecNumRef):
            k = amount.as_long()
            if k >= width:
                return (lambda x, _: f"0{typ}"), own
            if op == "shl":
                return (lambda x, _: mask(f"({x} << {k})")), own
            return (lambda x, _: f"({x} >> {k})"), own
        if wide:
            return (lambda x, y: mask(f"{x}.{op}({y}, {width})")), own
        return (lambda x, y: f"{x}.{op}({y})"), own
    if kind == z3.Z3_OP_CONCAT:
        widths = [a.sort().size() for a in args]

        def concat(*xs: str) -> str:
            parts, low = [], width
            for x, w in zip(xs, widths):
                low -= w
                part = convert(x, w)
                parts.append(f"({part} << {low})" if low else part)
            return f"({' | '.join(parts)})"

        return concat, own
    if kind == z3.Z3_OP_EXTRACT:
        high, low = t.params()
        w = args[0].sort().size()

        def extract(x: str) -> str:
            if low:
                x = f"({x} >> {low})"
            x = convert(x, w)
            # Casting to a narrower type masks, and so does shifting the rest out
            return x if high == w - 1 else mask(x)

        return extract, own
    if kind == z3.Z3_OP_ZERO_EXT:
        return (lambda x: convert(x, args[0].sort().size())), own
    if kind == z3.Z3_OP_SIGN_EXT:
        w = args[0].sort().size()
        return (lambda x: mask(f"({_signed(x, w)} as {typ})")), own
    if kind in (z3.Z3_OP_ROTATE_LEFT, z3.Z3_OP_ROTATE_RIGHT):
        (amount,) = t.params()
        op = "rotl" if kind == z3.Z3_OP_ROTATE_LEFT else "rotr"
        if width == bits:
            op = "rotate_left" if kind == z3.Z3_OP_ROTATE_LEFT else "rotate_right"
            return (lambda x: f"{x}.{op}({amount % width})"), own
        return (lambda x: mask(f"{x}.{op}({amount % width}, {width})")), own
    if kind == z3.Z3_OP_REPEAT:
        w = args[0].sort().size()
        ones = sum(1 << i for i in range(0, width, w))
        return (lambda x: f"{convert(x, w)}.wrapping_mul({hex(ones)})"), own
    if kind == z3.Z3_OP_BCOMP:
        return (lambda x, y: f"u8::from({_cast(x)} == {y})"), own
    if kind == z3.Z3_OP_BREDOR:
        return (lambda x: f"u8::from({_cast(x)} != 0)"), own
    if kind == z3.Z3_OP_BREDAND:
        w = args[0].sort().size()
        return (lambda x: f"u8::from({_cast(x)} == {hex((1 << w) - 1)})"), own
    if kind == z3.Z3_OP_CHAR_TO_BV:
        return (lambda x: x), own
    if kind == z3.Z3_OP_INT2BV:
        return (lambda x: mask(f"({x} as {typ})")), own
    if kind == z3.Z3_OP_FPA_TO_IEEE_BV:
        return (lambda x: f"bits_{sorts.rust(args[0].sort())}({x})"), own
    raise NotImplementedError(f"cannot compile {t}")


def _floating(sorts: Sorts, t: Term, kind: int, args: list[Term], own):
    typ = sorts.rust(t.sort())
    bits = f"u{typ[1:]}"
    if smt.is_fp_value(t):
        if t.isNaN():
            return (lambda: f"{typ}::NAN"), own
        value = smt.simplify(smt.fpToIEEEBV(t)).as_long()  # type: ignore
        return (lambda: f"{typ}::from_bits({hex(value)})"), own

    def nearest(rm: Term) -> None:
        if _kind(rm) != z3.Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN:
            raise NotImplementedError(
                f"cannot compile {t}: Rust rounds to nearest even"
            )

    if kind in _FLOAT:
        nearest(args[0])
        return (lambda x, y: f"({x} {_FLOAT[kind]} {y})"), own
    if kind == z3.Z3_OP_FPA_SQRT:
        nearest(args[0])
        return (lambda x: f"{x}.sqrt()"), own
    if kind == z3.Z3_OP_FPA_NEG:
        return (lambda x: f"(-{x})"), own
    if kind == z3.Z3_OP_FPA_ABS:
        return (lambda x: f"{x}.abs()"), own
    if kind == z3.Z3_OP_FPA_TO_FP and len(args) == 1:
        return (lambda x: f"{typ}::from_bits({x})"), own
    if kind == z3.Z3_OP_FPA_TO_FP and len(args) == 2:
        nearest(args[0])
        if isinstance(args[1].sort(), smt.FPSortRef):
            return (lambda x: f"({x} as {typ})"), own
        if isinstance(args[1].sort(), smt.BitVecSortRef):
            w = args[1].sort().size()
            return (lambda x: f"({_signed(x, w)} as {typ})"), own
    if kind == z3.Z3_OP_FPA_TO_FP_UNSIGNED:
        nearest(args[0])
        return (lambda x: f"({x} as {typ})"), own
    if kind == z3.Z3_OP_FPA_FP:
        e, s = args[1].sort().size(), args[2].sort().size()
        return (
            lambda a,
            b,
            c: f"{typ}::from_bits(({a} as {bits}) << {e + s} | ({b} as {bits}) << {s} | ({c} as {bits}))"
        ), own
    raise NotImplementedError(f"cannot compile {t}")


# What a block uses


def _root(var: Var) -> Var:
    while var.source is not None:
        var = var.source.var
    return var


def _uses(node: Node, mode: str = "own") -> Iterator[tuple[Place, str]]:
    """Every place ``node`` mentions, and whether it needs the value or a look at it."""
    if isinstance(node, Place):
        yield node, "ref" if node.copy else mode
    elif isinstance(node, Prim):
        for a, m in zip(node.args, node.modes):
            yield from _uses(a, m)
    elif isinstance(node, Call):
        for i, a in enumerate(node.args):
            yield from _uses(a, "own" if i in node.function.owned else "ref")
    elif isinstance(node, Again):
        for i, a in enumerate(node.args):
            if _unchanged(node, i):
                yield a, "ref"  # type: ignore
            else:
                yield from _uses(a, "own" if i in node.function.owned else "ref")
    elif isinstance(node, Match):
        yield from _uses(node.scrutinee, "ref")
        for _, b in node.arms:
            yield from _uses_block(b)
        if node.default is not None:
            yield from _uses_block(node.default)
    elif isinstance(node, Cond):
        yield from _uses(node.first)
        for b in node.rest:
            yield from _uses_block(b)
    elif isinstance(node, Closure):
        for place, _ in _uses_block(node.body):
            for outer, inner in node.captured.values():
                if place.var is inner:
                    yield (
                        Place(outer, place.path if not node.keep else (), place.copy),
                        "ref",
                    )
    else:
        raise AssertionError(node)


def _uses_stmt(s: "Let | Fields", fields: str = "ref") -> Iterator[tuple[Place, str]]:
    """What a statement uses. ``fields``: the mode for taking a constructor apart."""
    if isinstance(s, Let):
        yield from _uses(s.value)
    else:
        yield s.source, fields


def _uses_block(block: Block) -> Iterator[tuple[Place, str]]:
    for s in block.stmts:
        yield from _uses_stmt(s)
    yield from _uses(block.result)


def _unchanged(node: Again, i: int) -> bool:
    a = node.args[i]
    return isinstance(a, Place) and a.var is node.function.params[i] and not a.path


def _schedule(stmts: "list[Let | Fields]") -> "list[Let | Fields]":
    """Scalars as early as they can be: they may read what a later statement consumes."""
    if len(stmts) < 2 or all(s.copy for s in stmts):
        return stmts
    index = {id(s.var): i for i, s in enumerate(stmts)}
    after: list[list[int]] = [[] for _ in stmts]
    waits = [0] * len(stmts)
    for i, s in enumerate(stmts):
        for j in {index[id(p.var)] for p, _ in _uses_stmt(s) if id(p.var) in index}:
            after[j].append(i)
            waits[i] += 1
    ready = [(not s.copy, i) for i, s in enumerate(stmts) if waits[i] == 0]
    heapq.heapify(ready)
    order = []
    while ready:
        _, i = heapq.heappop(ready)
        order.append(stmts[i])
        for j in after[i]:
            waits[j] -= 1
            if waits[j] == 0:
                heapq.heappush(ready, (not stmts[j].copy, j))
    assert len(order) == len(stmts)
    return order


def _again(block: Block) -> Iterator[Again]:
    """The calls of a function to itself in tail position."""
    node = block.result
    if isinstance(node, Again):
        yield node
    elif isinstance(node, Match):
        for _, b in node.arms:
            yield from _again(b)
        if node.default is not None:
            yield from _again(node.default)
    elif isinstance(node, Cond) and node.op == "if":
        for b in node.rest:
            yield from _again(b)


def _borrow(functions: list[Function]) -> None:
    """Find the parameters that must be owned: the others are only looked at."""
    changed = True
    while changed:
        changed = False
        for f in functions:
            assert f.body is not None
            position = {id(v): i for i, v in enumerate(f.params)}
            owned = {
                position[id(_root(p.var))]
                for p, mode in _uses_block(f.body)
                if mode == "own" and id(_root(p.var)) in position
            }
            for again in _again(f.body):
                for i, a in enumerate(again.args):
                    # A reference to something made in the loop would not live long enough
                    if not isinstance(a, Place):
                        owned.add(i)
                    elif position.get(id(_root(a.var))) is None:
                        owned.add(i)
                    elif position[id(_root(a.var))] in f.owned and not _unchanged(
                        again, i
                    ):
                        owned.add(i)
            if not owned <= f.owned:
                f.owned |= owned
                changed = True


# Blocks to Rust


class _Live:
    """The places used later."""

    def __init__(self, places: dict[int, set[tuple[str, ...]]] | None = None):
        self.places = places or {}

    def copy(self) -> "_Live":
        return _Live({k: set(v) for k, v in self.places.items()})

    def add(self, place: Place) -> None:
        self.places.setdefault(id(place.var), set()).add(place.path)
        if place.var.ref and place.var.source is not None:
            self.add(place.var.source)

    def later(self, place: Place) -> bool:
        """Is ``place``, a part of it, or what it is part of used later?"""
        return any(
            p[: len(place.path)] == place.path[: len(p)]
            for p in self.places.get(id(place.var), ())
        )

    def join(self, others: "list[_Live]") -> None:
        for other in others:
            for k, v in other.places.items():
                self.places.setdefault(k, set()).update(v)


class _Emitter:
    def __init__(self, sorts: Sorts):
        self.sorts = sorts
        self.borrowed: list[Fields] = []  # bound here by reference

    def function(self, f: Function) -> str:
        assert f.body is not None
        params = []
        for i, v in enumerate(f.params):
            copy = self.sorts.is_copy(v.sort)
            v.ref = not copy and i not in f.owned
            again = any(not _unchanged(a, i) for a in _again(f.body))
            params.append(
                f"{'mut ' if again else ''}{v.name}: {'&' if v.ref else ''}{self.sorts.rust(v.sort)}"
            )
        body = self.block(f.body, _Live())
        if f.loops:
            body = f"loop {{ return {body}; }}"
        elif body.startswith("{"):
            body = body[1:-1]
        return f"pub fn {f.name}({', '.join(params)}) -> {self.sorts.rust(f.result)} {{\n{body}\n}}\n"

    def place(self, p: Place, mode: str, live: _Live) -> str:
        code = ".".join((p.var.name, *p.path))
        if p.copy:
            live.add(p)
            return code
        if mode == "ref":
            live.add(p)
            return code if p.var.ref and not p.path else f"&{code}"
        moved = not p.var.ref and not live.later(p)
        live.add(p)
        return code if moved else f"{code}.clone()"

    def block(self, block: Block, live: _Live, statements: str = "") -> str:
        """The code of ``block``. ``live`` is what is used after it, and becomes what is used from its start."""
        # Fields borrowed outside, because another branch uses the whole value, may be moved out here.
        again = [s for s in self.borrowed if self.consume(s, block, 0, live)]
        if again:
            outside, self.borrowed = (
                self.borrowed,
                [s for s in self.borrowed if s not in again],
            )
            for s in again:
                s.var.ref = False
            code = self.block(
                Block([*again, *block.stmts], block.result), live, statements
            )
            for s in again:
                s.var.ref = True
            self.borrowed = outside
            return code
        # Whether a constructor's fields are moved out or borrowed is needed to print what uses them.
        depth = len(self.borrowed)
        for k, s in enumerate(block.stmts):
            if isinstance(s, Fields):
                s.var.ref = not self.consume(s, block, k + 1, live)
                if s.var.ref and not _root_ref(s.source.var):
                    self.borrowed.append(s)
        lines = [self.bare(block.result, live)]
        for s in reversed(block.stmts):
            if isinstance(s, Fields):
                pattern, unpack = self.pattern(s)
                live.add(s.source)
                source = ".".join((s.source.var.name, *s.source.path))
                if s.source.var.ref and not s.source.path:
                    source = "*" + source
                line = f'let {pattern} = {source} else {{ trap("wrong constructor") }};'
                lines += [unpack] if unpack else []
                lines.append(line)
            else:
                lines.append(f"let {s.var.name} = {self.bare(s.value, live)};")
        del self.borrowed[depth:]
        lines = [statements] * bool(statements) + lines[::-1]
        return lines[0] if len(lines) == 1 else "{\n" + "\n".join(lines) + "\n}"

    def consume(self, s: Fields, block: Block, k: int, live: _Live) -> bool:
        """Move the fields of ``s`` out? Only if nothing else uses the value and a field is consumed."""
        if s.source.var.ref or live.later(s.source):
            return False
        used = _Live()
        consumed = False
        uses = [u for t in block.stmts[k:] for u in _uses_stmt(t, "own")]
        for p, mode in [*uses, *_uses(block.result)]:
            if _root_is(p.var, s.var):
                consumed |= mode == "own" and not p.copy
            else:
                used.add(p)
        return consumed and not used.later(s.source)

    def pattern(self, s: Fields) -> tuple[str, str]:
        """The pattern that binds the fields, and what to do then."""
        boxed = (s.enum.get_id(), s.constructor) in self.sorts.recursive
        variant = self.sorts.variant(s.enum, s.constructor)
        if s.var.ref:
            return f"{variant}(ref {s.var.name})", ""
        unpack = f"let {s.var.name} = {s.var.name}.take();" if boxed else ""
        return f"{variant}({s.var.name})", unpack

    def bare(self, node: Node, live: _Live) -> str:
        """The code of ``node`` where it needs no parentheses."""
        code = self.node(node, "own", live)
        return (
            code[1:-1]
            if code.startswith(("(if ", "(match ")) and not isinstance(node, Prim)
            else code
        )

    def node(self, node: Node, mode: str, live: _Live) -> str:
        """The code of ``node``, updating ``live`` from after it to before it."""
        if isinstance(node, Place):
            return self.place(node, mode, live)
        code = self.value(node, live)
        return f"&{code}" if mode == "ref" else code

    def args(self, nodes: list[Node], modes: list[str], live: _Live) -> list[str]:
        """Arguments run from left to right, so they are printed from right to left."""
        for a, m in zip(nodes, modes):
            if m == "ref" and isinstance(
                a, Place
            ):  # still borrowed when the ones after it run
                live.add(a)
        out = [self.node(a, m, live) for a, m in zip(nodes[::-1], modes[::-1])]
        return out[::-1]

    def value(self, node: Node, live: _Live) -> str:
        if isinstance(node, Prim):
            modes = list(node.modes)
            return node.code(*self.args(node.args, modes, live))
        if isinstance(node, Call):
            f = node.function
            modes = [
                "own" if i in f.owned or self.sorts.is_copy(v.sort) else "ref"
                for i, v in enumerate(f.params)
            ]
            return f"{f.name}({', '.join(self.args(node.args, modes, live))})"
        if isinstance(node, Again):
            return self.again(node, live)
        if isinstance(node, Cond):
            return self.cond(node, live)
        if isinstance(node, Match):
            return self.match(node, live)
        assert isinstance(node, Closure)
        return self.closure(node, live)

    def again(self, node: Again, live: _Live) -> str:
        f = node.function
        changed = [i for i in range(len(f.params)) if not _unchanged(node, i)]
        for i in range(len(f.params)):
            if i not in changed:
                live.add(Place(f.params[i], (), False))
        modes = ["ref" if f.params[i].ref else "own" for i in changed]
        args = self.args([node.args[i] for i in changed], modes, live)
        if not changed:
            return "continue"
        names = [f.params[i].name for i in changed]
        if len(names) == 1:
            return f"{{ {names[0]} = {args[0]}; continue }}"
        return f"{{ ({', '.join(names)}) = ({', '.join(args)}); continue }}"

    def cond(self, node: Cond, live: _Live) -> str:
        if node.op == "if":
            branches = [live.copy() for _ in node.rest]
            then, other = (
                self.block(b, after) for b, after in zip(node.rest, branches)
            )
            live.join(branches)
            first = self.node(node.first, "own", live)
            if not other.startswith("if "):
                other = _braces(other)
            return f"(if {first} {_braces(then)} else {other})"
        codes = []
        for b in reversed(node.rest):
            inside = live.copy()
            codes.append(self.block(b, inside))
            live.join([inside])
        codes.append(self.node(node.first, "own", live))
        return f"({f' {node.op} '.join(codes[::-1])})"

    def match(self, node: Match, live: _Live) -> str:
        arms, after = [], []
        scrutinee = node.scrutinee
        for patterns, block in [*node.arms, (None, node.default)]:
            if block is None:
                continue
            inside = live.copy()
            outside = len(self.borrowed)
            pattern, unpack = "_", ""
            if patterns is not None and node.enum is None:
                pattern = " | ".join(patterns)
            elif patterns is not None:
                (i,) = patterns
                pattern = self.sorts.variant(node.enum, i)
                if node.enum.constructor(i).arity() > 0:
                    pattern += "(..)"
                    first = next(
                        (
                            s
                            for s in block.stmts
                            if isinstance(s, Fields)
                            and s.constructor == i
                            and isinstance(scrutinee, Place)
                            and s.source.var is scrutinee.var
                            and s.source.path == scrutinee.path
                        ),
                        None,
                    )
                    if first is not None:
                        rest = [s for s in block.stmts if s is not first]
                        block = Block(rest, block.result)
                        first.var.ref = not self.consume(first, block, 0, inside)
                        pattern, unpack = self.pattern(first)
                        if first.var.ref and not _root_ref(first.source.var):
                            self.borrowed.append(first)
            code = self.block(block, inside, unpack)
            del self.borrowed[outside:]
            after.append(inside)
            arms.append(f"{pattern} => {code},")
        live.join(after)
        if node.enum is not None:
            assert isinstance(scrutinee, Place)
            live.add(scrutinee)
            code = ".".join((scrutinee.var.name, *scrutinee.path))
            if scrutinee.var.ref and not scrutinee.path:
                code = "*" + code
        else:
            code = self.node(scrutinee, "own", live)
        return f"(match {code} {{\n" + "\n".join(arms) + "\n})"

    def closure(self, node: Closure, live: _Live) -> str:
        inside = _Live()
        for _, v in node.captured.values():
            inside.add(Place(v, (), False))
        params = ", ".join(f"{v.name}: {typ}" for v, typ in node.params)
        if len(node.params) > 1 and getattr(node, "tupled", True):
            names = ", ".join(v.name for v, _ in node.params)
            params = f"({names}): ({', '.join(typ for _, typ in node.params)})"
        body = self.block(node.body, inside)
        if not node.keep:
            for outer, _ in node.captured.values():
                live.add(Place(outer, (), False))
            return node.wrap(f"|{params}| {body}")
        code = node.wrap(f"move |{params}| {body}")
        lets = []
        for outer, _ in node.captured.values():
            if outer.sort is not None and not self.sorts.is_copy(outer.sort):
                place = self.place(Place(outer, (), False), "own", live)
                lets.append(f"let {outer.name} = {place};")
            else:
                live.add(Place(outer, (), True))
        return f"{{ {' '.join(lets)} {code} }}" if lets else code


def _root_ref(var: Var) -> bool:
    """Is what ``var`` belongs to only borrowed by this function?"""
    return _root(var).ref


def _root_is(var: Var, target: Var) -> bool:
    while var is not target and var.source is not None:
        var = var.source.var
    return var is target


def _braces(code: str) -> str:
    return code if code.startswith("{") else f"{{ {code} }}"
