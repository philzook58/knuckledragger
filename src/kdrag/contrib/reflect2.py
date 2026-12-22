"""
Reflect a small immutable subset of Python into Knuckledragger definitions.

`reflect` takes the sorts of the arguments and then of the result, like `smt.Function`.

>>> Int, Bool = smt.IntSort(), smt.BoolSort()
>>> @reflect(Int, Int)
... def fact(n):
...     return 1 if n <= 0 else n * fact(n - 1)
>>> fact.defn
|= ForAll(n, fact(n) == If(n <= 0, 1, n*fact(n - 1)))

A loop becomes a tail-recursive function of the variables it uses. It returns the variables it changes,
as a tuple if there are several. These functions are in `loops` and their parameters in `loop_params`.
The end of a `range` is a parameter too, since Python evaluates it once.

>>> @reflect(Int, Int)
... def sum_to(n):
...     acc = 0
...     for i in range(n + 1):
...         acc += i
...     return acc
>>> sum_to.defn
|= ForAll(n, sum_to(n) == sum_to_loop0(0, n + 1, 0))
>>> sum_to.loops[0].defn
|= ForAll([acc, i!stop, i],
       sum_to_loop0(acc, i!stop, i) ==
       If(i < i!stop, sum_to_loop0(acc + i, i!stop, i + 1), acc))
>>> sum_to.loop_params[0]
[acc, i!stop, i]

A reflected function runs the Python on Python values and builds a term from terms. It also runs in
WebAssembly, if `kdrag.contrib.wasm` supports its sorts, so the three can be compared. Only Int, Bool
and BitVec can be passed to `wasm`. `agrees` takes lists, tuples and reflected functions too.

>>> fact(5), fact(smt.Int("n") + 1), fact.wasm(5)
(120, fact(n + 1), 120)
>>> fact.agrees(5)
True

So `fact(5) == 120` is just `True`. For a statement to prove, use `fact.term`, which always builds a term.
It converts Python values to the sorts of the arguments.

>>> kd.prove(fact.term(0) == 1, by=[fact.defn])
|= fact(0) == 1

Sorts flow inward from the result, the arguments of calls and annotations. A variable that is returned
has the sort of the result, and a variable keeps its first sort. Otherwise the first value of a variable
needs an annotation, `x: list[int] = []`, if it is `[]` or a lambda.

>>> IntList = smt.SeqSort(Int)
>>> @reflect(IntList, smt.ArraySort(Int, Bool), IntList)
... def keep(xs, p):
...     out = []
...     for x in xs:
...         if p(x):
...             out = out + [x]
...     return out
>>> @reflect(IntList, Int, IntList)
... def above(xs, n):
...     return keep(xs, lambda x: x > n)
>>> above.defn
|= ForAll([xs, n], above(xs, n) == keep(xs, Lambda(x, x > n)))
>>> above([3, 1, 2], 1), above.agrees([3, 1, 2], 1)
([3, 2], True)

Values are immutable, so `xs += [x]` on a list is an error. A lambda is a value too, so it cannot use a
variable that may change after it is made, unless it is an argument of a call that returns only data.

A `match` can also take datatypes apart, but only in the definition, since their constructors are not
Python classes. Such a function can't use `agrees`. Compare it with an expected value in WebAssembly.

>>> Tree = kd.Inductive("Reflect2BinTree")
>>> Tree.declare("Leaf")
>>> Tree.declare("Node", ("left", Tree), ("key", Int), ("right", Tree))
>>> Tree = Tree.create()
>>> @reflect(Tree, Int)
... def size(t):
...     match t:
...         case Tree.Leaf:
...             return 0
...         case Tree.Node(l, _, r):
...             return size(l) + 1 + size(r)
>>> from kdrag.contrib.wasm import WasmFunction
>>> WasmFunction([], size(Tree.Node(Tree.Leaf, 5, Tree.Leaf)) == 1)()
True

Calls can be to reflected functions, `kd.define`d functions, constructors, variables that are functions,
and these intrinsics, which have a translation built in:

- `store(f, i, v)` is the function `f` changed to give `v` at `i`. In Python an array is a function, so
  read it with `f(i)`. `f[i]` also works in a definition, but not in Python.
- `p._replace(x=1)` is the struct `p` with some fields changed.
- `len`, `abs`, `min` and `max` of two arguments.
- `range`, `enumerate` and `zip`, but only to loop over. They are not lists.
- `sum`, `any` and `all` of a list or of a generator like `x > 0 for x in xs`.

A comprehension with one `for`, and `sum`, `any` and `all`, become loops in `loops` like any other.
`x in (1, 2)` is `Or(x == 1, x == 2)`.

>>> @reflect(IntList, IntList)
... def doubled(xs):
...     return [2 * x for x in xs if x > 0]
>>> doubled.loops[0].defn
|= ForAll([x!acc, x!rest],
       doubled_loop0(x!acc, x!rest) ==
       If(Length(x!rest) > 0,
          doubled_loop0(If(Nth(x!rest, 0) > 0,
                           Concat(x!acc,
                                  Unit(2*Nth(x!rest, 0))),
                           x!acc),
                        seq.extract(x!rest,
                                    1,
                                    Length(x!rest) - 1)),
          x!acc))

>>> Point = kd.Struct("Reflect2Point", ("x", Int), ("y", Int))
>>> @reflect(Point, Point)
... def flip(p):
...     return Point(p.y, p.x)._replace(y=~p.x)
>>> flip.defn
|= ForAll(p, flip(p) == Reflect2Point(y(p), -x(p) - 1))

Names are looked up once, when `reflect` runs, in the function's closure, its globals and then the
builtins. An intrinsic is recognized by the object found, so `import store as put` works and a `store`
of your own is not mistaken for it. Python looks names up again at each call, so rebinding a global
later changes what the Python does and not the definition.

>>> offset = 1
>>> @reflect(Int, Int)
... def shift(n):
...     return n + offset
>>> offset = 100
>>> shift(0), shift.wasm(0), shift.agrees(0)
(100, 1, False)

Where the Python returns a value, the definition returns the same value. In particular `//` and `%`
round down and negative indices count from the end. Where the Python raises, the definition still has
some value. This holds for Int, Bool, lists (Seq), tuples, datatypes and functions (arrays). Other sorts
use their Knuckledragger operators: `<` on BitVec is signed, and `+` wraps.

As with `kd.define`, termination is not checked. Loops are always consistent, but a recursive function
that does not terminate, like `f(n) = f(n) + 1`, can be inconsistent.

After an `if` or `match` each variable is a conditional term. But if a branch contains a `return`,
`break` or `continue`, the statements after it are compiled once per branch that can reach them.
The conditional terms share their parts, but `wasm` repeats what both sides of one use, so there a dozen
`if`s that update the same variable are slow.
"""

import ast
import builtins
import functools
import inspect
import operator
import textwrap
import types
from collections.abc import Callable
from typing import NamedTuple, TypeGuard

import kdrag as kd
import kdrag.smt as smt
from kdrag.cast import cast
from kdrag.reflect import sort_of_type

__all__ = ["Reflected", "reflect", "store"]

Env = dict[str, smt.ExprRef]

INT, BOOL = smt.IntSort(), smt.BoolSort()
_OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.BitAnd: operator.and_,
    ast.BitOr: operator.or_,
    ast.BitXor: operator.xor,
    ast.LShift: operator.lshift,
    ast.RShift: operator.rshift,
    # For `n < 0` Python calls `(0).__gt__(n)` first, since numerals are a subclass of ArithRef
    ast.Eq: smt.Eq,
    ast.NotEq: lambda x, y: x.__ne__(y),
    ast.Lt: lambda x, y: x.__lt__(y),
    ast.LtE: lambda x, y: x.__le__(y),
    ast.Gt: lambda x, y: x.__gt__(y),
    ast.GtE: lambda x, y: x.__ge__(y),
}


class Reflected(smt.FuncDeclRef):
    """A defined function, together with the Python function it came from."""

    def __init__(self, f: Callable, decl: smt.FuncDeclRef, loops, loop_params):
        super().__init__(decl.ast, decl.ctx)  # type: ignore[ty:missing-attribute]
        functools.update_wrapper(self, f)
        self.decl, self.loops, self.loop_params = decl, loops, loop_params

    def __call__(self, *args):
        if any(isinstance(arg, smt.AstRef) for arg in args):
            return self.term(*args)
        # Always building a term here would do so in the middle of a recursive Python function
        return self.__wrapped__(*args)  # type: ignore[ty:missing-attribute]

    def term(self, *args) -> smt.ExprRef:
        """Apply the definition to terms or Python values, like `f.term(n, [1, 2])`."""
        if len(args) != self.arity():
            raise TypeError(f"{self} takes {self.arity()} arguments, got {len(args)}")
        return self.decl(*[_lower(x, self.domain(i)) for i, x in enumerate(args)])

    @functools.cached_property
    def wasm(self):
        """The definition as a `WasmFunction`."""
        from kdrag.contrib.wasm import WasmFunction

        params = [smt.Const(f"x{i}", self.domain(i)) for i in range(self.arity())]
        return WasmFunction(params, self.decl(*params))

    def agrees(self, *args) -> bool:
        """
        Does the definition, run in WebAssembly, give what the Python gives?

        An argument that is a function must be reflected, so that Python can run it too.
        """
        from kdrag.contrib.wasm import WasmFunction

        value = _lower(self.__wrapped__(*args), self.range())  # type: ignore[ty:missing-attribute]
        return bool(WasmFunction([], smt.Eq(self.term(*args), value))())


def reflect(*sorts: smt.SortRef) -> Callable[[types.FunctionType], Reflected]:
    """
    Define the function that a Python function computes. `sorts` are its argument sorts, then its result sort.
    """
    *domain, result = sorts

    def decorate(f: types.FunctionType) -> Reflected:
        return _Reflector(f, domain, result).define()

    return decorate


def store(f, i, v):
    """
    The function `f` changed to give `v` at `i`. Assignment `f[i] = v` would mutate `f`.
    An intrinsic of `reflect`, where it becomes `smt.Store`.

    >>> square = lambda x: x * x
    >>> store(square, 3, 0)(3), store(square, 3, 0)(4)
    (0, 16)
    >>> smt.simplify(store(smt.K(smt.IntSort(), smt.IntVal(7)), 3, 0)[3])
    0
    """
    if isinstance(f, smt.ExprRef):
        return smt.Store(f, i, v)
    return lambda j: v if j == i else f(j)


def _lower(v: object, sort: smt.SortRef) -> smt.ExprRef:
    """A Python value as a term."""
    if isinstance(v, smt.ExprRef):
        return cast(sort, v)
    if isinstance(v, tuple) and _is_tuple(sort, len(v)):
        mk = sort.constructor(0)
        return mk(*[_lower(x, mk.domain(i)) for i, x in enumerate(v)])
    if isinstance(v, list) and _is_seq(sort):
        return _seq([_lower(x, sort.basis()) for x in v], sort)
    if isinstance(sort, smt.ArraySortRef) and callable(v):
        # Running a Python function on a term would take one side of each `if`
        if not isinstance(v, Reflected):
            raise TypeError(f"Reflect {v} to use it as a term")
        xs = [smt.FreshConst(s) for s in smt.domains(sort)]
        return smt.Lambda(xs, v.decl(*xs))
    if isinstance(v, int) and isinstance(sort, smt.BitVecSortRef):
        # cast would wrap, and Python does not
        if not 0 <= v < 1 << sort.size():
            raise OverflowError(f"{v} does not fit in {sort}")
    return cast(sort, v)


def _seq(elts: list[smt.ExprRef], sort: smt.SeqSortRef) -> smt.ExprRef:
    if len(elts) < 2:
        return smt.Unit(elts[0]) if elts else smt.Empty(sort)
    # Balanced, since what traverses a term recursively fails on a deep one
    mid = len(elts) // 2
    return smt.Concat(_seq(elts[:mid], sort), _seq(elts[mid:], sort))


def _numeral(t: smt.ExprRef) -> int | None:
    return t.as_long() if isinstance(t, smt.IntNumRef) else None


def _floordiv(x, y):
    """z3 agrees with Python for a positive divisor. Otherwise Python divides the negations."""
    if (_numeral(y) or 0) > 0:
        return x / y
    return smt.If(y >= 0, x / y, -x / -y)


def _mod(x, y):
    if (_numeral(y) or 0) > 0:
        return x % y
    return smt.If(y >= 0, x % y, -(-x % -y))


def _is_tuple(s: smt.SortRef, n: int) -> TypeGuard[smt.DatatypeSortRef]:
    return (
        isinstance(s, smt.DatatypeSortRef)
        and kd.is_tuple_sort(s)
        and s.constructor(0).arity() == n
    )


def _is_seq(s: smt.SortRef) -> TypeGuard[smt.SeqSortRef]:
    return isinstance(s, smt.SeqSortRef) and not s.is_string()


def _is_data(s: smt.SortRef) -> bool:
    """Is it clear that no value of this sort holds a function?"""
    if _is_seq(s):
        return _is_data(s.basis())
    if isinstance(s, smt.DatatypeSortRef) and kd.is_tuple_sort(s):
        mk = s.constructor(0)
        return all(_is_data(mk.domain(i)) for i in range(mk.arity()))
    return s.eq(INT) or s.eq(BOOL) or isinstance(s, smt.BitVecSortRef)


def _first(s):
    return s[0]


def _drop(s, n: int):
    return smt.SubSeq(s, n, smt.Length(s) - n)


def _fields(t: smt.ExprRef) -> list[smt.ExprRef]:
    """The components of a tuple."""
    sort = t.sort()
    assert isinstance(sort, smt.DatatypeSortRef)
    mk = sort.constructor(0)
    if smt.is_app(t) and t.decl().eq(mk):
        return t.children()
    return [sort.accessor(0, i)(t) for i in range(mk.arity())]


def _stored(*nodes: ast.AST) -> set[str]:
    """The variables that some statements bind."""
    out = set()
    walked = [n for node in nodes for n in ast.walk(node)]
    # The variables of a comprehension are its own
    own = {
        n
        for c in walked
        if isinstance(c, ast.comprehension)
        for n in ast.walk(c.target)
    }
    for n in walked:
        if n in own:
            continue
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
            out.add(n.id)
        elif isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name is not None:
            out.add(n.name)
    return out


def _names(*nodes: ast.AST) -> set[str]:
    names = (n for node in nodes for n in ast.walk(node) if isinstance(n, ast.Name))
    return {n.id for n in names}


def _free(e: ast.AST) -> set[str]:
    """The names that `e` uses, except the parameters of lambdas in it."""
    if isinstance(e, ast.Lambda):
        return _free(e.body) - {arg.arg for arg in e.args.args}
    if isinstance(e, ast.Name):
        return {e.id}
    return set().union(*map(_free, ast.iter_child_nodes(e)))


def _bind(params: Env, body: smt.ExprRef) -> tuple[list[smt.ExprRef], smt.ExprRef]:
    """
    Variables to bind in place of the fresh constants `params`, and `body` in terms of them.
    They have the names in the Python, or if `body` has another constant of that name, a longer one.
    """
    taken = {d.name() for d in kd.utils.decls(body) if d.arity() == 0}
    vs: list[smt.ExprRef] = []
    for x, v in params.items():
        name = x
        while name in taken or (name != x and name in params):
            name += "_"
        taken.add(name)
        vs.append(smt.Const(name, v.sort()))
    return vs, smt.substitute(body, *zip(params.values(), vs))


def _may_exit(stmt: ast.stmt) -> bool:
    """May `stmt` go anywhere other than to the next statement?"""
    match stmt:
        case ast.Return() | ast.Break() | ast.Continue():
            return True
        case ast.If(_, yes, no):
            return any(map(_may_exit, yes + no))
        case ast.Match(_, cases):
            return any(_may_exit(s) for case in cases for s in case.body)
        case _:  # a loop catches its own exits
            return False


class _Exits(NamedTuple):
    """What the enclosing loop does with the variables at `continue` and at `break`."""

    again: Callable[[Env], smt.ExprRef]
    leave: Callable[[Env], smt.ExprRef]


class _Iter(NamedTuple):
    """Something to loop over: its first state, and what to do with a later state."""

    start: Env
    more: Callable[[Env], smt.BoolRef]
    item: Callable[[Env], smt.ExprRef]
    next: Callable[[Env], Env]


class _Loop(NamedTuple):
    decl: smt.FuncDeclRef
    params: Env
    state: list[str]
    binders: list[smt.ExprRef]


class _Reflector:
    def __init__(self, f: types.FunctionType, domain, result: smt.SortRef):
        self.f = f
        lines, self.first = inspect.getsourcelines(f)
        source = textwrap.dedent("".join(lines))
        self.file, self.lines = inspect.getsourcefile(f), source.splitlines()
        fun = ast.parse(source).body[0]
        if not isinstance(fun, ast.FunctionDef):
            raise TypeError(f"Expected a function made with `def`, got {f}")
        self.fun = fun
        args = fun.args
        names = [arg.arg for arg in args.args]
        if ast.unparse(args) != ", ".join(ast.unparse(arg) for arg in args.args):
            raise self.error(fun, "only plain positional parameters are supported")
        if len(names) != len(domain):
            raise self.error(
                fun, f"{len(names)} parameters but {len(domain)} argument sorts"
            )
        self.params = {x: smt.FreshConst(s, x) for x, s in zip(names, domain)}
        self.result = result
        self.decl = smt.Function(fun.name, *domain, result)
        code = f.__code__
        # Python treats a name bound anywhere in a function as local to all of it
        self.locals = {*code.co_varnames, *code.co_cellvars}
        # The function's own cell is still empty
        cells = zip(code.co_freevars, f.__closure__ or ())
        self.scope = f.__globals__ | {
            x: cell.cell_contents for x, cell in cells if x != fun.name
        }
        self.loops: dict[ast.stmt, _Loop] = {}
        self.parents = {c: n for n in ast.walk(fun) for c in ast.iter_child_nodes(n)}
        # Lambdas that are gone before any variable changes
        self.brief: set[ast.expr] = set()
        self.folds: dict[tuple[ast.expr, smt.SortRef], ast.For] = {}

        # A variable that is returned has the sort of the result
        self.sorts: dict[str, smt.SortRef] = {}
        for n in ast.walk(fun):
            match n:
                case ast.Return(ast.Name(x)):
                    self.sorts[x] = result
                case ast.Return(ast.Tuple(elts)) if _is_tuple(result, len(elts)):
                    mk = result.constructor(0)
                    for i, x in enumerate(elts):
                        if isinstance(x, ast.Name):
                            self.sorts[x.id] = mk.domain(i)

    def define(self) -> Reflected:
        for n in ast.walk(self.fun):
            match n:
                case ast.Expr(ast.Call(ast.Attribute(ast.Name(x), "append"), [y])):
                    new = f"{x} = {x} + [{ast.unparse(y)}]"
                    raise self.error(n, f"this changes `{x}`; use `{new}`")
                case ast.Expr(value) if not isinstance(value, ast.Constant):
                    raise self.error(n, "the value of this is not used")
        body = self.block(self.fun.body, self.params, None)
        decl = kd.define(self.fun.name, *_bind(self.params, body))
        loops = self.loops.values()
        return Reflected(
            self.f,
            decl,
            [loop.decl for loop in loops],
            [loop.binders for loop in loops],
        )

    def rebound(self, x: str, lam: ast.Lambda) -> bool:
        """May `x` change after `lam` is made? In Python `lam` would then see the new value."""
        node: ast.AST = lam
        while (node := self.parents[node]) is not self.fun:
            match node:
                case ast.Lambda(args) if x in {arg.arg for arg in args.args}:
                    return False
                case ast.comprehension(target) if x in _stored(target):
                    return True
                case ast.ListComp(_, gens) | ast.GeneratorExp(_, gens):
                    if any(x in _stored(gen.target) for gen in gens):
                        return True
                case ast.For() | ast.While() | ast.Assign() | ast.AnnAssign():
                    if x in _stored(node):
                        return True
        return any(
            x in _stored(n) and (n.lineno, n.col_offset) > (lam.lineno, lam.col_offset)
            for n in ast.walk(self.fun)
            if isinstance(n, (ast.Name, ast.MatchAs, ast.MatchStar))
        )

    def error(self, node, msg: str) -> SyntaxError:
        """An error that Python prints with the offending source line."""
        line = self.first + node.lineno - 1
        text = self.lines[node.lineno - 1]
        return SyntaxError(msg, (self.file, line, node.col_offset + 1, text))

    # Expressions: `check` pushes a sort in, `infer` reads one off.

    def check(self, e: ast.expr, sort: smt.SortRef, env: Env) -> smt.ExprRef:
        match e:
            case ast.IfExp(test, yes, no):
                return smt.If(
                    self.check(test, BOOL, env),
                    self.check(yes, sort, env),
                    self.check(no, sort, env),
                )
            case ast.List(elts) if _is_seq(sort):
                return _seq([self.check(x, sort.basis(), env) for x in elts], sort)
            case ast.Tuple(elts) if _is_tuple(sort, len(elts)):
                mk = sort.constructor(0)
                sorts = [mk.domain(i) for i in range(len(elts))]
                return mk(*[self.check(x, s, env) for x, s in zip(elts, sorts)])
            case ast.Lambda(args, body) if isinstance(sort, smt.ArraySortRef):
                names, domain = [arg.arg for arg in args.args], smt.domains(sort)
                if len(names) != len(domain):
                    raise self.error(e, f"expected {len(domain)} parameters")
                for x in sorted(_free(e) & set(env)):
                    if e not in self.brief and self.rebound(x, e):
                        raise self.error(
                            e,
                            f"in Python this lambda would see later changes to `{x}`; "
                            "use a variable that is assigned once, outside of loops",
                        )
                vs = {x: smt.FreshConst(s, x) for x, s in zip(names, domain)}
                return smt.Lambda(*_bind(vs, self.check(body, sort.range(), env | vs)))
            case ast.ListComp(elt, [gen]) if _is_seq(sort):
                return self.fold(e, "list", elt, gen, sort, env)
            case _:
                return self.coerce(e, self.infer(e, env), sort)

    def coerce(self, node, t: smt.ExprRef, sort: smt.SortRef, name=None):
        """Int literals are also BitVecs."""
        if t.sort().eq(sort):
            return t
        n = _numeral(t)
        if n is not None and isinstance(sort, smt.BitVecSortRef):
            return smt.BitVecVal(n, sort)
        name = name or ast.unparse(node)
        raise self.error(node, f"`{name}` has sort {t.sort()}, expected {sort}")

    def both(self, left: ast.expr, right: ast.expr, env: Env):
        """Two operands at a common sort."""
        if isinstance(left, ast.List) and not isinstance(right, ast.List):
            y, x = self.both(right, left, env)
            return x, y
        x = self.infer(left, env)
        if not smt.is_int(x):
            return x, self.check(right, x.sort(), env)
        y = self.infer(right, env)
        return self.coerce(left, x, y.sort()), y

    def infer(self, e: ast.expr, env: Env) -> smt.ExprRef:
        try:
            return self._infer(e, env)
        except (smt.Z3Exception, TypeError, AttributeError, NotImplementedError) as err:
            raise self.error(e, f"{ast.unparse(e)}: {err}") from err

    def _infer(self, e: ast.expr, env: Env) -> smt.ExprRef:
        match e:
            case ast.Constant(v):
                return self.term(e, v)
            case ast.Name() | ast.Attribute():
                return self.term(e, self.value(e, env))
            case ast.UnaryOp(ast.USub(), ast.Constant(int(v))):
                return smt.IntVal(-v)
            case ast.UnaryOp(ast.USub(), x):
                return -self.infer(x, env)
            case ast.UnaryOp(ast.Invert(), x):
                t = self.infer(x, env)
                if smt.is_bool(t):
                    raise self.error(e, "`~` on a bool is an int in Python; use `not`")
                return -t - 1 if smt.is_int(t) else ~t
            case ast.UnaryOp(ast.Not(), x):
                return smt.Not(self.check(x, BOOL, env))
            case ast.BoolOp(op, xs):
                ts = [self.check(x, BOOL, env) for x in xs]
                return smt.And(*ts) if isinstance(op, ast.And) else smt.Or(*ts)
            case ast.BinOp(left, op, right):
                return self.binop(e, left, op, right, env)
            case ast.Compare(left, ops, rights):
                pairs = zip([left, *rights], ops, rights)
                ts = [self.compare(e, x, op, y, env) for x, op, y in pairs]
                return ts[0] if len(ts) == 1 else smt.And(*ts)
            case ast.IfExp(test, yes, no):
                return smt.If(self.check(test, BOOL, env), *self.both(yes, no, env))
            case ast.Tuple([]):
                return kd.Unit.tt
            case ast.Tuple(elts):
                return kd.tuple_(*[self.infer(x, env) for x in elts])
            case ast.List([x, *_]):
                return self.check(e, smt.SeqSort(self.infer(x, env).sort()), env)
            case ast.ListComp(elt, [gen]):
                sort = smt.SeqSort(self.element(elt, gen, env))
                return self.fold(e, "list", elt, gen, sort, env)
            case ast.List() | ast.Lambda():
                raise self.error(e, "cannot infer the sort here; annotate the variable")
            case ast.Call(ast.Attribute(base, "_replace"), [], keywords):
                return self.replace(e, self.infer(base, env), keywords, env)
            case ast.Call(func, args, []):
                return self.call(e, self.value(func, env), args, env)
            case ast.Subscript(base, index):
                return self.subscript(e, self.infer(base, env), index, env)
            case _:
                raise self.error(e, "unsupported expression")

    def value(self, e: ast.expr, env: Env) -> object:
        """What a dotted name refers to: a term for a variable, or else any Python object."""
        match e:
            case ast.Name(x):
                if x in env:
                    return env[x]
                if x == self.fun.name:
                    return self.decl
                if x in self.locals:
                    raise self.error(e, f"`{x}` may be unbound here")
                if x in self.scope:
                    return self.scope[x]
                if hasattr(builtins, x):
                    return getattr(builtins, x)
                raise self.error(e, f"`{x}` is not defined")
            case ast.Attribute(base, attr):
                return getattr(self.value(base, env), attr)
            case _:
                return self.infer(e, env)

    def term(self, e: ast.expr, v: object) -> smt.ExprRef:
        if isinstance(v, smt.ExprRef):
            return v
        if isinstance(v, bool):
            return smt.BoolVal(v)
        if isinstance(v, int):
            return smt.IntVal(v)
        raise self.error(e, f"`{ast.unparse(e)}` is not a term")

    def binop(self, e, left, op, right, env: Env) -> smt.ExprRef:
        if isinstance(op, ast.Pow):
            n = _numeral(self.infer(right, env)) or 0
            if n <= 0:
                raise self.error(right, "the exponent must be a positive literal")
            return self.infer(left, env) ** n
        x, y = self.both(left, right, env)
        if smt.is_int(x) and isinstance(op, ast.FloorDiv):
            return _floordiv(x, y)
        if smt.is_int(x) and isinstance(op, ast.Mod):
            return _mod(x, y)
        if isinstance(op, ast.Div):
            raise self.error(e, "`/` is a float in Python; use `//`")
        if type(op) not in _OPS or (
            smt.is_bool(x) and isinstance(op, (ast.Add, ast.Sub, ast.Mult))
        ):
            raise self.error(e, f"unsupported operator on {x.sort()}")
        return _OPS[type(op)](x, y)

    def compare(self, e, left, op, right, env: Env) -> smt.BoolRef:
        match op:
            case ast.In() if isinstance(right, (ast.List, ast.Tuple)):
                pairs = [self.both(left, x, env) for x in right.elts]
                return smt.Or(*[smt.Eq(x, y) for x, y in pairs])
            case ast.In():
                xs = self.infer(right, env)
                sort = xs.sort()
                if _is_seq(sort):
                    x = self.check(left, sort.basis(), env)
                    return smt.Contains(xs, smt.Unit(x))
                if isinstance(sort, smt.ArraySortRef) and sort.range().eq(BOOL):
                    return smt.Select(xs, self.check(left, sort.domain(), env))
                raise self.error(e, f"`in` is not supported on {sort}")
            case ast.NotIn():
                return smt.Not(self.compare(e, left, ast.In(), right, env))
            case _ if type(op) in _OPS:
                return _OPS[type(op)](*self.both(left, right, env))
            case _:
                raise self.error(e, "unsupported comparison")

    def replace(self, e, t, keywords: list[ast.keyword], env: Env) -> smt.ExprRef:
        """A struct with some fields changed."""
        sort, fields = t.sort(), {}
        if isinstance(sort, smt.DatatypeSortRef) and sort.num_constructors() == 1:
            accessors = [
                sort.accessor(0, i) for i in range(sort.constructor(0).arity())
            ]
            fields = {acc.name(): acc.range() for acc in accessors}
        changes: dict[str, smt.ExprRef] = {}
        for kw in keywords:
            if kw.arg is None or kw.arg not in fields:
                raise self.error(e, f"{sort} has no field `{kw.arg}` to replace")
            changes[kw.arg] = self.check(kw.value, fields[kw.arg], env)
        return t._replace(**changes)

    def call(self, e, f: object, args: list[ast.expr], env: Env) -> smt.ExprRef:
        if isinstance(f, smt.DatatypeSortRef) and f.num_constructors() == 1:
            f = f.constructor(0)
        if isinstance(f, smt.FuncDeclRef):
            domain = [f.domain(i) for i in range(f.arity())]
        elif isinstance(f, smt.ExprRef) and isinstance(f.sort(), smt.ArraySortRef):
            domain = smt.domains(f.sort())
        elif f is store and len(args) == 3:
            a = self.infer(args[0], env)
            if not isinstance(a.sort(), smt.ArraySortRef):
                raise self.error(e, f"cannot store in {a.sort()}")
            i = self.check(args[1], a.sort().domain(), env)
            return smt.Store(a, i, self.check(args[2], a.sort().range(), env))
        elif f is range or f is enumerate or f is zip:
            raise self.error(e, f"`{f.__name__}` can only be looped over")
        elif f is len and len(args) == 1:
            return smt.Length(self.infer(args[0], env))
        elif f is abs and len(args) == 1:
            x = self.infer(args[0], env)
            return smt.If(x >= 0, x, -x)
        elif (f is sum or f is any or f is all) and len(args) == 1:
            match args[0]:
                case ast.GeneratorExp(elt, [gen]):
                    pass
                case xs:
                    items = self.infer(xs, env).sort()
                    if f is not sum and not items.eq(smt.SeqSort(BOOL)):
                        raise self.error(e, f"`{f.__name__}` needs bools, got {items}")
                    elt, target = ast.Name("x", ast.Load()), ast.Name("x", ast.Store())
                    gen = ast.comprehension(target, xs, [], 0)
            sort = self.element(elt, gen, env) if f is sum else BOOL
            return self.fold(e, f.__name__, elt, gen, sort, env)
        elif (f is min or f is max) and len(args) == 2:
            x, y = self.both(*args, env)
            return smt.If(x <= y if f is min else x >= y, x, y)
        else:
            name = ast.unparse(e.func)
            if any(f is g for g in (store, len, abs, min, max, sum, any, all)):
                raise self.error(e, f"unsupported arguments of `{name}`")
            raise self.error(e, f"`{name}` is not a reflected or defined function")
        if len(args) != len(domain):
            raise self.error(e, f"expected {len(domain)} arguments, got {len(args)}")
        f = f.decl if isinstance(f, Reflected) else f
        if _is_data(f.range() if isinstance(f, smt.FuncDeclRef) else f.sort().range()):
            self.brief |= {x for x in args if isinstance(x, ast.Lambda)}
        return f(*[self.check(x, s, env) for x, s in zip(args, domain)])

    def element(self, elt: ast.expr, gen: ast.comprehension, env: Env) -> smt.SortRef:
        """The sort of the elements that a comprehension makes."""
        it = self.iterate(gen.iter, gen.target, env)
        own = _stored(gen.target)
        inner = {x: t for x, t in env.items() if x not in own}
        return self.infer(elt, self.bind(gen.target, it.item(it.start), inner)).sort()

    def fold(self, e, kind: str, elt, gen: ast.comprehension, sort, env: Env):
        """A comprehension as the loop that computes it in a variable `acc`."""
        # Not a Python name, so it cannot clash with one
        acc = f"{ast.unparse(gen.target)}!acc"
        start = {
            "list": lambda: smt.Empty(sort),
            "sum": lambda: self.coerce(e, smt.IntVal(0), sort),
            "any": lambda: smt.BoolVal(False),
            "all": lambda: smt.BoolVal(True),
        }[kind]()
        if (e, sort) not in self.folds:
            load, store_ = ast.Name(acc, ast.Load()), ast.Name(acc, ast.Store())

            def assign(value: ast.expr) -> ast.stmt:
                return ast.Assign([store_], value)

            body: list[ast.stmt]
            match kind:
                case "list":
                    new = ast.List([elt], ast.Load())
                    body = [assign(ast.BinOp(load, ast.Add(), new))]
                case "sum":
                    body = [assign(ast.BinOp(load, ast.Add(), elt))]
                case "any":
                    body = [ast.If(elt, [assign(ast.Constant(True)), ast.Break()], [])]
                case _:
                    test = ast.UnaryOp(ast.Not(), elt)
                    body = [
                        ast.If(test, [assign(ast.Constant(False)), ast.Break()], [])
                    ]
            for cond in reversed(gen.ifs):
                body = [ast.If(cond, body, [])]
            stmt = ast.For(gen.target, gen.iter, body, [])
            for n in ast.walk(stmt):
                if not hasattr(n, "lineno"):
                    ast.copy_location(n, e)
            self.folds[e, sort] = stmt
        return self.loop(self.folds[e, sort], env | {acc: start})[acc]

    def subscript(self, e, xs, index: ast.expr, env: Env) -> smt.ExprRef:
        sort = xs.sort()
        if _is_seq(sort):
            n = smt.Length(xs)
            match index:
                case ast.Slice(lo, hi, None):
                    stop = n if hi is None else self.index(hi, n, env)
                    if lo is None:
                        return smt.SubSeq(xs, 0, stop)
                    start = self.index(lo, n, env, clamp=True)
                    return smt.SubSeq(xs, start, stop - start)
                case ast.Slice():
                    raise self.error(e, "slices with a step are not supported")
            return xs[self.index(index, n, env)]
        if isinstance(sort, smt.ArraySortRef):
            domain = smt.domains(sort)
            many = isinstance(index, ast.Tuple) and len(domain) > 1
            return self.call(e, xs, index.elts if many else [index], env)
        if kd.is_tuple_sort(sort):
            i, fields = _numeral(self.infer(index, env)), _fields(xs)
            if i is None or not -len(fields) <= i < len(fields):
                raise self.error(index, "expected a literal index within the tuple")
            return fields[i]
        raise self.error(e, f"cannot index {sort}")

    def index(self, e: ast.expr, n, env: Env, clamp=False):
        """A negative index counts from the end. The start of a slice stops at 0."""
        i = self.check(e, INT, env)
        wrapped = n + i
        if clamp:
            wrapped = smt.If(wrapped >= 0, wrapped, 0)
        k = _numeral(i)
        if k is not None:
            return i if k >= 0 else wrapped
        return smt.If(i >= 0, i, wrapped)

    # Statements

    def assigned(self, target: ast.expr, value: ast.expr, env: Env) -> smt.ExprRef:
        """The value of an assignment, at the sort of its target if that is known."""
        match target, value:
            case ast.Name(x), _ if x in env:
                return self.check(value, env[x].sort(), env)
            case ast.Name(x), _ if x in self.sorts:
                return self.check(value, self.sorts[x], env)
            case ast.Tuple(xs), ast.Tuple(es) if 0 < len(xs) == len(es):
                return kd.tuple_(*[self.assigned(x, e, env) for x, e in zip(xs, es)])
            case _:
                return self.infer(value, env)

    def bind(self, target: ast.expr, t: smt.ExprRef, env: Env) -> Env:
        match target:
            case ast.Name("_"):  # often reused at another sort
                return env
            case ast.Name(x):
                if x in env:
                    t = self.coerce(target, t, env[x].sort())
                return env | {x: t}
            case ast.Tuple(elts) if _is_tuple(t.sort(), len(elts)):
                for x, field in zip(elts, _fields(t)):
                    env = self.bind(x, field, env)
                return env
            case ast.Subscript() | ast.Attribute():
                raise self.error(target, "this changes a value; assign a new one")
            case _:
                raise self.error(target, f"cannot bind a value of sort {t.sort()}")

    def block(
        self, stmts: list[ast.stmt], env: Env, exits: _Exits | None
    ) -> smt.ExprRef:
        """The value of running `stmts`. Outside a loop (`exits` is None) they must return."""
        for n, stmt in enumerate(stmts):
            rest = stmts[n + 1 :]
            match stmt:
                case ast.Return(value):
                    if value is None:
                        raise self.error(stmt, "return needs a value")
                    return self.check(value, self.result, env)
                case ast.Break() if exits is not None:
                    return exits.leave(env)
                case ast.Continue() if exits is not None:
                    return exits.again(env)
                case ast.If(test, yes, no) if _may_exit(stmt):
                    return smt.If(
                        self.check(test, BOOL, env),
                        self.block(yes + rest, env, exits),
                        self.block(no + rest, env, exits),
                    )
                case ast.Match(subject, cases) if _may_exit(stmt):
                    arms = self.arms(self.infer(subject, env), cases, env)
                    ts = [
                        self.block(body + rest, inner, exits) for _, body, inner in arms
                    ]
                    acc = ts.pop()
                    for (cond, _, _), t in reversed(list(zip(arms, ts))):
                        acc = smt.If(cond, t, acc)
                    return acc
                case _:
                    env = self.step(stmt, env)
        if exits is None:
            raise self.error(self.fun, "may reach its end without a return")
        return exits.again(env)

    def run(self, stmts: list[ast.stmt], env: Env) -> Env:
        """The variables after `stmts`, which do not exit."""
        for stmt in stmts:
            env = self.step(stmt, env)
        return env

    def step(self, stmt: ast.stmt, env: Env) -> Env:
        """The variables after one statement that does not exit."""
        match stmt:
            case ast.Pass() | ast.Expr(ast.Constant()):
                return env
            case ast.Assign(targets, value):
                t = self.assigned(targets[0], value, env)
                for target in targets:
                    env = self.bind(target, t, env)
                return env
            case ast.AnnAssign(ast.Name(x), ann, ast.expr() as value):
                sort = eval(ast.unparse(ann), self.scope)
                if not isinstance(sort, smt.SortRef):
                    sort = sort_of_type(sort)
                return env | {x: self.check(value, sort, env)}
            case ast.AugAssign(ast.Name(x) as target, op, value):
                sort = self.infer(ast.copy_location(ast.Name(x), target), env).sort()
                if _is_seq(sort) or isinstance(sort, smt.ArraySortRef):
                    raise self.error(stmt, f"this mutates `{x}`; assign a new value")
                e = ast.copy_location(ast.BinOp(target, op, value), stmt)
                return self.bind(target, self.infer(e, env), env)
            case ast.If(test, yes, no):
                cond = self.check(test, BOOL, env)
                return self.merge(stmt, cond, self.run(yes, env), self.run(no, env))
            case ast.Match(subject, cases):
                arms = self.arms(self.infer(subject, env), cases, env)
                envs = [self.run(body, inner) for _, body, inner in arms]
                acc = envs.pop()
                for (cond, _, _), env1 in reversed(list(zip(arms, envs))):
                    acc = self.merge(stmt, cond, env1, acc)
                return acc
            case ast.While(orelse=[]) | ast.For(orelse=[]):
                return self.loop(stmt, env)
            case _:
                raise self.error(stmt, "unsupported statement")

    def merge(self, node, cond: smt.ExprRef, yes: Env, no: Env) -> Env:
        """The variables after a branch. One that only one side binds may be unbound."""
        env = {}
        for x in yes:
            if x in no:
                t, u = yes[x], no[x]
                if smt.is_int(t):
                    t = self.coerce(node, t, u.sort(), name=x)
                u = self.coerce(node, u, t.sort(), name=x)
                env[x] = t if t.eq(u) else smt.If(cond, t, u)
        return env

    def arms(self, x: smt.ExprRef, cases: list[ast.match_case], env: Env):
        """When each case applies, its body, and the variables that starts with. The last arm is the default."""
        arms = []
        for case in cases:
            conds, binds = self.pattern(case.pattern, x, env)
            inner = env | binds
            if case.guard is None:
                arms.append((smt.And(*conds), case.body, inner))
            else:
                guard = self.check(case.guard, BOOL, inner)
                arms.append((smt.And(*conds, guard), case.body, inner))
                # Python keeps what the pattern bound when the guard fails
                env = self.merge(case.pattern, smt.And(*conds), inner, env)
        # If some case always applies the last one needs no test. Otherwise go on after the match.
        s = smt.Solver()
        s.set("timeout", 1000)
        s.add(smt.Not(smt.Or(*[cond for cond, _, _ in arms])))
        if s.check() != smt.unsat:
            arms.append((smt.BoolVal(True), [], env))
        return arms

    def pattern(self, p: ast.pattern, x, env: Env) -> tuple[list[smt.ExprRef], Env]:
        """When `x` matches `p`, and the variables that binds."""
        sort = x.sort()
        conds: list[smt.ExprRef] = []
        binds: Env = {}
        parts = []
        match p:
            case ast.MatchAs(q, name):
                parts = [] if q is None else [(q, x)]
                binds = {} if name is None else {name: x}
            case ast.MatchValue(v):
                conds = [smt.Eq(x, self.check(v, sort, env))]
            case ast.MatchSingleton(bool(v)) if sort.eq(BOOL):
                conds = [x if v else smt.Not(x)]
            case ast.MatchOr(ps) if not _stored(p):
                alts = [self.pattern(q, x, env)[0] for q in ps]
                conds = [smt.Or(*[smt.And(*alt) for alt in alts])]
            case ast.MatchClass(cls, ps, [], []) if isinstance(
                sort, smt.DatatypeSortRef
            ):
                mks = [sort.constructor(i) for i in range(sort.num_constructors())]
                mk = self.constructor(cls, env)
                i = next(
                    (i for i, m in enumerate(mks) if mk is not None and m.eq(mk)), -1
                )
                if i < 0 or mks[i].arity() != len(ps):
                    raise self.error(p, f"not a constructor pattern of {sort}: {mks}")
                if len(mks) > 1:
                    conds = [sort.recognizer(i)(x)]
                parts = [(q, sort.accessor(i, j)(x)) for j, q in enumerate(ps)]
            case ast.MatchSequence(ps) if _is_tuple(sort, len(ps)):
                parts = list(zip(ps, _fields(x)))
            case ast.MatchSequence(ps) if _is_seq(sort):
                n = smt.Length(x)
                match ps:
                    case [*ps, ast.MatchStar(name)]:
                        conds = [n >= len(ps)] if ps else []
                        if name is not None:
                            binds = {name: _drop(x, len(ps)) if ps else x}
                    case _:
                        conds = [n == len(ps)]
                parts = [(q, x[i]) for i, q in enumerate(ps)]
            case _:
                raise self.error(p, f"unsupported pattern for {sort}")
        for q, part in parts:
            more, bound = self.pattern(q, part, env)
            conds, binds = conds + more, binds | bound
        return conds, binds

    def constructor(self, e: ast.expr, env: Env) -> smt.FuncDeclRef | None:
        """The declaration that the class of a pattern refers to."""
        try:
            f = self.value(e, env)
        except AttributeError as err:
            raise self.error(e, str(err)) from err
        if isinstance(f, smt.DatatypeSortRef) and f.num_constructors() == 1:
            return f.constructor(0)
        if isinstance(f, smt.ExprRef) and smt.is_const(f):  # like `Nil`
            return f.decl()
        return f if isinstance(f, smt.FuncDeclRef) else None

    def loop(self, stmt: ast.While | ast.For, env: Env) -> Env:
        """
        The variables after a loop. The loop is defined by

            loop(vs) == If(test(vs), loop(body(vs)), the variables in vs that body changes)
        """
        for n in ast.walk(stmt):
            if isinstance(n, ast.Return):
                raise self.error(n, "return inside a loop; set a variable and break")
        # What each kind of loop adds to the variables, and its `test`,
        # the variables its body starts with, and what `again` changes.
        start: Env = {}
        targets: set[str] = set()
        match stmt:
            case ast.While(test, body):
                reads = [stmt]

                def head(vs):
                    return self.check(test, BOOL, vs), vs, {}

            case ast.For(target, xs, body):
                it = self.iterate(xs, target, env)
                start, targets, reads = it.start, _stored(target), body

                def head(vs):
                    return it.more(vs), self.bind(target, it.item(vs), vs), it.next(vs)

        changed = _stored(*body) - targets
        # An `if` that exits brings us here once per branch
        if stmt not in self.loops:
            used = _names(*reads) | _stored(*body)
            params = {
                x: smt.FreshConst(t.sort(), x)
                for x, t in (env | start).items()
                if x in start or (x in used and x not in targets)
            }
            state = [x for x in params if x in changed]
            if not state:
                raise self.error(stmt, "the loop changes no variable bound before it")
            sorts = [params[x].sort() for x in state]
            result = sorts[0] if len(sorts) == 1 else kd.TupleSort(*sorts)
            decl = smt.Function(
                f"{self.fun.name}_loop{len(self.loops)}",
                *[v.sort() for v in params.values()],
                result,
            )
            self.loops[stmt] = _Loop(decl, params, state, [])
            test_, inner, step_ = head(params)

            def leave(env1: Env) -> smt.ExprRef:
                ts = self.loop_args(stmt, state, params, env1)
                return ts[0] if len(ts) == 1 else result(*ts)

            def again(env1: Env) -> smt.ExprRef:
                return decl(*self.loop_args(stmt, params, params, env1 | step_))

            body_ = self.block(body, inner, _Exits(again, leave))
            defn = smt.If(test_, body_, leave(params))
            vs, defn = _bind(params, defn)
            kd.define(decl.name(), vs, defn)
            self.loops[stmt].binders.extend(vs)
        decl, params, state, _ = self.loops[stmt]
        t = decl(*self.loop_args(stmt, params, params, env | start))
        after = dict(zip(state, [t] if len(state) == 1 else _fields(t)))
        # Whatever else the loop binds may be unbound after it
        gone = changed | targets
        return {
            x: after.get(x, v) for x, v in env.items() if x in after or x not in gone
        }

    def loop_args(self, stmt, names, params: Env, env: Env) -> list[smt.ExprRef]:
        for x in names:
            if x not in env:
                raise self.error(stmt, f"`{x}` may be unbound in this loop")
        return [self.coerce(stmt, env[x], params[x].sort(), name=x) for x in names]

    def iterate(self, xs: ast.expr, target: ast.expr, env: Env) -> _Iter:
        """What a `for` over `xs` keeps track of. The names of its state come from `target`."""
        taken: set[str] = set()

        def name(x: str) -> str:
            while x in taken:
                x += "!"
            taken.add(x)
            return x

        def count(label: str, lo, step: int, more) -> _Iter:
            i = name(label)
            return _Iter(
                {i: lo},
                lambda vs: more(vs[i], vs),
                lambda vs: vs[i],
                lambda vs: {i: vs[i] + step},
            )

        def together(its: list[_Iter]) -> _Iter:
            tests = [it.more for it in its]
            return _Iter(
                {x: t for it in its for x, t in it.start.items()},
                lambda vs: smt.And(*[test(vs) for test in tests]),
                lambda vs: kd.tuple_(*[it.item(vs) for it in its]),
                lambda vs: {x: t for it in its for x, t in it.next(vs).items()},
            )

        def worker(xs: ast.expr, target: ast.expr | None, label: str) -> _Iter:
            # `label` is not a Python name unless it is the target
            def part(k: int, n: int) -> tuple[ast.expr | None, str]:
                if isinstance(target, ast.Tuple) and len(target.elts) == n:
                    return target.elts[k], ast.unparse(target.elts[k])
                return None, f"{label}!{k}"

            f = self.value(xs.func, env) if isinstance(xs, ast.Call) else None
            match xs:
                case ast.Call(_, args, []) if f is range:
                    lo, stop, step = self.range(xs, args, env)
                    i = label if isinstance(target, ast.Name) else f"{label}!i"
                    # Another branch may reach this loop with another bound, even if this one is a literal
                    if _names(*args).isdisjoint(self.locals.union(env)):
                        bound, end = {}, lambda vs: stop
                    else:
                        key = name(f"{label}!stop")
                        bound, end = {key: stop}, lambda vs: vs[key]
                    it = count(
                        i,
                        lo,
                        step,
                        lambda i, vs: i < end(vs) if step > 0 else i > end(vs),
                    )
                    return it._replace(start=bound | it.start)
                case ast.Call(_, [ys], [] | [ast.keyword("start")]) | ast.Call(
                    _, [ys, _], []
                ) if f is enumerate:
                    first = [*xs.args[1:], *[kw.value for kw in xs.keywords]]
                    lo = self.check(first[0], INT, env) if first else smt.IntVal(0)
                    i, label_i = part(0, 2)
                    label_i = label_i if isinstance(i, ast.Name) else f"{label_i}!i"
                    index = count(label_i, lo, 1, lambda i, vs: smt.BoolVal(True))
                    items = worker(ys, *part(1, 2))
                    return together([index, items])._replace(more=items.more)
                case ast.Call(_, [_, *_] as args, []) if f is zip:
                    n = len(args)
                    return together(
                        [worker(a, *part(k, n)) for k, a in enumerate(args)]
                    )
                case ast.Call(func, _, _) if f is enumerate or f is zip:
                    raise self.error(
                        xs, f"unsupported arguments of `{ast.unparse(func)}`"
                    )
            items = self.infer(xs, env)
            if not _is_seq(items.sort()):
                raise self.error(xs, f"cannot loop over {items.sort()}")
            left = name(f"{label}!rest")
            return _Iter(
                {left: items},
                lambda vs: smt.Length(vs[left]) > 0,
                lambda vs: _first(vs[left]),
                lambda vs: {left: _drop(vs[left], 1)},
            )

        return worker(xs, target, ast.unparse(target))

    def range(self, stmt, args: list[ast.expr], env: Env):
        match args:
            case [hi]:
                lo, step = smt.IntVal(0), 1
            case [lo, hi]:
                lo, step = self.check(lo, INT, env), 1
            case [lo, hi, by]:
                lo, step = self.check(lo, INT, env), _numeral(self.infer(by, env))
                if not step or not _names(by).isdisjoint(self.locals.union(env)):
                    raise self.error(by, "the step must be a nonzero literal")
            case _:
                raise self.error(stmt, "range takes 1 to 3 arguments")
        return lo, self.check(hi, INT, env), step
