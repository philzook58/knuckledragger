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

A loop that contains a `return` also runs the code after it, so it returns what the function returns.

>>> IntList = smt.SeqSort(Int)
>>> @reflect(IntList, Int, Int)
... def find(xs, x):
...     i = 0
...     for y in xs:
...         if x == y:
...             return i
...         i += 1
...     return -1
>>> find.defn
|= ForAll([xs, x], find(xs, x) == find_loop0(x, 0, xs))

A reflected function runs the Python on Python values and builds a term from terms. It also runs in
WebAssembly, if `kdrag.contrib.wasm` supports its sorts, so the three can be compared. Only Int, Bool
and BitVec can be passed to `wasm`. `agrees` takes lists, tuples and reflected functions too.

>>> fact(5), fact(smt.Int("n") + 1), fact.wasm(5)
(120, fact(n + 1), 120)
>>> fact.agrees(5)
True

So `fact(5) == 120` is just `True`. For a statement to prove, use `fact.term`, which always builds a term.
It converts Python values to the sorts of the arguments. A reflected function counts as a Python value.
So does a list or tuple, even with terms in it: write `f.term([n], 1)`, since `f([n], 1)` runs the Python.

>>> kd.prove(fact.term(0) == 1, by=[fact.defn])
|= fact(0) == 1

Each expression is checked against the sort it is used at, if that is known. A variable has the sort of
its first value. That needs an annotation if it is `[]` or a lambda, or an int that should be a BitVec.
Annotations are Python types, like `list[int]` and `Callable[[int], bool]`. `Annotated` adds the sort when
the type does not settle it. For example `float` could be Real or Float64.

>>> from typing import Annotated
>>> BV8 = smt.BitVecSort(8)
>>> @reflect(BV8, BV8)
... def triple(x):
...     total: Annotated[int, BV8] = 0
...     for _ in range(3):
...         total += x
...     return total
>>> triple.wasm(100)
44

Annotations of the parameters and the result are ignored, since the decorator has their sorts.

>>> @reflect(IntList, smt.ArraySort(Int, Bool), IntList)
... def keep(xs, p):
...     out: list[int] = []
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

Values are immutable, so `xs += [x]` on a list is an error. A lambda can only use variables that are
assigned once, outside of loops. In Python it would see later changes to the others.

A `match` can also take datatypes apart, but only in the definition, since their constructors are not
Python classes. Such a function can't use `agrees`. Compare it with an expected value in WebAssembly.
There are no guards. A match may do nothing, unless it ends in `case _` or has a case for each constructor.
The constructors of a list are `[]` and `[x, *rest]`.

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
- `len`, `abs`, `min` and `max` of two arguments, and `range` in a `for`.

`x in (1, 2)` is `Or(x == 1, x == 2)`.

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

A generator yields messages of effects. `effect` makes an effect from a NamedTuple, whose fields are
the message, and the sort of the answer to it. The definition returns a datatype with a constructor for
each effect it yields, and `Ret` for the value it returns. A request holds the message and a frame:
which `yield` it came from, and the variables that are used after it. `resume[effect]` continues from a
frame with an answer. Python runs a generator the same way, so a loop that never ends needs no
recursion. A `yield` must be a statement, and not inside nested loops. As everywhere, a `while True`
needs a `return` after it, though it is not reached.

>>> @effect(Int)
... class Read(NamedTuple):
...     pass
>>> @effect(kd.Unit)
... class Write(NamedTuple):
...     x: int
>>> @reflect(kd.Unit)
... def echo():
...     while True:
...         x = yield Read()
...         yield Write(x + 1)
...     return ()
>>> echo.loops[0].defn
|= echo_loop0 == If(True, Read(echo_k0), Ret(tt))
>>> echo.resume[Read].defn
|= ForAll([k, x], echo_resume_Read(k, x) == Write(x + 1, echo_k1))
>>> echo.resume[Write].defn
|= ForAll([k, answer], echo_resume_Write(k, answer) == echo_loop0)

`run` runs the Python. Each message is answered by the handler of its effect. `agrees` runs it too,
and checks that the definition makes the same requests and returns the same value given the same
answers. A handler of an effect with answer sort `kd.Unit` returns `()` or `None`.

>>> @reflect(Int, Int)
... def echo_sum(n):
...     total = 0
...     for _ in range(n):
...         x = yield Read()
...         total += x
...     yield Write(total)
...     return total
>>> handlers = {Read: lambda m: 5, Write: lambda m: print("wrote", m.x)}
>>> echo_sum.run(2, handlers=handlers)
wrote 10
10
>>> echo_sum.agrees(2, handlers=handlers)
wrote 10
True

With `wasm=True`, `run` runs the definition instead. Its `WasmMachine` holds the current request, and
Python reads the message out, calls the handler and passes the answer back in. Messages, answers
and the value must be Bool, BitVec or Int, or `kd.Unit`.

>>> echo_sum.run(2, handlers=handlers, wasm=True)
wrote 10
10

As with `kd.define`, termination is not checked. Loops are always consistent, but a recursive function
that does not terminate, like `f(n) = f(n) + 1`, can be inconsistent.

After an `if` or `match` each variable is a conditional term. But if a branch contains a `return`,
`break` or `continue`, the statements after it are compiled once per branch that can reach them.
The conditional terms share their parts, but `wasm` repeats what both sides of one use, so there a dozen
`if`s that update the same variable are slow.
"""

import ast
import builtins
import collections
import functools
import inspect
import itertools
import operator
import textwrap
import types
import typing
from collections.abc import Callable
from typing import NamedTuple, TypeGuard

import kdrag as kd
import kdrag.smt as smt
from kdrag.cast import cast
from kdrag.reflect import sort_of_type

__all__ = ["Effect", "Reflected", "effect", "reflect", "store"]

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


class Effect:
    """
    An effect that a reflected generator can yield, made by `effect`. Calling it makes a message,
    an instance of the NamedTuple it was made from.
    """

    def __init__(self, cls: type, answer: smt.SortRef):
        names = getattr(cls, "_fields", None)
        if not issubclass(cls, tuple) or names is None:
            raise TypeError(f"an effect is made from a NamedTuple, not {cls}")
        hints = typing.get_type_hints(cls, include_extras=True)
        self.cls, self.name, self.answer = cls, cls.__name__, answer
        self.fields = [(x, _sort_of(hints[x])) for x in names]

    def __call__(self, *args):
        return self.cls(*args)

    def __repr__(self) -> str:
        return self.name


def effect(answer: smt.SortRef) -> Callable[[type], Effect]:
    """
    Make an effect from a NamedTuple, whose fields are its message, and `answer`, the sort of the answer.

    >>> @effect(smt.IntSort())
    ... class Read(NamedTuple):
    ...     pass
    >>> Read()
    Read()
    """
    return lambda cls: Effect(cls, answer)


class Reflected(smt.FuncDeclRef):
    """A defined function, together with the Python function it came from."""

    def __init__(
        self, f: Callable, decl: smt.FuncDeclRef, loops, loop_params, resume=None
    ):
        super().__init__(decl.ast, decl.ctx)  # type: ignore[ty:missing-attribute]
        functools.update_wrapper(self, f)
        self.decl, self.loops, self.loop_params = decl, loops, loop_params
        self.resume: dict[Effect, smt.FuncDeclRef] = resume or {}
        """For a generator, the function that continues after each effect."""
        self.effects = list(self.resume)
        """For a generator, constructor `i + 1` of the result is a request of `effects[i]`."""

    def __call__(self, *args):
        # A reflected function is also a Python function, so passing one does not ask for a term
        terms = [arg for arg in args if not isinstance(arg, Reflected)]
        if any(isinstance(arg, smt.AstRef) for arg in terms):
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
        """
        The definition as a `WasmFunction`. For a generator, a `WasmMachine` holding the current request:
        it reads `tag` (0 for `Ret`, `i + 1` for `effects[i]`), each field `{Effect}_{field}` and `value`,
        and the update named after an effect resumes with its answer.
        """
        from kdrag.contrib.wasm import WasmFunction, WasmMachine

        params = [smt.Const(f"x{i}", self.domain(i)) for i in range(self.arity())]
        if not self.effects:
            return WasmFunction(params, self.decl(*params))
        eff = self.range()
        assert isinstance(eff, smt.DatatypeSortRef)
        r = smt.Const("request", eff)
        tag = smt.IntVal(len(self.effects))
        for i in reversed(range(len(self.effects))):
            tag = smt.If(eff.recognizer(i)(r), i, tag)
        reads, updates = {"tag": tag}, {}
        # `kd.Unit` cannot cross the wasm boundary, and need not
        if not _is_unit(eff.accessor(0, 0).range()):
            reads["value"] = eff.accessor(0, 0)(r)
        for i, effect in enumerate(self.effects, 1):
            for j, (x, _) in enumerate(effect.fields):
                reads[f"{effect.name}_{x}"] = eff.accessor(i, j)(r)
            k = eff.accessor(i, len(effect.fields))(r)
            if _is_unit(effect.answer):
                updates[effect.name] = ([], self.resume[effect](k, kd.Unit.tt))
            else:
                answer = smt.Const("answer", effect.answer)
                updates[effect.name] = ([answer], self.resume[effect](k, answer))
        return WasmMachine(r, (params, self.decl(*params)), updates, reads)

    def run(self, *args, handlers: dict[Effect, Callable], wasm: bool = False):
        """
        Run the Python generator, or with `wasm` the definition in WebAssembly.
        Each message it yields is answered by the handler of its effect.
        """
        if not wasm:
            return self._run(args, handlers)[1]
        machine = self.wasm
        machine.init(*args)
        while i := machine.read("tag"):
            effect = self.effects[i - 1]
            msg = effect(
                *[machine.read(f"{effect.name}_{x}") for x, _ in effect.fields]
            )
            if effect not in handlers:
                raise TypeError(f"no handler for {msg!r}")
            answer = handlers[effect](msg)
            machine.update(effect.name, *([] if _is_unit(effect.answer) else [answer]))
        return () if "value" not in machine.reads else machine.read("value")

    def _run(self, args, handlers: dict[Effect, Callable]):
        """What the Python generator yields, the answers, and what it returns."""
        gen = self.__wrapped__(*args)  # type: ignore[ty:missing-attribute]
        if not inspect.isgenerator(gen):
            raise TypeError(f"{self} is not a generator")
        by_class = {e.cls: e for e in handlers}
        steps, answer = [], None
        while True:
            try:
                msg = gen.send(answer)  # at first `None`, which starts it
            except StopIteration as stop:
                return steps, stop.value
            if type(msg) not in by_class:
                raise TypeError(f"no handler for {msg!r}")
            effect = by_class[type(msg)]
            answer = handlers[effect](msg)
            steps.append((effect, msg, answer))

    def agrees(self, *args, handlers: dict[Effect, Callable] | None = None) -> bool:
        """
        Does the definition, run in WebAssembly, give what the Python gives?

        An argument that is a function must be reflected, so that Python can run it too.
        A generator is run with `handlers`, and the definition is given the same answers.
        """
        from kdrag.contrib.wasm import WasmFunction

        if inspect.isgeneratorfunction(self.__wrapped__) != (handlers is not None):  # type: ignore[ty:missing-attribute]
            raise TypeError("pass `handlers` exactly when the function is a generator")
        if handlers is None:
            value = _lower(self.__wrapped__(*args), self.range())  # type: ignore[ty:missing-attribute]
            return bool(WasmFunction([], smt.Eq(self.term(*args), value))())
        steps, value = self._run(args, handlers)
        # Follow the requests in the definition, checking each before going on
        eff, t, checks = self.range(), self.term(*args), []
        assert isinstance(eff, smt.DatatypeSortRef)
        for effect, msg, answer in steps:
            if effect not in self.resume:
                return False
            i = self.effects.index(effect) + 1
            fields = [eff.accessor(i, j)(t) for j in range(len(effect.fields) + 1)]
            pairs = zip(fields[:-1], msg, effect.fields, strict=True)
            same = [smt.Eq(x, _lower(v, s)) for x, v, (_, s) in pairs]
            checks.append((eff.recognizer(i)(t), smt.And(*same)))
            t = self.resume[effect](fields[-1], _lower(answer, effect.answer))
        # `Ret` is the first constructor
        done = smt.Eq(eff.accessor(0, 0)(t), _lower(value, eff.accessor(0, 0).range()))
        acc = smt.If(eff.recognizer(0)(t), done, False)
        for test, same in reversed(checks):
            # `If`, so that no field is read from another kind of request
            acc = smt.If(test, smt.And(same, acc), False)
        return bool(WasmFunction([], acc)())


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


def _is_unit(sort: smt.SortRef) -> bool:
    return sort.eq(kd.Unit)


def _lower(v: object, sort: smt.SortRef) -> smt.ExprRef:
    """A Python value as a term."""
    if isinstance(v, smt.ExprRef):
        return cast(sort, v)
    if (v is None or isinstance(v, tuple) and not v) and _is_unit(sort):
        return kd.Unit.tt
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


def _constructor(sort: smt.DatatypeSortRef, name: str) -> int:
    """The index of the constructor of `sort` called `name`."""
    names = [sort.constructor(i).name() for i in range(sort.num_constructors())]
    return names.index(name)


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


def _sort_of(t: object) -> smt.SortRef:
    """
    The sort of a type.

    >>> _sort_of(Callable[[int, typing.Annotated[int, smt.BitVecSort(8)]], list[bool]])
    Array(Int, BitVec(8), Seq(Bool))
    """
    if isinstance(t, smt.SortRef):
        raise TypeError("a sort is not a Python type; use `Annotated`")
    if t is float:
        raise TypeError("`float` could be Real or Float64; use `Annotated`")
    origin, args = typing.get_origin(t), typing.get_args(t)
    if origin is typing.Annotated:
        sorts = [arg for arg in args[1:] if isinstance(arg, smt.SortRef)]
        return sorts[0] if sorts else _sort_of(args[0])
    if origin is list:
        return smt.SeqSort(_sort_of(args[0]))
    if origin is tuple:
        return kd.TupleSort(*map(_sort_of, args))
    if origin is dict:
        return smt.ArraySort(*map(_sort_of, args))
    if origin is Callable and args[0] and args[0] is not ...:
        return smt.ArraySort(*map(_sort_of, [*args[0], args[1]]))
    return sort_of_type(t)  # type: ignore[ty:invalid-argument-type]


def _has_function(s: smt.SortRef) -> bool:
    """Is a value of this sort a function, or a list or tuple with one in it?"""
    if _is_seq(s):
        return _has_function(s.basis())
    if isinstance(s, smt.DatatypeSortRef) and kd.is_tuple_sort(s):
        mk = s.constructor(0)
        return any(_has_function(mk.domain(i)) for i in range(mk.arity()))
    return isinstance(s, smt.ArraySortRef)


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


def _stores(*nodes: ast.AST) -> list[str]:
    """The variables that some statements bind, once for each place that does."""
    out = []
    for n in (n for node in nodes for n in ast.walk(node)):
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
            out.append(n.id)
        elif isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name is not None:
            out.append(n.name)
    return out


def _stored(*nodes: ast.AST) -> set[str]:
    return set(_stores(*nodes))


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
        case ast.Expr(ast.Yield()) | ast.Assign(_, ast.Yield()):
            return True
        case ast.If(_, yes, no):
            return any(map(_may_exit, yes + no))
        case ast.Match(_, cases):
            return any(_may_exit(s) for case in cases for s in case.body)
        case _:  # a loop catches its own `break` and `continue`
            return _leaves(stmt)


def _leaves(stmt: ast.stmt) -> bool:
    """Does `stmt` contain a `return` or a `yield`, which leave the function?"""
    return any(isinstance(n, (ast.Return, ast.Yield)) for n in ast.walk(stmt))


class _Exits(NamedTuple):
    """What the enclosing loop does with the variables at `continue` and at `break`."""

    again: Callable[[Env], smt.ExprRef]
    leave: Callable[[Env], smt.ExprRef]


class _Unbound(Exception):
    """A parameter of a loop has no value on some way there."""


class _Frame(NamedTuple):
    """What a generator does after a `yield`: `body`, in terms of `answer` and the variables in `fields`."""

    name: str
    effect: Effect
    fields: list[tuple[str, smt.ExprRef]]
    answer: smt.ExprRef
    body: smt.ExprRef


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
        if hasattr(f, "__wrapped__"):
            # The source is that of the function inside
            raise self.error(fun, "`reflect` must be the innermost decorator")
        names = self.names(fun)
        if len(names) != len(domain):
            raise self.error(
                fun, f"{len(names)} parameters but {len(domain)} argument sorts"
            )
        self.params = {x: smt.FreshConst(s, x) for x, s in zip(names, domain)}
        self.domain, self.result = domain, result
        self.generator = inspect.isgeneratorfunction(f)
        # A generator returns requests. Until their sorts are known, they are placeholders
        self.eff: smt.DatatypeSortRef | None = None
        self.frame_sorts: dict[Effect, smt.DatatypeSortRef] = {}
        out = smt.DeclareSort(f"{fun.name}!eff") if self.generator else result
        self.decl = smt.Function(fun.name, *domain, out)
        code = f.__code__
        # Python treats a name bound anywhere in a function as local to all of it
        self.locals = {*code.co_varnames, *code.co_cellvars}
        # The function's own cell is still empty
        cells = zip(code.co_freevars, f.__closure__ or ())
        self.scope = f.__globals__ | {
            x: cell.cell_contents for x, cell in cells if x != fun.name
        }
        self.loops: dict[ast.stmt, _Loop] = {}
        self.defns: list[tuple[str, list[smt.ExprRef], smt.ExprRef]] = []
        self.frames: list[_Frame] = []
        self.frame_count = itertools.count()
        # The variables in scope somewhere, which a frame may hold, by the id of their declaration
        self.bound: dict[int, tuple[str, smt.ExprRef]] = {}
        # Variables that are not bound on every way to a loop, so it cannot take them
        self.unbound: collections.defaultdict[ast.stmt, set[str]]
        self.unbound = collections.defaultdict(set)
        # What a lambda cannot use, since it may change after the lambda is made
        count = collections.Counter([*names, *_stores(fun)])
        loops = [n for n in ast.walk(fun) if isinstance(n, (ast.For, ast.While))]
        self.changing = {x for x in count if count[x] > 1} | _stored(*loops)

    def define(self) -> Reflected:
        yields = set()
        for n in ast.walk(self.fun):
            match n:
                case ast.Expr(ast.Call(ast.Attribute(ast.Name(x), "append"), [y])):
                    new = f"{x} = {x} + [{ast.unparse(y)}]"
                    raise self.error(n, f"this changes `{x}`; use `{new}`")
                case ast.Expr(ast.Yield() as y) | ast.Assign([_], ast.Yield() as y):
                    yields.add(y)
                case ast.Expr(ast.YieldFrom()):
                    raise self.error(n, "`yield from` is not supported")
                case ast.Expr(value) if not isinstance(value, ast.Constant):
                    raise self.error(n, "the value of this is not used")
        for n in ast.walk(self.fun):
            if isinstance(n, (ast.Yield, ast.YieldFrom)) and n not in yields:
                raise self.error(
                    n, "use `yield` only as a statement, like `x = yield Read()`"
                )
        body = self.translate()
        if self.generator:
            # Again, now that the sorts of the requests are known
            self.declare_requests()
            body = self.translate()
        # Only now, so that an error above leaves no definitions behind
        for name, vs, defn in self.defns:
            kd.define(name, vs, defn)
        decl = kd.define(self.fun.name, *_bind(self.params, body))
        resume = {e: kd.define(*self.resume(e)) for e in self.frame_sorts}
        loops = self.loops.values()
        return Reflected(
            self.f,
            decl,
            [loop.decl for loop in loops],
            [loop.binders for loop in loops],
            resume,
        )

    def translate(self) -> smt.ExprRef:
        while True:
            self.loops, self.defns, self.frames, self.bound = {}, [], [], {}
            self.frame_count = itertools.count()
            self.bind_names(self.params)
            try:
                return self.block(self.fun.body, self.params, None)
            except _Unbound:  # start again without that parameter
                pass

    def bind_names(self, params: Env):
        for x, v in params.items():
            self.bound[v.decl().get_id()] = (x, v)

    def declare_requests(self):
        """The datatypes of the frames for each effect, and of the requests."""
        name = self.fun.name
        for effect in dict.fromkeys(frame.effect for frame in self.frames):
            frames = kd.Inductive(f"{name}_{effect}_k")
            for frame in self.frames:
                if frame.effect is effect:
                    fields = [(f"{frame.name}_{x}", v.sort()) for x, v in frame.fields]
                    frames.declare(frame.name, *fields)
            self.frame_sorts[effect] = frames.create()
        eff = kd.Inductive(f"{name}_eff")
        eff.declare("Ret", ("value", self.result))
        for effect, k in self.frame_sorts.items():
            msg = [(f"{effect}_{x}", s) for x, s in effect.fields]
            eff.declare(effect.name, *msg, (f"{effect}_k", k))
        self.eff = eff.create()
        self.decl = smt.Function(name, *self.domain, self.eff)

    def mk(self, name: str, *sorts: smt.SortRef) -> smt.FuncDeclRef:
        """A constructor of the requests, or a placeholder for it with these argument sorts."""
        if self.eff is None:
            return smt.Function(name, *sorts, self.decl.range())
        return self.eff.constructor(_constructor(self.eff, name))

    def request(self, stmt, e, target, rest: list[ast.stmt], env: Env, exits):
        """
        `yield E(fields)` and then `rest`. That is the request `E(fields, k)`, where the frame `k`
        holds the variables that `rest` uses, to continue with when there is an answer.
        """
        effect = self.value(e.func, env) if isinstance(e, ast.Call) else None
        if not isinstance(effect, Effect):
            raise self.error(stmt, "yield the message of an effect, like `Read()`")
        assert isinstance(e, ast.Call)
        if e.keywords or len(e.args) != len(effect.fields):
            n = len(effect.fields)
            raise self.error(e, f"give the {n} fields of `{effect}` in order")
        args = [self.check(x, s, env) for x, (_, s) in zip(e.args, effect.fields)]
        name = target.id if isinstance(target, ast.Name) else "answer"
        answer = smt.FreshConst(effect.answer, name)
        self.bind_names({name: answer})
        # Numbered in the order of the source, so before the frames in `rest`
        frame_name = f"{self.fun.name}_k{next(self.frame_count)}"
        inner = env if target is None else self.bind(target, answer, env)
        body = self.block(rest, inner, exits)
        used = {d.get_id() for d in kd.utils.decls(body)}
        fields, taken = [], set()
        for i, (x, v) in self.bound.items():
            if i in used and not v.eq(answer):
                while x in taken:
                    x += "_"
                taken.add(x)
                fields.append((x, v))
        self.frames.append(_Frame(frame_name, effect, fields, answer, body))
        if self.eff is None:
            k = smt.DeclareSort(f"{self.fun.name}!{effect}")
            frame = smt.Function(frame_name, *[v.sort() for _, v in fields], k)
        else:
            k = self.frame_sorts[effect]
            frame = k.constructor(_constructor(k, frame_name))
        mk = self.mk(effect.name, *[s for _, s in effect.fields], k)
        return mk(*args, frame(*[v for _, v in fields]))

    def resume(self, effect: Effect):
        """The definition of what follows a request of `effect`, by cases on its frame."""
        sort = self.frame_sorts[effect]
        frames = [frame for frame in self.frames if frame.effect is effect]
        k = smt.FreshConst(sort, "k")
        name = str(frames[0].answer.decl()).split("!")[0]
        answer = smt.FreshConst(effect.answer, name)
        acc = None
        for frame in reversed(frames):
            i = _constructor(sort, frame.name)
            fields = [sort.accessor(i, n)(k) for n in range(len(frame.fields))]
            pairs = [(frame.answer, answer), *zip([v for _, v in frame.fields], fields)]
            body = smt.substitute(frame.body, *pairs)
            acc = body if acc is None else smt.If(sort.recognizer(i)(k), body, acc)
        assert acc is not None
        params = {"k": k, name if name != "k" else "answer": answer}
        return (f"{self.fun.name}_resume_{effect}", *_bind(params, acc))

    def names(self, f: ast.FunctionDef | ast.Lambda) -> list[str]:
        """The parameters of a function."""
        args = f.args.args
        if ast.unparse(f.args) != ", ".join(map(ast.unparse, args)):
            raise self.error(f, "only plain positional parameters are supported")
        return [arg.arg for arg in args]

    def annotation(self, ann: ast.expr) -> smt.SortRef:
        """The sort that the annotation of a local variable gives it."""
        try:
            t = eval(ast.unparse(ann), self.scope)
        except NameError as err:
            # Since Python 3.14 a function does not capture names it only uses in annotations
            raise self.error(ann, f"{err}; define it at module level") from err
        try:
            return _sort_of(t)
        except TypeError as err:
            raise self.error(ann, str(err)) from err
        except NotImplementedError as err:
            raise self.error(ann, f"{err}; use `Annotated`") from err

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
            case ast.Lambda(_, body) if isinstance(sort, smt.ArraySortRef):
                names, domain = self.names(e), smt.domains(sort)
                if len(names) != len(domain):
                    raise self.error(e, f"expected {len(domain)} parameters")
                for x in sorted(_free(e) & self.changing):
                    raise self.error(
                        e,
                        f"this lambda uses `{x}`, which may change after it; "
                        "use a variable that is assigned once, outside of loops",
                    )
                vs = {x: smt.FreshConst(s, x) for x, s in zip(names, domain)}
                return smt.Lambda(*_bind(vs, self.check(body, sort.range(), env | vs)))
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

    def comparable(self, e, sort: smt.SortRef):
        """In Python two functions are equal only if they are the same object."""
        if _has_function(sort):
            raise self.error(e, "functions cannot be compared")

    def compare(self, e, left, op, right, env: Env) -> smt.BoolRef:
        match op:
            case ast.In() if isinstance(right, (ast.List, ast.Tuple)):
                if not right.elts:  # it is still evaluated
                    self.infer(left, env)
                pairs = [self.both(left, x, env) for x in right.elts]
                for x, _ in pairs:
                    self.comparable(e, x.sort())
                return smt.Or(*[smt.Eq(x, y) for x, y in pairs])
            case ast.In():
                xs = self.infer(right, env)
                sort = xs.sort()
                if _is_seq(sort):
                    self.comparable(e, sort)
                    x = self.check(left, sort.basis(), env)
                    return smt.Contains(xs, smt.Unit(x))
                if isinstance(sort, smt.ArraySortRef) and sort.range().eq(BOOL):
                    return smt.Select(xs, self.check(left, sort.domain(), env))
                raise self.error(e, f"`in` is not supported on {sort}")
            case ast.NotIn():
                return smt.Not(self.compare(e, left, ast.In(), right, env))
            case _ if type(op) in _OPS:
                x, y = self.both(left, right, env)
                self.comparable(e, x.sort())
                return _OPS[type(op)](x, y)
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
        elif f is len and len(args) == 1:
            return smt.Length(self.infer(args[0], env))
        elif f is abs and len(args) == 1:
            x = self.infer(args[0], env)
            return smt.If(x >= 0, x, -x)
        elif (f is min or f is max) and len(args) == 2:
            x, y = self.both(*args, env)
            return smt.If(x <= y if f is min else x >= y, x, y)
        else:
            name = ast.unparse(e.func)
            if any(f is g for g in (store, len, abs, min, max)):
                raise self.error(e, f"unsupported arguments of `{name}`")
            raise self.error(e, f"`{name}` is not a reflected or defined function")
        if len(args) != len(domain):
            raise self.error(e, f"expected {len(domain)} arguments, got {len(args)}")
        f = f.decl if isinstance(f, Reflected) else f
        return f(*[self.check(x, s, env) for x, s in zip(args, domain)])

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
            case ast.Name(x), _ if x in env and x != "_":
                return self.check(value, env[x].sort(), env)
            case ast.Tuple(xs), ast.Tuple(es) if 0 < len(xs) == len(es):
                return kd.tuple_(*[self.assigned(x, e, env) for x, e in zip(xs, es)])
            case _:
                return self.infer(value, env)

    def bind(self, target: ast.expr, t: smt.ExprRef, env: Env) -> Env:
        match target:
            case ast.Name(x):
                if x in env and x != "_":  # `_` is often reused at another sort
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
                    t = self.check(value, self.result, env)
                    return self.mk("Ret", self.result)(t) if self.generator else t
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
                case ast.While(orelse=[]) | ast.For(orelse=[]) if _leaves(stmt):
                    if exits is not None:
                        raise self.error(
                            stmt, "return or yield inside nested loops is not supported"
                        )
                    return self.loop(stmt, env, rest)["return"]
                case ast.Expr(ast.Yield(value)):
                    return self.request(stmt, value, None, rest, env, exits)
                case ast.Assign([target], ast.Yield(value)):
                    return self.request(stmt, value, target, rest, env, exits)
                case _:
                    env = self.step(stmt, env)
        if exits is None:
            raise self.no_return(stmts[-1] if stmts else self.fun)
        return exits.again(env)

    def no_return(self, node) -> SyntaxError:
        """The function may end after `node`."""
        msg = "the function may reach its end after this without a return"
        if isinstance(node, ast.While) and ast.unparse(node.test) == "True":
            msg += (
                "; a `while True` loop needs one after it too, though it is not reached"
            )
        return self.error(node, msg)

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
                return env | {x: self.check(value, self.annotation(ann), env)}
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
        arms, tests = [], []
        for case in cases:
            if case.guard is not None:
                raise self.error(
                    case.guard, "guards are not supported; use an `if` in the case"
                )
            conds, binds = self.pattern(case.pattern, x, env)
            arms.append((smt.And(*conds), case.body, env | binds))
            tests.append(conds)
        # The tests that together always hold
        sort, every = x.sort(), []
        if isinstance(sort, smt.DatatypeSortRef):
            every = [sort.recognizer(i)(x) for i in range(sort.num_constructors())]
        elif _is_seq(sort):
            every = [smt.Length(x) == 0, smt.Length(x) >= 1]
        alone = [conds[0] for conds in tests if len(conds) == 1]
        covered = every and all(any(c.eq(d) for d in alone) for c in every)
        if [] not in tests and not covered:
            arms.append((smt.BoolVal(True), [], env))  # go on after the match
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
                value = self.check(v, sort, env)
                self.comparable(p, sort)
                conds = [smt.Eq(x, value)]
                if isinstance(sort, smt.DatatypeSortRef):
                    # `case Tree.Leaf` is `case Tree.Leaf()`
                    for i in range(sort.num_constructors()):
                        if (
                            value.decl().eq(sort.constructor(i))
                            and value.num_args() == 0
                        ):
                            conds = [sort.recognizer(i)(x)]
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

    def loop(
        self, stmt: ast.While | ast.For, env: Env, rest: list[ast.stmt] | None = None
    ) -> Env:
        """
        The variables after a loop. The loop is defined by

            loop(vs) == If(test(vs), loop(body(vs)), the variables in vs that body changes)

        A loop that may return or yield is given the `rest` of the function to run when it is done.
        Its only result is then what the function returns, under the name `return`.
        """
        # What each kind of loop adds to the variables, and its `test`,
        # the variables its body starts with, and what `again` changes.
        start: Env = {}
        targets: set[str] = set()
        match stmt:
            case ast.While(test, body):
                reads = [stmt]

                def head(vs):
                    return self.check(test, BOOL, vs), vs, {}

            case ast.For(ast.Name(i), ast.Call(f, args, []), body) if (
                self.value(f, env) is range
            ):
                lo, stop, step = self.range(stmt, args, env)
                # Not a Python name, so it cannot clash with one
                end = f"{i}!stop"
                start, targets, reads = {end: stop, i: lo}, {i}, body

                def head(vs):
                    test = vs[i] < vs[end] if step > 0 else vs[i] > vs[end]
                    return test, vs, {i: vs[i] + step}

            case ast.For(target, xs, body):
                items = self.infer(xs, env)
                if not _is_seq(items.sort()):
                    raise self.error(xs, f"cannot loop over {items.sort()}")
                left = f"{ast.unparse(target)}!rest"
                start, targets, reads = {left: items}, _stored(target), body

                def head(vs):
                    inner = self.bind(target, vs[left][0], vs)
                    return smt.Length(vs[left]) > 0, inner, {left: _drop(vs[left], 1)}

        changed = _stored(*body) - targets
        # An `if` that exits brings us here once per branch
        if stmt not in self.loops:
            used = _names(*reads, *(rest or [])) | _stored(*body, *(rest or []))
            skip = targets | self.unbound[stmt]
            params = {
                x: smt.FreshConst(t.sort(), x)
                for x, t in (env | start).items()
                if x in start or (x in used and x not in skip)
            }
            self.bind_names(params)
            if rest is None:
                state = [x for x in params if x in changed]
                sorts = [params[x].sort() for x in state]
            else:
                state, sorts = ["return"], [self.decl.range()]
            if not state:
                raise self.error(stmt, "the loop changes no variable bound before it")
            result = sorts[0] if len(sorts) == 1 else kd.TupleSort(*sorts)
            decl = smt.Function(
                f"{self.fun.name}_loop{len(self.loops)}",
                *[v.sort() for v in params.values()],
                result,
            )
            self.loops[stmt] = _Loop(decl, params, state, [])
            test_, inner, step_ = head(params)

            def leave(env1: Env) -> smt.ExprRef:
                if rest is not None:
                    # As below, what the loop binds itself may be unbound after it
                    names = [x for x in params if x in env and x not in targets]
                    ts = self.loop_args(stmt, names, params, env1)
                    if not rest:
                        raise self.no_return(stmt)
                    return self.block(rest, dict(zip(names, ts)), None)
                ts = self.loop_args(stmt, state, params, env1)
                return ts[0] if len(ts) == 1 else result(*ts)

            def again(env1: Env) -> smt.ExprRef:
                return decl(*self.loop_args(stmt, params, params, env1 | step_))

            body_ = self.block(body, inner, _Exits(again, leave))
            defn = smt.If(test_, body_, leave(params))
            vs, defn = _bind(params, defn)
            self.defns.append((decl.name(), vs, defn))
            self.loops[stmt].binders.extend(vs)
        decl, params, state, _ = self.loops[stmt]
        t = decl(*self.loop_args(stmt, params, params, env | start))
        if rest is not None:
            return {"return": t}
        after = dict(zip(state, [t] if len(state) == 1 else _fields(t)))
        # Whatever else the loop binds may be unbound after it
        gone = changed | targets
        return {
            x: after.get(x, v) for x, v in env.items() if x in after or x not in gone
        }

    def loop_args(self, stmt, names, params: Env, env: Env) -> list[smt.ExprRef]:
        for x in names:
            if x not in env:
                self.unbound[stmt].add(x)
                raise _Unbound
        return [self.coerce(stmt, env[x], params[x].sort(), name=x) for x in names]

    def range(self, stmt, args: list[ast.expr], env: Env):
        match args:
            case [hi]:
                lo, step = smt.IntVal(0), 1
            case [lo, hi]:
                lo, step = self.check(lo, INT, env), 1
            case [lo, hi, by]:
                lo, step = self.check(lo, INT, env), _numeral(self.infer(by, env))
                if not step or not _names(by).isdisjoint(self.locals):
                    raise self.error(by, "the step must be a nonzero literal")
            case _:
                raise self.error(stmt, "range takes 1 to 3 arguments")
        return lo, self.check(hi, INT, env), step
