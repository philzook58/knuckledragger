"""
Reflect a small immutable subset of Python into Knuckledragger definitions.

The annotations of the function give the sorts of its parameters and result.

>>> @reflect
... def fact(n: int) -> int:
...     return 1 if n <= 0 else n * fact(n - 1)
>>> fact.defn
|= ForAll(n, fact(n) == If(n <= 0, 1, n*fact(n - 1)))

A loop becomes a tail-recursive function of the variables it uses. It returns the variables it changes,
as a tuple if there are several. These functions are in `loops` and their parameters in `loop_params`.
The end of a `range` is a parameter too, since Python evaluates it once.

>>> @reflect
... def sum_to(n: int) -> int:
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

A loop with a `return` in it also runs the code after it, so it returns what the function returns.

>>> @reflect
... def find(xs: list[int], x: int) -> int:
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
its first value. That needs an annotation if it is `[]` or a lambda. Annotations are Python types, like
`list[int]` and `Callable[[int], bool]`. A z3 sort is not one.

The types in `kdrag.bv` are bitvectors. They wrap in Python too, so it agrees with the definition.

>>> from kdrag.bv import BV8, BV16
>>> @reflect
... def triple(x: BV8) -> BV8:
...     total = BV8(0)
...     for _ in range(3):
...         total += x
...     return total
>>> triple(BV8(100)), triple.wasm(100), triple.agrees(BV8(100))
(BV8(44), 44, True)

An int literal can be an operand next to a `BV8`, as in `x + 1` or `x == 1`. Anywhere else it would stay an int
in Python, which does not wrap, so write `BV8(1)`. `BV8(x)` is for what always fits, a literal or a narrower
bitvector, and `BV8.wrap(x)` is for any int or bitvector. `int(x)` and `x.unsigned()` are the two ways back.
WebAssembly has no bitvectors above 64 bits, and traps or refuses where an int needs more than 64, as for
`x.unsigned()` of a negative `BV64`.

>>> @reflect
... def high_byte(x: BV16) -> BV8:
...     return BV8.wrap(x.lshr(8))
>>> high_byte.defn
|= ForAll(x, high_byte(x) == Extract(7, 0, LShR(x, 8)))
>>> high_byte(BV16(0x1234)) == 0x12
True

>>> from collections.abc import Callable
>>> @reflect
... def keep(xs: list[int], p: Callable[[int], bool]) -> list[int]:
...     out: list[int] = []
...     for x in xs:
...         if p(x):
...             out = out + [x]
...     return out
>>> @reflect
... def above(xs: list[int], n: int) -> list[int]:
...     return keep(xs, lambda x: x > n)
>>> above.defn
|= ForAll([xs, n], above(xs, n) == keep(xs, Lambda(x, x > n)))
>>> above([3, 1, 2], 1), above.agrees([3, 1, 2], 1)
([3, 2], True)

A list comprehension becomes the `map` and `filter` of `kdrag.contrib.seq`, which has lemmas about them.
It has one `for`, over a list.

>>> from kdrag.contrib import seq
>>> @reflect
... def squares(xs: list[int]) -> list[int]:
...     return [x * x for x in xs if x > 0]
>>> squares.defn
|= ForAll(xs,
       squares(xs) ==
       seq.map(Lambda(x, x*x), seq.filter(Lambda(x, x > 0), xs)))
>>> squares.agrees([3, -1, 2])
True
>>> xs, ys = smt.Consts("xs ys", smt.sort_of(list[int]))
>>> thm = squares(xs + ys) == squares(xs) + squares(ys)
>>> kd.prove(thm, by=[squares.defn, seq.filter_append(smt.IntSort())])
|= squares(Concat(xs, ys)) == Concat(squares(xs), squares(ys))

`any` and `all` take a list of bools. With a generator Python would stop at the first element that settles
it, so that is an error, and `[...]` is needed.

>>> @reflect
... def all_above(xs: list[int], n: int) -> bool:
...     return all([x > n for x in xs])
>>> all_above.defn
|= ForAll([xs, n],
       all_above(xs, n) ==
       Not(Contains(seq.map(Lambda(x, x > n), xs), Unit(False))))

Values are immutable, so `xs += [x]` on a list is an error, which says what to write instead. A lambda
can only use variables that are assigned once, outside of loops and comprehensions. In Python it would
see later changes to the others.

A `match` may do nothing, unless it ends in `case _` or has a case without a guard for each
constructor. The constructors of a list are `[]` and `[x, *rest]`.

A named union of dataclasses is a datatype with them as its constructors. `smt.sort_of` gives the sort of a type.

>>> from dataclasses import dataclass
>>> @dataclass(frozen=True)
... class Num:
...     n: int
>>> @dataclass(frozen=True)
... class Add:
...     left: "Expr"
...     right: "Expr"
>>> type Expr = Num | Add
>>> @reflect
... def evaluate(e: Expr) -> int:
...     match e:
...         case Num(n):
...             return n
...         case Add(a, b):
...             return evaluate(a) + evaluate(b)
>>> e = Add(Num(1), Num(2))
>>> evaluate(e), evaluate.agrees(e)
(3, True)
>>> E = smt.sort_of(Expr)
>>> kd.prove(evaluate(E.Num(5)) == 5, by=[evaluate.defn])
|= evaluate(Num(5)) == 5

A dataclass that is not in a union is a struct. It can't be both. Only plain `@dataclass(frozen=True)` is
supported.

>>> @dataclass(frozen=True)
... class Pixel:
...     x: int
...     y: int
>>> @reflect
... def shift(p: Pixel, d: int) -> Pixel:
...     return Pixel(p.x + d, p.y)
>>> shift.defn
|= ForAll([p, d], shift(p, d) == Pixel(x(p) + d, y(p)))
>>> shift(Pixel(1, 2), 3)
Pixel(x=4, y=2)

`dataclasses.replace` changes some fields.

>>> from dataclasses import replace
>>> @reflect
... def flatten(p: Pixel) -> Pixel:
...     return replace(p, y=0)
>>> flatten.defn
|= ForAll(p, flatten(p) == Pixel(x(p), 0))
>>> flatten(Pixel(1, 2))
Pixel(x=1, y=0)

A dict is an array to options, so `k in d` is known. `d | {k: v}` is `d` with an entry added or changed.
Where Python raises a `KeyError`, `d[k]` is unspecified, and WebAssembly traps if it evaluates it.

>>> @reflect
... def count(xs: list[int], x: int) -> int:
...     counts: dict[int, int] = {}
...     for y in xs:
...         counts = counts | {y: counts.get(y, 0) + 1}
...     return counts[x] if x in counts else 0
>>> count.agrees([3, 1, 3], 3)
True
>>> @reflect
... def bump(d: dict[int, int], k: int) -> dict[int, int]:
...     return d | {k: d[k] + 1}
>>> bump.defn
|= ForAll([d, k], bump(d, k) == Store(d, k, Some(val(d[k]) + 1)))

Dicts can't be compared, iterated over or measured with `len`. So `agrees` needs a result without one.
Any array to options counts as a dict. If it is really a function, read it with `f(i)`.

`T | None` is `kd.OptionSort`. To use a variable as a `T`, test it with `x is None` or `x is not None`, also
within `not`, `and` and `or`. As for a type checker, it is a `T` where that shows it is not None. For other
expressions, like `p.next`, assign them to a variable first, or `match` on them, with `case None` first.

>>> @reflect
... def or_zero(n: int | None) -> int:
...     if n is None:
...         return 0
...     return n
>>> or_zero.defn
|= ForAll(n, or_zero(n) == If(is(None_, n), 0, val(n)))

>>> @reflect
... def next_or_zero(n: int | None) -> int:
...     match n:
...         case None:
...             return 0
...         case m:
...             return m + 1
>>> next_or_zero.defn
|= ForAll(n, next_or_zero(n) == If(is(None_, n), 0, val(n) + 1))
>>> next_or_zero(None), next_or_zero(3), next_or_zero.agrees(None), next_or_zero.agrees(3)
(0, 4, True, True)

For a dict `d` with values in `T`, `d.get(k)` is a `T | None`.

>>> @reflect
... def lookup(d: dict[int, int], k: int) -> int | None:
...     return d.get(k)
>>> lookup.defn
|= ForAll([d, k], lookup(d, k) == d[k])

Calls can be to reflected functions, `kd.define`d functions, dataclasses, variables that are functions,
and these intrinsics, which have a translation built in:

- `store(f, i, v)` is the function `f` changed to give `v` at `i`. In Python an array is a function, so
  read it with `f(i)`. `f[i]` also works in a definition, but not in Python.
- `dataclasses.replace(p, x=1)` is the struct `p` with some fields changed.
- `len`, `abs`, `min` and `max` of two arguments, and `range` in a `for`.
- `any` and `all` of a list.
- `int(x)`, `x.unsigned()`, `x.ult(y)` and `x.lshr(n)` of a bitvector, and `BV8(x)` and `BV8.wrap(x)` for
  each type like it.

`x in (1, 2)` is `Or(x == 1, x == 2)`.

Names are looked up once, when `reflect` runs, in the function's closure, its globals and then the
builtins. An intrinsic is recognized by the object found, so `import store as put` works and a `store`
of your own is not mistaken for it. Python looks names up again at each call, so rebinding a global
later changes what the Python does and not the definition.

>>> offset = 1
>>> @reflect
... def shift(n: int) -> int:
...     return n + offset
>>> offset = 100
>>> shift(0), shift.wasm(0), shift.agrees(0)
(100, 1, False)

Where the Python returns a value, the definition returns the same value. In particular `//` and `%`
round down and negative indices count from the end. Where the Python raises, the definition still has
some value. This holds for Int, Bool, BitVec, lists (Seq), tuples, datatypes and functions (arrays).

A `float` is a Float64, with literals, `+`, `-`, `*`, `/`, comparisons, `abs`, `min` and `max` as in
Python. There `==` is `fpEQ`, not z3's `==`, for which NaN equals itself and `0.0` is not `-0.0`. What
contains floats can't be compared. Ints are not converted, so write `x + 1.0`.

>>> @reflect
... def relu(x: float) -> float:
...     return x if x > 0.0 else 0.0
>>> relu(-0.5), relu.wasm(0.1), relu.agrees(float("nan"))
(0.0, 0.1, True)

A `str` is a String, with literals, `+`, `len` and comparisons, but it can't be indexed or looped over.
WebAssembly has no `<` for them.

>>> @reflect
... def arity(f: str) -> int:
...     return 2 if f == "mul" else 1 if f == "inv" else 0
>>> arity.defn
|= ForAll(f,
       arity(f) == If(f == "mul", 2, If(f == "inv", 1, 0)))
>>> arity("mul"), arity.agrees("mul")
(2, True)

A recursive function is checked by `kd.define`: its first argument must decrease in recursive calls,
unless they are all tail calls. Loops become tail calls, so whether they terminate is not checked.

After an `if` or `match` each variable is a conditional term. But if a branch contains a `return`,
`break` or `continue`, the statements after it are compiled once per branch that can reach them.
The conditional terms share their parts, but `wasm` repeats what both sides of one use, so there a dozen
`if`s that update the same variable are slow.
"""

import ast
import builtins
import collections
import dataclasses
import functools
import inspect
import operator
import textwrap
import types
import typing
from collections.abc import Callable
from typing import NamedTuple, TypeGuard

import kdrag as kd
import kdrag.smt as smt
from kdrag.bv import BV
from kdrag.cast import cast
from kdrag.contrib import seq
from kdrag.datatype import accessor_num
from kdrag.smt import _constructors, _option, sort_of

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

# What to write instead of an int literal `n` that does not fit next to a bitvector of width `w`
_WRAP = "`BV{w}.wrap({n})` wraps"
_COMPARE = (
    "compare the int, like `int(x) < {n}`"  # wrapping `n` would change the answer
)

_BV_METHODS = {"unsigned": smt.BV2Int, "ult": smt.ULT, "lshr": smt.LShR}

# What to write instead of a statement that changes `x`, which is a list, dict or array.
# The other names stand for any expression. The first match is used.
_INSTEAD = [
    ("list", "x.append(v)", "x = x + [v]"),
    ("list", "x.extend(v)", "x = x + v"),
    ("list", "x += v", "x = x + v"),
    ("list", "x.insert(0, v)", "x = [v] + x"),
    ("list", "x.pop()", "x = x[:-1]"),
    ("list", "x.pop(0)", "x = x[1:]"),
    ("list", "y = x.pop()", "y, x = x[-1], x[:-1]"),
    ("list", "y = x.pop(0)", "y, x = x[0], x[1:]"),
    ("list", "x.clear()", "x = []"),
    ("list", "x[0] = v", "x = [v] + x[1:]"),
    ("list", "x[-1] = v", "x = x[:-1] + [v]"),
    ("list", "x[i] = v", "x = x[:i] + [v] + x[i + 1:]"),  # if i >= 0
    ("dict", "x[k] = v", "x = x | {k: v}"),
    ("dict", "x.update(v)", "x = x | v"),
    ("dict", "x |= v", "x = x | v"),
    ("dict", "x.clear()", "x = {}"),
    ("array", "x[i] = v", "x = store(x, i, v)"),
]


class Reflected(smt.FuncDeclRef):
    """A defined function, together with the Python function it came from."""

    def __init__(self, f: Callable, decl: smt.FuncDeclRef, loops, loop_params):
        super().__init__(decl.ast, decl.ctx)  # type: ignore[ty:missing-attribute]
        functools.update_wrapper(self, f)
        self.decl, self.loops, self.loop_params = decl, loops, loop_params

    def __call__(self, *args):
        # A reflected function is also a Python function, so passing one does not ask for a term
        terms = [arg for arg in args if not isinstance(arg, Reflected)]
        if any(isinstance(arg, smt.AstRef) for arg in terms):
            return self.term(*args)
        self._check_bitvecs(args)
        # Always building a term here would do so in the middle of a recursive Python function
        return self.__wrapped__(*args)  # type: ignore[ty:missing-attribute]

    def _check_bitvecs(self, args):
        """Python would run with an int for a `BV8`, or the other way around, and wrap in different places."""
        for arg, width in zip(args, self._widths):
            if isinstance(arg, (int, BV)) and getattr(arg, "width", None) != width:
                expected = (
                    "an int" if width is None else f"a bitvector of width {width}"
                )
                raise TypeError(f"{self} expected {expected}, got {arg!r}")

    @functools.cached_property
    def _widths(self) -> list[int | None]:
        """The widths of the parameters that are bitvectors, or may be None instead."""
        sorts = [self.domain(i) for i in range(self.arity())]
        sorts = [s if (O := _option(s)) is None else O.val.range() for s in sorts]
        return [s.size() if isinstance(s, smt.BitVecSortRef) else None for s in sorts]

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

        self._check_bitvecs(args)
        value = _lower(self.__wrapped__(*args), self.range())  # type: ignore[ty:missing-attribute]
        return bool(WasmFunction([], smt.Eq(self.term(*args), value))())


def reflect(f: types.FunctionType) -> Reflected:
    """Define the function that a Python function computes. Its annotations give the sorts."""
    return _Reflector(f).define()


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
    if (O := _option(sort)) is not None and not (
        isinstance(v, smt.ExprRef) and v.sort().eq(O)
    ):
        return O.None_ if v is None else O.Some(_lower(v, O.val.range()))
    if isinstance(v, smt.ExprRef):
        return cast(sort, v)
    if type(v) in _constructors:
        mk = _constructors[type(v)]
        fields = [getattr(v, f.name) for f in dataclasses.fields(v)]  # type: ignore[ty:invalid-argument-type]
        return mk(*[_lower(x, mk.domain(i)) for i, x in enumerate(fields)])
    if isinstance(v, tuple) and _is_tuple(sort, len(v)):
        mk = sort.constructor(0)
        return mk(*[_lower(x, mk.domain(i)) for i, x in enumerate(v)])
    if isinstance(v, list) and _is_seq(sort):
        return _seq([_lower(x, sort.basis()) for x in v], sort)
    # Not a defaultdict, which has values at all keys
    if type(v) is dict and (sorts := _dict_sorts(sort)):
        K, V = sorts
        d = smt.K(K, V.None_)
        for k, x in v.items():
            d = smt.Store(d, _lower(k, K), V.Some(_lower(x, V.val.range())))
        return d
    if isinstance(sort, smt.ArraySortRef) and callable(v):
        # Running a Python function on a term would take one side of each `if`
        if not isinstance(v, Reflected):
            raise TypeError(f"Reflect {v} to use it as a term")
        xs = [smt.FreshConst(s) for s in smt.domains(sort)]
        return smt.Lambda(xs, v.decl(*xs))
    if isinstance(v, BV):
        if not sort_of(type(v)).eq(sort):
            raise TypeError(f"expected {sort}, got {v!r}")
        return smt.BitVecVal(int(v), sort)
    if isinstance(sort, smt.BitVecSortRef):
        if not isinstance(v, int):
            raise TypeError(f"{sort} requires an int, got {type(v).__name__}")
        return _bitvec(v, sort)
    if isinstance(v, str) and sort.eq(smt.StringSort()):
        return _string(v)
    return cast(sort, v)


def _bitvec(v: int, sort: smt.BitVecSortRef) -> smt.BitVecRef:
    """`BitVecVal` would wrap. The range is signed, since `<`, `>>`, `abs`, `min` and `max` are."""
    top = 1 << (sort.size() - 1)
    if not -top <= v < top:
        raise OverflowError(f"{v} does not fit in {sort}, from {-top} to {top - 1}")
    return smt.BitVecVal(v, sort)


def _to_bitvec(t: smt.ExprRef, sort: smt.BitVecSortRef) -> smt.ExprRef:
    """`BV8.wrap(t)` for an int or bitvector `t`, if `sort` is that of `BV8`. It keeps the signed value, modulo 2^8."""
    if (n := _numeral(t)) is not None:
        return smt.BitVecVal(n, sort)
    if smt.is_int(t):
        return smt.Int2BV(t, sort.size())
    assert isinstance(t, smt.BitVecRef)
    more = sort.size() - t.size()
    if more > 0:
        return smt.SignExt(more, t)
    return smt.Extract(sort.size() - 1, 0, t) if more < 0 else t


def _string(v: str) -> smt.ExprRef:
    """`StringVal` would read `\\u0041` in `v` as an escape, and mangle a character z3 does not have (#292)."""
    if any(ord(c) > 0x2FFFF for c in v):
        raise TypeError(f"z3 has no characters above U+2FFFF, as in {v!a}")
    return smt.StringVal(v.replace("\\", "\\u{5c}"))


def _seq(elts: list[smt.ExprRef], sort: smt.SeqSortRef) -> smt.ExprRef:
    if len(elts) < 2:
        return smt.Unit(elts[0]) if elts else smt.Empty(sort)
    # Balanced, since what traverses a term recursively fails on a deep one
    mid = len(elts) // 2
    return smt.Concat(_seq(elts[:mid], sort), _seq(elts[mid:], sort))


def _present(t: smt.ExprRef) -> smt.ExprRef:
    """`v` if `t` is `Some(v)`"""
    O = _option(t.sort())
    return t.arg(0) if O is not None and (smt.is_app(t) and t.decl().eq(O.Some)) else t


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


def _dict_sorts(s: smt.SortRef) -> tuple[smt.SortRef, smt.DatatypeSortRef] | None:
    """
    The sort of the keys and the `OptionSort` of the values, if `s` is the sort of a dict.
    A dict is an array to options, with `None_` at the keys it does not have.
    """
    if isinstance(s, smt.ArraySortRef) and len(smt.domains(s)) == 1:
        if (V := _option(s.range())) is not None:
            if _has_function(s.domain()) or _has_float(s.domain()):
                raise TypeError("functions and floats cannot be keys of a dict")
            return s.domain(), V
    return None


_PUSHED = ast.IfExp, ast.Tuple, ast.Dict, ast.Lambda, ast.ListComp
"""What `check` pushes a sort into, besides `_needs_sort`."""


def _needs_sort(e: ast.expr) -> bool:
    """Is this a list or None, which may not have a sort by itself?"""
    return isinstance(e, ast.List) or (isinstance(e, ast.Constant) and e.value is None)


def _has_function(s: smt.SortRef) -> bool:
    """Is a value of this sort a function, or a list, tuple or option with one in it?"""
    if _is_seq(s):
        return _has_function(s.basis())
    if isinstance(s, smt.DatatypeSortRef) and kd.is_tuple_sort(s):
        mk = s.constructor(0)
        return any(_has_function(mk.domain(i)) for i in range(mk.arity()))
    if (O := _option(s)) is not None:
        return _has_function(O.val.range())
    return isinstance(s, smt.ArraySortRef)


def _has_float(s: smt.SortRef, seen: tuple[smt.SortRef, ...] = ()) -> bool:
    """
    Is a value of this sort a float, or something with one in it?

    Two floats are compared with `fpEQ`, as in Python. But z3 compares what contains them with its own `==`,
    for which `0.0` is not `-0.0` and NaN equals itself. So `[0.0] == [-0.0]` would be false, and in Python
    it is true. This finds such comparisons, and keys of dicts, so that they are errors.
    """
    if isinstance(s, smt.SeqSortRef):
        parts = [s.basis()]
    elif isinstance(s, smt.ArraySortRef):
        parts = [*smt.domains(s), s.range()]
    elif isinstance(s, smt.DatatypeSortRef) and s not in seen:
        seen = (*seen, s)
        mks = [s.constructor(i) for i in range(s.num_constructors())]
        parts = [mk.domain(i) for mk in mks for i in range(mk.arity())]
    else:
        return isinstance(s, smt.FPSortRef)
    return any(_has_float(part, seen) for part in parts)


def _drop(s, n: int):
    return smt.SubSeq(s, n, smt.Length(s) - n)


def _fields(t: smt.ExprRef) -> list[smt.ExprRef]:
    """The components of a tuple or struct."""
    sort = t.sort()
    assert isinstance(sort, smt.DatatypeSortRef)
    mk = sort.constructor(0)
    if smt.is_app(t) and t.decl().eq(mk):
        return t.children()
    return [sort.accessor(0, i)(t) for i in range(mk.arity())]


def _accessors(sort: smt.SortRef) -> dict[str, smt.FuncDeclRef] | None:
    """How to read each field of a struct. None if the sort is not one."""
    if (
        not isinstance(sort, smt.DatatypeSortRef)
        or sort.num_constructors() != 1
        or kd.is_tuple_sort(sort)
    ):
        return None
    accessors = [sort.accessor(0, i) for i in range(sort.constructor(0).arity())]
    return {acc.name(): acc for acc in accessors}


def _stores(*nodes: ast.AST) -> list[str]:
    """
    The variables that some statements bind, once for each place that does.
    Those of a comprehension are its own.
    """
    out = []
    for n in nodes:
        if isinstance(n, ast.ListComp):
            continue
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
            out.append(n.id)
        elif isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name is not None:
            out.append(n.name)
        out += _stores(*ast.iter_child_nodes(n))
    return out


def _stored(*nodes: ast.AST) -> set[str]:
    return set(_stores(*nodes))


def _names(*nodes: ast.AST) -> set[str]:
    names = (n for node in nodes for n in ast.walk(node) if isinstance(n, ast.Name))
    return {n.id for n in names}


def _free(e: ast.AST) -> set[str]:
    """The names that `e` uses, except those that lambdas and comprehensions in it bind."""
    if isinstance(e, ast.Lambda):
        return _free(e.body) - {arg.arg for arg in e.args.args}
    if isinstance(e, ast.ListComp) and len(e.generators) == 1:
        [gen] = e.generators
        # The list is evaluated outside
        inside = set().union(*map(_free, [e.elt, *gen.ifs]))
        return _free(gen.iter) | (inside - _stored(gen.target))
    if isinstance(e, ast.Name):
        return {e.id}
    return set().union(*map(_free, ast.iter_child_nodes(e)))


def _unify(pattern: object, e: object, binds: dict[str, ast.expr]) -> bool:
    """Is `e` an instance of `pattern`? Sets `binds` to what the names in `pattern` stand for."""
    if isinstance(pattern, ast.Name):
        if not isinstance(e, ast.expr) or isinstance(e, ast.Slice):
            return False
        old = binds.setdefault(pattern.id, e)
        return ast.unparse(old) == ast.unparse(e)
    if isinstance(pattern, list) and isinstance(e, list):
        return len(pattern) == len(e) and all(
            _unify(p, x, binds) for p, x in zip(pattern, e)
        )
    if isinstance(pattern, ast.AST):
        return type(pattern) is type(e) and all(
            _unify(getattr(pattern, x), getattr(e, x), binds) for x in pattern._fields
        )
    return pattern == e


def _fill(template: str, binds: dict[str, ast.expr]) -> str:
    """`template` with expressions in place of its names, and parentheses where they need them."""

    class Fill(ast.NodeTransformer):
        def visit_Name(self, node):
            return binds.get(node.id, node)

    return ast.unparse(Fill().visit(ast.parse(template)))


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
        case _:  # a loop catches its own `break` and `continue`
            return _returns(stmt)


def _returns(stmt: ast.stmt) -> bool:
    return any(isinstance(n, ast.Return) for n in ast.walk(stmt))


class _Exits(NamedTuple):
    """What the enclosing loop does with the variables at `continue` and at `break`."""

    again: Callable[[Env], smt.ExprRef]
    leave: Callable[[Env], smt.ExprRef]


class _Unbound(Exception):
    """A parameter of a loop has no value on some way there."""


class _Loop(NamedTuple):
    decl: smt.FuncDeclRef
    params: Env
    state: list[str]
    binders: list[smt.ExprRef]


class _Reflector:
    def __init__(self, f: types.FunctionType):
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
        if inspect.isgeneratorfunction(f):  # even if the `yield` is unreachable
            raise self.error(fun, "generators are not supported")
        names = self.names(fun)
        hints = typing.get_type_hints(f, include_extras=True)
        for x in names:
            if x not in hints:
                raise self.error(fun, f"annotate `{x}` with its type")
        if fun.returns is None:
            raise self.error(fun, "annotate the result with its type")
        domain = [self.sort_of(arg, hints[arg.arg]) for arg in fun.args.args]
        result = self.sort_of(fun.returns, hints["return"])
        self.params = {x: smt.FreshConst(s, x) for x, s in zip(names, domain)}
        self.result = result
        self.decl = smt.Function(fun.name, *domain, result)
        code = f.__code__
        # Python treats a name bound anywhere in a function as local to all of it
        self.locals = {*code.co_varnames, *code.co_cellvars}
        # Since Python 3.12 that has the variables of comprehensions
        targets = [n.target for n in ast.walk(fun) if isinstance(n, ast.comprehension)]
        self.locals -= _stored(*targets) - {*names, *_stores(fun)}
        # The function's own cell is still empty
        cells = zip(code.co_freevars, f.__closure__ or ())
        self.scope = f.__globals__ | {
            x: cell.cell_contents for x, cell in cells if x != fun.name
        }
        self.loops: dict[ast.stmt, _Loop] = {}
        # The variables that were declared `T | None`, and are a `T` where that is known
        self.narrowed: set[str] = set()
        self.defns: list[tuple[str, list[smt.ExprRef], smt.ExprRef]] = []
        # Variables that are not bound on every way to a loop, so it cannot take them
        self.unbound: collections.defaultdict[ast.stmt, set[str]]
        self.unbound = collections.defaultdict(set)
        # What a lambda cannot use, since it may change after the lambda is made
        count = collections.Counter([*names, *_stores(fun)])
        loops = [n for n in ast.walk(fun) if isinstance(n, (ast.For, ast.While))]
        self.changing = {x for x in count if count[x] > 1} | _stored(*loops)

    def define(self) -> Reflected:
        while True:
            try:
                body = self.block(self.fun.body, self.params, None)
                break
            except _Unbound:  # start again without that parameter
                self.loops, self.defns = {}, []
        # Only now, so that an error above leaves no definitions behind
        for name, vs, defn in self.defns:
            kd.define(name, vs, defn)
        decl = kd.define(self.fun.name, *_bind(self.params, body))
        loops = self.loops.values()
        return Reflected(
            self.f,
            decl,
            [loop.decl for loop in loops],
            [loop.binders for loop in loops],
        )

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
        return self.sort_of(ann, t)

    def sort_of(self, node, t: typing.Any) -> smt.SortRef:
        """The sort of the type `t` that is written at `node`."""
        try:
            return sort_of(t)
        except TypeError as err:
            raise self.error(node, str(err)) from err
        except NotImplementedError as err:
            raise self.error(node, str(err)) from err

    def error(self, node, msg: str) -> SyntaxError:
        """An error that Python prints with the offending source line."""
        line = self.first + node.lineno - 1
        text = self.lines[node.lineno - 1]
        return SyntaxError(msg, (self.file, line, node.col_offset + 1, text))

    # Expressions: `check` pushes a sort in, `infer` reads one off.

    def check(self, e: ast.expr, sort: smt.SortRef, env: Env) -> smt.ExprRef:
        match e:
            case ast.IfExp(test, yes, no):
                t, env1, env2 = self.test(test, env)
                return smt.If(
                    t, self.check(yes, sort, env1), self.check(no, sort, env2)
                )
            case ast.Constant(None) if (O := _option(sort)) is not None:
                return O.None_
            case ast.List() | ast.Tuple() | ast.Dict() | ast.Lambda() if (
                O := _option(sort)
            ) is not None:
                return O.Some(self.check(e, O.val.range(), env))
            case ast.List(elts) if _is_seq(sort):
                return _seq([self.check(x, sort.basis(), env) for x in elts], sort)
            case ast.Tuple(elts) if _is_tuple(sort, len(elts)):
                mk = sort.constructor(0)
                sorts = [mk.domain(i) for i in range(len(elts))]
                return mk(*[self.check(x, s, env) for x, s in zip(elts, sorts)])
            case ast.Dict() if sorts := _dict_sorts(sort):
                K, V = sorts
                return self.updated(smt.K(K, V.None_), e, env)
            case ast.ListComp() if _is_seq(sort):
                return self.comprehension(e, env, sort.basis())
            case ast.Lambda(_, body) if isinstance(sort, smt.ArraySortRef):
                names, domain = self.names(e), smt.domains(sort)
                if len(names) != len(domain):
                    raise self.error(e, f"expected {len(domain)} parameters")
                for x in sorted(_free(e) & self.changing):
                    raise self.error(
                        e,
                        f"this lambda uses `{x}`, which may change after it; "
                        "use a variable that is assigned once, outside of loops and comprehensions",
                    )
                vs = {x: smt.FreshConst(s, x) for x, s in zip(names, domain)}
                return smt.Lambda(*_bind(vs, self.check(body, sort.range(), env | vs)))
            case _:
                return self.coerce(e, self.infer(e, env), sort)

    def coerce(self, node, t: smt.ExprRef, sort: smt.SortRef, name=None):
        """A `T` is also a `T | None`."""
        if t.sort().eq(sort):
            return t
        if (O := _option(sort)) is not None and _option(t.sort()) is None:
            return O.Some(self.coerce(node, t, O.val.range(), name))
        if _option(t.sort()) is not None:
            raise self.maybe_none(node, name)
        name = name or ast.unparse(node)
        msg = f"`{name}` has sort {t.sort()}, expected {sort}"
        if smt.is_int(t) and isinstance(sort, smt.BitVecSortRef):
            wrap = "" if _numeral(t) is not None else ".wrap"
            msg += f"; convert it, like `BV{sort.size()}{wrap}({name})`"
        raise self.error(node, msg)

    def operand(
        self, node, t: smt.ExprRef, sort: smt.SortRef, hint: str = _WRAP
    ) -> smt.ExprRef:
        """An int literal next to a bitvector is one too, since the operators of `BV` take ints."""
        n = _numeral(t)
        if n is None or not isinstance(sort, smt.BitVecSortRef):
            return t
        try:
            return _bitvec(n, sort)
        except OverflowError as err:
            hint = hint.format(w=sort.size(), n=n)
            raise self.error(node, f"{err}; {hint}") from err

    def test(self, e: ast.expr, env: Env) -> tuple[smt.ExprRef, Env, Env]:
        """A condition, and the variables where it holds and where it does not. There `x is None` is known."""
        match e:
            case ast.Compare(ast.Name(x), [ast.Is()], [ast.Constant(None)]) if (
                x in env and (O := _option(env[x].sort())) is not None
            ):
                self.narrowed.add(x)
                return O.is_None_(env[x]), env, env | {x: O.val(env[x])}
            case ast.Compare(x, [ast.IsNot()], none):
                e = ast.copy_location(ast.Compare(x, [ast.Is()], none), e)
                t, yes, no = self.test(e, env)
                return smt.Not(t), no, yes
            case ast.UnaryOp(ast.Not(), x):
                t, yes, no = self.test(x, env)
                return smt.Not(t), no, yes
            case ast.BoolOp(op, xs):
                ts, inner = [], env
                for x in xs:
                    t, yes, no = self.test(x, inner)
                    ts.append(t)
                    inner = yes if isinstance(op, ast.And) else no
                if isinstance(op, ast.And):
                    return smt.And(*ts), inner, env
                return smt.Or(*ts), env, inner
            case _:
                return self.check(e, BOOL, env), env, env

    def sort_in(self, x: str, env: Env) -> smt.SortRef:
        """The sort that `x` can be assigned at. Where `x` is known not to be None, it still can be None again."""
        sort = env[x].sort()
        if x in self.narrowed and _option(sort) is None:
            return kd.OptionSort(sort)
        return sort

    def operands(self, left: ast.expr, right: ast.expr, env: Env, hint: str):
        """The operands of an operator that `BV` has, at a common sort."""
        return self.both(left, right, env, env, hint=hint)

    def both(
        self, left: ast.expr, right: ast.expr, env: Env, env2: Env, *, hint: str = ""
    ):
        """Two expressions at a common sort. `right` uses `env2`. For operands, `hint` is not empty."""
        if _needs_sort(left) and not _needs_sort(right):
            y, x = self.both(right, left, env2, env, hint=hint)
            return x, y
        x = self.infer(left, env)
        if _needs_sort(right) or (isinstance(right, _PUSHED) and not smt.is_int(x)):
            return x, self.check(right, x.sort(), env2)
        y = self.infer(right, env2)
        if hint:
            x = self.operand(left, x, y.sort(), hint)
            y = self.operand(right, y, x.sort(), hint)
        return self.common(left, x, right, y)

    def common(self, node, t: smt.ExprRef, node1, u: smt.ExprRef, name=None):
        """`t` and `u` at a common sort, in either order."""
        if smt.is_int(t) or _option(u.sort()) is not None:
            t = self.coerce(node, t, u.sort(), name)
        return t, self.coerce(node1, u, t.sort(), name)

    def infer(self, e: ast.expr, env: Env) -> smt.ExprRef:
        try:
            return self._infer(e, env)
        except (smt.Z3Exception, TypeError, AttributeError, NotImplementedError) as err:
            for x in ast.iter_child_nodes(e):
                if isinstance(x, ast.expr) and not _needs_sort(x):
                    v = self.value(x, env)
                    if isinstance(v, smt.ExprRef) and _option(v.sort()) is not None:
                        raise self.maybe_none(x) from err
            raise self.error(e, f"{ast.unparse(e)}: {err}") from err

    def maybe_none(self, node, name: str | None = None) -> SyntaxError:
        x = name or ast.unparse(node)
        return self.error(node, f"`{x}` may be None; use `{x} is None` or `match`")

    def _infer(self, e: ast.expr, env: Env) -> smt.ExprRef:
        match e:
            case ast.Constant(v) if v is not None:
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
            case ast.UnaryOp(ast.Not()) | ast.BoolOp():
                return self.test(e, env)[0]
            case ast.BinOp(left, op, right):
                return self.binop(e, left, op, right, env)
            case ast.Compare(left, ops, rights):
                pairs = zip([left, *rights], ops, rights)
                ts = [self.compare(e, x, op, y, env) for x, op, y in pairs]
                return ts[0] if len(ts) == 1 else smt.And(*ts)
            case ast.IfExp(test, yes, no):
                t, env1, env2 = self.test(test, env)
                return smt.If(t, *self.both(yes, no, env1, env2))
            case ast.Tuple([]):
                return kd.Unit.tt
            case ast.Tuple(elts):
                return kd.tuple_(*[self.infer(x, env) for x in elts])
            case ast.List([x, *_]):
                return self.check(e, smt.SeqSort(self.infer(x, env).sort()), env)
            case ast.Dict([ast.expr() as k, *_], [v, *_]):
                V = kd.OptionSort(self.infer(v, env).sort())
                return self.check(e, smt.ArraySort(self.infer(k, env).sort(), V), env)
            case ast.ListComp():
                return self.comprehension(e, env)
            case ast.GeneratorExp():
                raise self.error(e, "a generator is not a list in Python; use `[...]`")
            case ast.Constant():
                msg = "cannot infer the sort of None; annotate the variable, "
                raise self.error(e, msg + "like `x: int | None = None`")
            case ast.List() | ast.Dict() | ast.Lambda():
                raise self.error(e, "cannot infer the sort here; annotate the variable")
            case ast.Call(ast.Attribute(base, "get"), args, []) if isinstance(
                d := self.value(base, env), smt.ExprRef
            ) and (sorts := _dict_sorts(d.sort())):
                if len(args) not in (1, 2):
                    raise self.error(e, "`get` takes a key and maybe a default")
                K, V = sorts
                T = V.val.range()
                x = smt.Select(d, self.check(args[0], K, env))
                default = args[1] if len(args) == 2 else ast.Constant(None)
                if ast.unparse(default) == "None" and _option(T) is None:
                    return x
                # If the values can be None themselves, `get` gives None for those too
                default = self.check(default, T, env)
                return smt.If(V.is_Some(x), V.val(x), default)
            case ast.Call(ast.Attribute(base, method), args, []) if (
                method in _BV_METHODS
                and isinstance(x := self.value(base, env), smt.BitVecRef)
            ):
                arity = 0 if method == "unsigned" else 1
                if len(args) != arity:
                    raise self.error(e, f"expected {arity} arguments, got {len(args)}")
                ys = [self.infer(y, env) for y in args]
                if method == "lshr":
                    ys = [self.operand(args[0], ys[0], x.sort())]
                ys = [self.coerce(y, t, x.sort()) for y, t in zip(args, ys)]
                return _BV_METHODS[method](x, *ys)
            case ast.Call(func, args, keywords):
                f = self.value(func, env)
                if f is dataclasses.replace and len(args) == 1:
                    return self.replace(e, self.infer(args[0], env), keywords, env)
                if keywords:
                    raise self.error(e, "keyword arguments are not supported")
                return self.call(e, f, args, env)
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
                v = self.value(base, env)
                if isinstance(v, smt.ExprRef) and _option(v.sort()) is not None:
                    raise self.maybe_none(base)
                if isinstance(v, smt.DatatypeRef) and v.sort().num_constructors() == 1:
                    # Not `getattr`, since z3 has its own attributes, like `v.arg`
                    try:
                        i = accessor_num(v.sort(), 0, attr)
                    except ValueError as err:
                        msg = f"{v.sort()} has no field `{attr}`"
                        raise self.error(e, msg) from err
                    return v.sort().accessor(0, i)(v)
                try:
                    return getattr(v, attr)
                except AttributeError as err:
                    raise self.error(e, str(err)) from err
            case _:
                return self.infer(e, env)

    def term(self, e: ast.expr, v: object) -> smt.ExprRef:
        if isinstance(v, smt.ExprRef):
            return v
        if isinstance(v, bool):
            return smt.BoolVal(v)
        if isinstance(v, BV):
            return smt.BitVecVal(int(v), sort_of(type(v)))
        if isinstance(v, int):
            return smt.IntVal(v)
        if isinstance(v, float):
            return smt.FPVal(v, smt.Float64())
        if isinstance(v, str):
            return _string(v)
        raise self.error(e, f"`{ast.unparse(e)}` is not a term")

    def binop(self, e, left, op, right, env: Env) -> smt.ExprRef:
        if isinstance(op, ast.Pow):
            n = _numeral(self.infer(right, env)) or 0
            if n <= 0:
                raise self.error(right, "the exponent must be a positive literal")
            return self.infer(left, env) ** n
        if isinstance(op, ast.BitOr) and isinstance(right, ast.Dict):
            return self.updated(self.infer(left, env), right, env)
        x, y = self.operands(left, right, env, _WRAP)
        if smt.is_int(x) and isinstance(op, ast.FloorDiv):
            return _floordiv(x, y)
        if smt.is_int(x) and isinstance(op, ast.Mod):
            return _mod(x, y)
        if isinstance(op, ast.Div):
            if smt.is_fp(x):
                return x / y
            raise self.error(e, "`/` is a float in Python; use `//`")
        if (
            type(op) not in _OPS
            or _dict_sorts(x.sort())
            or (smt.is_bool(x) and isinstance(op, (ast.Add, ast.Sub, ast.Mult)))
        ):
            raise self.error(e, f"unsupported operator on {x.sort()}")
        return _OPS[type(op)](x, y)

    def updated(self, d: smt.ExprRef, e: ast.Dict, env: Env) -> smt.ExprRef:
        """`d | e`"""
        if not (sorts := _dict_sorts(d.sort())):
            raise self.error(e, f"cannot add entries to {d.sort()}")
        K, V = sorts
        for k, v in zip(e.keys, e.values):
            if k is None:
                raise self.error(e, "`**` is not supported; use `d | {k: v}`")
            some = V.Some(self.check(v, V.val.range(), env))
            d = smt.Store(d, self.check(k, K, env), some)
        return d

    def comprehension(
        self, e: ast.ListComp, env: Env, sort: smt.SortRef | None = None
    ) -> smt.SeqRef:
        """
        `[y for x in xs if p]` is `map(lambda x: y, filter(lambda x: p, xs))`.
        `sort` is that of the elements, if it is known.
        """
        if len(e.generators) > 1:
            raise self.error(e, "only one `for` is supported in a comprehension")
        [gen] = e.generators
        xs = self.infer(gen.iter, env)
        if not isinstance(xs, smt.SeqRef) or not _is_seq(xs.sort()):
            raise self.error(gen.iter, f"cannot loop over {xs.sort()}")
        name = gen.target.id if isinstance(gen.target, ast.Name) else "x"
        x = smt.FreshConst(xs.sort().basis(), name)
        # Its variables are not those outside with the same names
        own = _stored(gen.target)
        env = {y: t for y, t in env.items() if y not in own}
        env = self.bind(gen.target, x, env)
        # A lambda in it would see their last values
        changing, self.changing = self.changing, self.changing | own
        try:
            tests = [self.check(test, BOOL, env) for test in gen.ifs]
            if sort is None:
                y = self.infer(e.elt, env)
            else:
                y = self.check(e.elt, sort, env)
        finally:
            self.changing = changing
        if tests:
            test = tests[0] if len(tests) == 1 else smt.And(*tests)
            xs = seq.filter(smt.Lambda(*_bind({name: x}, test)), xs)
        return xs if y.eq(x) else seq.map(smt.Lambda(*_bind({name: x}, y)), xs)

    def comparable(self, e, sort: smt.SortRef):
        """In Python two functions are equal only if they are the same object."""
        if _has_function(sort):
            raise self.error(e, "functions and dicts cannot be compared")
        if _has_float(sort):
            # z3 has one NaN, equal to itself, and tells 0.0 from -0.0
            raise self.error(e, "floats can only be compared directly, like `x == y`")

    def compare(self, e, left, op, right, env: Env) -> smt.BoolRef:
        match op:
            case ast.In() if isinstance(right, (ast.List, ast.Tuple)):
                if not right.elts:  # it is still evaluated
                    self.infer(left, env)
                pairs = [self.operands(left, x, env, _COMPARE) for x in right.elts]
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
                if sorts := _dict_sorts(sort):
                    K, V = sorts
                    return V.is_Some(smt.Select(xs, self.check(left, K, env)))
                if isinstance(sort, smt.ArraySortRef) and sort.range().eq(BOOL):
                    return smt.Select(xs, self.check(left, sort.domain(), env))
                raise self.error(e, f"`in` is not supported on {sort}")
            case ast.Is() if isinstance(right, ast.Constant) and right.value is None:
                x = self.infer(left, env)
                O = _option(x.sort())
                return smt.BoolVal(False) if O is None else O.is_None_(x)
            case ast.IsNot():
                return smt.Not(self.compare(e, left, ast.Is(), right, env))
            case ast.NotIn():
                return smt.Not(self.compare(e, left, ast.In(), right, env))
            case _ if type(op) in _OPS:
                x, y = self.operands(left, right, env, _COMPARE)
                if smt.is_fp(x) and isinstance(op, (ast.Eq, ast.NotEq)):
                    same = smt.fpEQ(x, y)
                    return same if isinstance(op, ast.Eq) else smt.Not(same)
                if not smt.is_fp(x):
                    self.comparable(e, x.sort())
                return _OPS[type(op)](x, y)
            case _:
                raise self.error(e, "unsupported comparison")

    def replace(self, e, t, keywords: list[ast.keyword], env: Env) -> smt.ExprRef:
        """`dataclasses.replace(t, ...)`"""
        accessors = _accessors(t.sort())
        if accessors is None:
            raise self.error(e, f"`replace` needs a struct, not {t.sort()}")
        fields = dict(zip(accessors, _fields(t)))
        for kw in keywords:
            if kw.arg is None or kw.arg not in fields:
                raise self.error(e, f"{t.sort()} has no field `{kw.arg}` to replace")
            fields[kw.arg] = self.check(kw.value, accessors[kw.arg].range(), env)
        return t.sort().constructor(0)(*fields.values())

    def call(self, e, f: object, args: list[ast.expr], env: Env) -> smt.ExprRef:
        if isinstance(f, types.MethodType) and f.__func__ is BV.wrap.__func__:
            if len(args) == 1:
                x = self.infer(args[0], env)
                return self.convert(e, f.__self__, x, wrap=True)  # type: ignore[ty:invalid-argument-type]
        if isinstance(f, type):
            if (f is int or issubclass(f, BV)) and len(args) == 1:
                return self.convert(e, f, self.infer(args[0], env))
            f = _constructors.get(f, f)
        if isinstance(f, smt.FuncDeclRef):
            domain = [f.domain(i) for i in range(f.arity())]
        elif isinstance(f, smt.ExprRef) and isinstance(f.sort(), smt.ArraySortRef):
            domain = smt.domains(f.sort())
        elif f is store and len(args) == 3:
            a = self.infer(args[0], env)
            if not isinstance(a.sort(), smt.ArraySortRef):
                raise self.error(e, f"cannot store in {a.sort()}")
            self.comparable(e, a.sort().domain())
            i = self.check(args[1], a.sort().domain(), env)
            return smt.Store(a, i, self.check(args[2], a.sort().range(), env))
        elif f is len and len(args) == 1:
            return smt.Length(self.infer(args[0], env))
        elif f is abs and len(args) == 1:
            x = self.infer(args[0], env)
            return smt.fpAbs(x) if smt.is_fp(x) else smt.If(x >= 0, x, -x)
        elif (f is min or f is max) and len(args) == 2:
            x, y = self.both(*args, env, env)
            if smt.is_fp(x):  # `x` if either is NaN, as in Python
                return smt.If(y < x if f is min else y > x, y, x)
            return smt.If(x <= y if f is min else x >= y, x, y)
        elif (f is any or f is all) and len(args) == 1:
            bs = self.check(args[0], smt.SeqSort(BOOL), env)
            assert isinstance(bs, smt.SeqRef)
            return seq.any(bs) if f is any else seq.all(bs)
        else:
            name = ast.unparse(e.func)
            known = store, dataclasses.replace, len, abs, min, max, any, all
            if any(f is g for g in known):
                raise self.error(e, f"unsupported arguments of `{name}`")
            raise self.error(e, f"`{name}` is not a reflected or defined function")
        if len(args) != len(domain):
            raise self.error(e, f"expected {len(domain)} arguments, got {len(args)}")
        f = f.decl if isinstance(f, Reflected) else f
        return f(*[self.check(x, s, env) for x, s in zip(args, domain)])

    def convert(self, e, f: type, x: smt.ExprRef, wrap=False) -> smt.ExprRef:
        """`int(x)` or `BV8(x)`, or `BV8.wrap(x)`"""
        if not smt.is_int(x) and not smt.is_bv(x):
            raise self.error(e, f"cannot convert {x.sort()} to an int or bitvector")
        if not issubclass(f, BV):
            return smt.BV2Int(x, is_signed=True) if smt.is_bv(x) else x
        sort = sort_of(f)
        if not wrap:
            x = self.operand(e, x, sort)
            if not isinstance(x, smt.BitVecRef) or x.size() > f.width:
                # Where Python raises, the definition would wrap
                name = f.__name__
                raise self.error(e, f"this may not fit in `{name}`; use `{name}.wrap`")
        return _to_bitvec(x, sort)  # type: ignore[ty:invalid-argument-type]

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
        if sorts := _dict_sorts(sort):
            K, V = sorts
            return V.val(smt.Select(xs, self.check(index, K, env)))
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

    def name_of(self, v: object) -> str | None:
        """A name for `v` in the function, if it has one."""
        names = (x for x, y in self.scope.items() if y is v and x not in self.locals)
        return next(names, None)

    def instead(self, stmt: ast.stmt, env: Env) -> str | None:
        """How to write a statement that changes a variable in place without doing so, if we know."""

        def kind(x: ast.expr) -> str | None:
            if not isinstance(x, ast.Name) or x.id not in env:
                return None
            sort = env[x.id].sort()
            if _is_seq(sort):
                return "list"
            if _dict_sorts(sort):
                return "dict"
            if isinstance(sort, smt.ArraySortRef) and len(smt.domains(sort)) == 1:
                return "array"
            return None

        match stmt:
            case ast.AugAssign(ast.Subscript(x, i) as target, op, value):
                read = ast.Call(x, [i], []) if kind(x) == "array" else target
                stmt = ast.Assign([target], ast.BinOp(read, op, value))
            case ast.AugAssign(ast.Attribute() as target, op, value):
                stmt = ast.Assign([target], ast.BinOp(target, op, value))
        match stmt:
            case ast.Assign([ast.Attribute(ast.Name(x), field)], value) if x in env:
                if field not in (_accessors(env[x].sort()) or ()):
                    return None
                name = self.name_of(dataclasses.replace)
                note = "" if name else " after `from dataclasses import replace`"
                new = f"{x} = {name or 'replace'}({x}, {field}={ast.unparse(value)})"
                return f"`{new}`{note}"
        for sort_kind, old, new in _INSTEAD:
            binds: dict[str, ast.expr] = {}
            if not _unify(ast.parse(old).body[0], stmt, binds):
                continue
            x = binds["x"]
            if not isinstance(x, ast.Name) or kind(x) != sort_kind:
                continue
            if new in ("x = x + v", "x = x | v"):
                # In Python `a += v` takes other things than `a + v` does, like tuples
                op = ast.Add() if sort_kind == "list" else ast.BitOr()
                e = ast.copy_location(ast.BinOp(x, op, binds["v"]), stmt)
                try:
                    self.infer(e, env)
                except SyntaxError:
                    hint = _fill(new, binds | {"v": ast.Constant(...)})
                    what = "list" if sort_kind == "list" else "dict literal"
                    return f"`{hint}` with a {what}"
            note = ""
            if sort_kind == "array":
                name = self.name_of(store)
                binds["store"] = ast.Name(name or "store")
                if name is None:
                    note = f" after `from {__name__} import store`"
            elif "i" in binds:
                match binds["i"]:
                    case ast.Constant() | ast.UnaryOp(ast.USub(), ast.Constant()):
                        pass  # not -1, which is matched before, so `x[i + 1:]` is right
                    case i:
                        note = f" if `{ast.unparse(i)} >= 0`"
            return f"`{_fill(new, binds)}`{note}"
        return None

    def assigned(self, target: ast.expr, value: ast.expr, env: Env) -> smt.ExprRef:
        """The value of an assignment, at the sort of its target if that is known."""
        match target, value:
            case ast.Name(x), _ if x in env and x != "_":
                return self.check(value, self.sort_in(x, env), env)
            case ast.Tuple(xs), ast.Tuple(es) if 0 < len(xs) == len(es):
                return kd.tuple_(*[self.assigned(x, e, env) for x, e in zip(xs, es)])
            case _:
                return self.infer(value, env)

    def bind(self, target: ast.expr, t: smt.ExprRef, env: Env) -> Env:
        match target:
            case ast.Name(x):
                if x in env and x != "_":  # `_` is often reused at another sort
                    t = _present(self.coerce(target, t, self.sort_in(x, env)))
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
                    t, env1, env2 = self.test(test, env)
                    return smt.If(
                        t,
                        self.block(yes + rest, env1, exits),
                        self.block(no + rest, env2, exits),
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
                case ast.While(orelse=[]) | ast.For(orelse=[]) if _returns(stmt):
                    if exits is not None:
                        msg = "return inside nested loops; set a variable and break"
                        raise self.error(stmt, msg)
                    return self.loop(stmt, env, rest)
                case _:
                    env = self.step(stmt, env)
        if exits is None:
            msg = "may reach its end without a return"
            if any(getattr(node, "guard", None) for node in ast.walk(self.fun)):
                msg += "; a case with a guard may not apply, so the others must cover all values"
            raise self.error(self.fun, msg)
        return exits.again(env)

    def run(self, stmts: list[ast.stmt], env: Env) -> Env:
        """The variables after `stmts`, which do not exit."""
        for stmt in stmts:
            env = self.step(stmt, env)
        return env

    def step(self, stmt: ast.stmt, env: Env) -> Env:
        """The variables after one statement that does not exit."""
        if new := self.instead(stmt, env):
            raise self.error(stmt, f"this changes a value in place; use {new}")
        match stmt:
            case ast.Pass() | ast.Expr(ast.Constant()):
                return env
            case ast.Expr():
                raise self.error(stmt, "the value of this is not used")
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
                cond, env1, env2 = self.test(test, env)
                return self.merge(stmt, cond, self.run(yes, env1), self.run(no, env2))
            case ast.Match(subject, cases):
                arms = self.arms(self.infer(subject, env), cases, env)
                envs = [self.run(body, inner) for _, body, inner in arms]
                acc = envs.pop()
                for (cond, _, _), env1 in reversed(list(zip(arms, envs))):
                    acc = self.merge(stmt, cond, env1, acc)
                return acc
            case ast.While(orelse=[]) | ast.For(orelse=[]):
                t = self.loop(stmt, env)
                state = self.loops[stmt].state
                after = dict(zip(state, [t] if len(state) == 1 else _fields(t)))
                # Whatever else the loop binds may be unbound after it
                gone = _stored(stmt) - after.keys()
                return {x: v for x, v in env.items() if x not in gone} | after
            case _:
                raise self.error(stmt, "unsupported statement")

    def merge(self, node, cond: smt.ExprRef, yes: Env, no: Env) -> Env:
        """The variables after a branch. One that only one side binds may be unbound."""
        env = {}
        for x in yes:
            if x in no:
                t, u = yes[x], no[x]
                if _option(t.sort()) is None or _option(u.sort()) is None:
                    t, u = _present(t), _present(u)
                t, u = self.common(node, t, node, u, name=x)
                env[x] = t if t.eq(u) else smt.If(cond, t, u)
        return env

    def arms(self, x: smt.ExprRef, cases: list[ast.match_case], env: Env):
        """When each case applies, its body, and the variables that starts with. The last arm is the default."""
        arms, tests = [], []
        for case in cases:
            conds, binds = self.pattern(case.pattern, x, env)
            inner = env | binds
            if case.guard is not None:
                if again := [x for x in binds if x in env]:
                    raise self.error(
                        case.pattern,
                        f"if the guard fails, `{again[0]}` has already changed; use a new name",
                    )
                cond, inner, _ = self.test(case.guard, inner)
                conds.append(cond)
            arms.append((smt.And(*conds), case.body, inner))
            tests.append(conds)
            O = _option(x.sort())
            is_none = isinstance(case.pattern, ast.MatchSingleton) and not case.guard
            if is_none and O is not None:
                x = O.val(x)  # the later cases know that it is not None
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
                value = self.operand(v, self.infer(v, env), sort, _COMPARE)
                value = self.coerce(v, value, sort)
                self.comparable(p, sort)
                conds = [smt.Eq(x, value)]
            case ast.MatchSingleton(bool(v)) if sort.eq(BOOL):
                conds = [x if v else smt.Not(x)]
            case ast.MatchSingleton(None) if (O := _option(sort)) is not None:
                conds = [O.is_None_(x)]
            case ast.MatchSingleton(None):  # a variable that is known not to be None
                conds = [smt.BoolVal(False)]
            case ast.MatchOr(ps) if not _stored(p):
                alts = [self.pattern(q, x, env)[0] for q in ps]
                conds = [smt.Or(*[smt.And(*alt) for alt in alts])]
            case ast.MatchClass(cls, ps, [], []) if isinstance(
                sort, smt.DatatypeSortRef
            ):
                mks = [sort.constructor(i) for i in range(sort.num_constructors())]
                c = self.value(cls, env)
                mk = _constructors.get(c) if isinstance(c, type) else None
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

    def loop(
        self, stmt: ast.While | ast.For, env: Env, rest: list[ast.stmt] | None = None
    ) -> smt.ExprRef:
        """
        The value of a loop. The loop is defined by

            loop(vs) == If(test(vs), loop(body(vs)), the variables in vs that body changes)

        If it may return, `rest` is the code after it. Then the loop ends with the value of that instead.
        """
        # What each kind of loop adds to the variables, and its `test`,
        # the variables its body starts with, and what `again` changes.
        start: Env = {}
        targets: set[str] = set()
        match stmt:
            case ast.While(test, body):
                reads = [stmt]

                def head(vs):
                    t, inner, _ = self.test(test, vs)
                    return t, inner, {}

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
            state = [x for x in params if x in changed]
            if rest is None and not state:
                # The body may have a better error, like for `out.append(x)`
                true = smt.BoolVal(True)
                self.block(
                    body, head(params)[1], _Exits(lambda _: true, lambda _: true)
                )
                raise self.error(stmt, "the loop changes no variable bound before it")
            sorts = [params[x].sort() for x in state]
            if rest is not None:
                result = self.result
            else:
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
                    left = {x: t for x, t in env1.items() if x not in targets}
                    return self.block(rest, left, None)
                ts = self.loop_args(stmt, state, params, env1)
                return ts[0] if len(ts) == 1 else kd.tuple_(*ts)

            def again(env1: Env) -> smt.ExprRef:
                return decl(*self.loop_args(stmt, params, params, env1 | step_))

            body_ = self.block(body, inner, _Exits(again, leave))
            forever = smt.is_true(test_)  # only `break` and `return` leave it
            defn = body_ if forever else smt.If(test_, body_, leave(params))
            if self.decl in kd.utils.decls(defn):
                msg = "a function cannot call itself in a loop, or after one that may return"
                raise self.error(stmt, msg)
            vs, defn = _bind(params, defn)
            self.defns.append((decl.name(), vs, defn))
            self.loops[stmt].binders.extend(vs)
        decl, params, _, _ = self.loops[stmt]
        return decl(*self.loop_args(stmt, params, params, env | start))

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
