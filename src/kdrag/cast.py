"""
Contextual conversion of Python values to an expected sort.

``cast(s, e)`` checks ``e`` against the sort ``s``; ``synth(e)`` infers a sort for ``e``.
Python literals (numbers, strings, lists, tuples, dicts, sets, dataclasses, callables) are converted.
An ``ExprRef`` already has a sort and is only converted by a registered entry or Int to Real.

The sort that ``synth`` infers is the one that `sort_of` in `kdrag.contrib.reflect2` gives the type.
"""

import dataclasses
import fractions
from collections import UserDict
from contextvars import ContextVar
from functools import singledispatch
from typing import Callable
import kdrag.smt as smt
import kdrag as kd

_running: ContextVar[bool] = ContextVar("running", default=False)
"""Is `cast` running a function on symbols?"""

_raw_bool = smt.ExprRef.__bool__


def _bool(self: smt.ExprRef) -> bool:
    """
    For z3 `x == y` is false unless both sides are the same term, so on symbols
    `1 if x == 0 else 2` would silently be 2. Other formulas already raise.
    """
    b = _raw_bool(self)
    if not b and _running.get() and smt.is_eq(self):
        raise TypeError(
            f"it is not known if `{self}` is true; build a term with `smt.If`, `smt.Or`, ..."
        )
    return b


smt.ExprRef.__bool__ = _bool  # type: ignore[ty:invalid-assignment]


def _run(f: Callable, *args: smt.ExprRef) -> object:
    token = _running.set(True)
    try:
        return f(*args)
    finally:
        _running.reset(token)


def _dataclass_constructor(e: object) -> smt.FuncDeclRef | None:
    """The constructor that the class of `e` stands for, if `sort_of` has made its sort."""
    if not dataclasses.is_dataclass(e):
        return None
    from kdrag.contrib.reflect2 import _constructors  # it is built on this module

    return _constructors.get(type(e))


def _construct(mk: smt.FuncDeclRef, args) -> smt.ExprRef:
    return mk(*[cast(mk.domain(i), x) for i, x in enumerate(args)])


# A UserDict, not a dict: Sphinx sorts dict keys to print them, and `<` on sorts is not a comparison.
cast_table: UserDict[tuple[smt.SortRef | type, smt.SortRef], Callable] = UserDict()
"""
Registered conversions keyed by ``(source, target)``.
The source is a sort, converting expressions of that sort, or a Python type, converting its values.

:meta hide-value:
"""


def _fields(s: smt.DatatypeSortRef) -> list[smt.FuncDeclRef]:
    return [s.accessor(0, i) for i in range(s.constructor(0).arity())]


def cast(s: smt.SortRef, e: object) -> smt.ExprRef:
    """
    Check `e` against the sort `s`, converting Python values.

    Functions become lambdas, sets become sets, and other values broadcast into arrays.
    Tuples and dicts build single constructor datatypes, positionally or by field name.
    A dict is also an array to options. A dataclass is a constructor of the sort `sort_of` made.

    >>> cast(smt.RealSort(), smt.Int("n"))
    ToReal(n)
    >>> cast(smt.ArraySort(smt.RealSort(), smt.RealSort()), 0)
    K(Real, 0)
    >>> cast(smt.ArraySort(smt.IntSort(), smt.IntSort()), lambda i: i + 1)
    Lambda(x!..., x!... + 1)
    >>> cast(smt.SeqSort(smt.RealSort()), [1, 2.5])
    Concat(Unit(1), Unit(5/2))
    >>> cast(kd.TupleSort(smt.IntSort(), smt.RealSort()), (1, 2))
    Tuple2_Int_Real(1, 2)
    >>> cast(smt.ArraySort(smt.IntSort(), kd.OptionSort(smt.IntSort())), {1: 2})
    Store(K(Int, None_), 1, Some(2))

    A function is run once, on symbols. So it must build a term, like one with `smt.If`,
    and can't branch on its arguments.

    >>> cast(smt.ArraySort(smt.IntSort(), smt.IntSort()), lambda i: 1 if i == 0 else 2)
    Traceback (most recent call last):
    ...
    TypeError: it is not known if `x!... == 0` is true; build a term with `smt.If`, `smt.Or`, ...

    >>> cast(smt.IntSort(), smt.Real("r"))
    Traceback (most recent call last):
    ...
    TypeError: Cannot cast r of sort Real to Int
    """
    if isinstance(e, smt.ExprRef):
        if e.sort() == s:
            return e
        c = cast_table.get((e.sort(), s))
        if c is not None:
            return c(e)
        if s == smt.RealSort() and e.sort() == smt.IntSort():
            return smt.ToReal(e)
        raise TypeError(f"Cannot cast {e} of sort {e.sort()} to {s}")
    c = cast_table.get((type(e), s))
    if c is not None:
        return c(e)
    mk = _dataclass_constructor(e)
    if mk is not None and mk.range() == s:
        return _construct(mk, [getattr(e, f.name) for f in dataclasses.fields(e)])  # type: ignore[ty:invalid-argument-type]
    if isinstance(s, smt.ArraySortRef):
        doms = smt.domains(s)
        # Not a defaultdict, which has values at all keys
        if type(e) is dict:
            from kdrag.contrib.reflect2 import _dict_sorts

            if sorts := _dict_sorts(s):
                key, option = sorts
                acc = smt.K(key, option.None_)
                for k, x in e.items():
                    x = option.Some(cast(option.val.range(), x))
                    acc = smt.Store(acc, cast(key, k), x)
                return acc
        if isinstance(e, (set, frozenset)) and isinstance(s.range(), smt.BoolSortRef):
            acc = smt.EmptySet(s.domain())
            for x in e:
                acc = smt.SetAdd(acc, cast(s.domain(), x))
            return acc
        if callable(e):
            vs = [smt.FreshConst(d, prefix="x") for d in doms]
            return smt.Lambda(vs, cast(s.range(), _run(e, *vs)))
        v = cast(s.range(), e)
        if len(doms) == 1:
            return smt.K(doms[0], v)
        return smt.Lambda([smt.FreshConst(d, prefix="x") for d in doms], v)
    if isinstance(s, smt.SeqSortRef) and isinstance(e, list):
        units = []
        for i, value in enumerate(e):
            try:
                units.append(smt.Unit(cast(s.basis(), value)))
            except (smt.Z3Exception, TypeError) as error:
                raise TypeError(
                    f"Sequence cast: list element {i} must have sort {s.basis()}"
                ) from error
        if not units:
            return smt.Empty(s)
        if len(units) == 1:
            return units[0]
        return smt.Concat(*units)
    if isinstance(s, smt.DatatypeSortRef) and s.num_constructors() == 1:
        fields = _fields(s)
        if isinstance(e, tuple):
            if len(e) != len(fields):
                raise TypeError(f"{s} has {len(fields)} fields, got {e!r}")
            return s.constructor(0)(*[cast(f.range(), v) for f, v in zip(fields, e)])
        if isinstance(e, dict):
            if set(e) != {f.name() for f in fields}:
                raise TypeError(
                    f"{s} has fields {[f.name() for f in fields]}, got {e!r}"
                )
            return s.constructor(0)(*[cast(f.range(), e[f.name()]) for f in fields])
    if isinstance(e, str) and isinstance(s, smt.SeqSortRef) and s.is_string():
        return smt.StringVal(e)
    try:
        # z3's own literal rules: int to Int/Real/BitVec/FP, float to Real, bool to Bool
        return s.cast(e)
    except smt.Z3Exception:
        pass
    try:
        e1 = synth(e)
    except (smt.Z3Exception, TypeError, ValueError) as error:
        raise TypeError(f"Cannot cast {e!r} to {s}") from error
    return cast(s, e1)


@singledispatch
def synth(e: object) -> smt.ExprRef:
    """
    Infer a sort for a Python value.

    >>> synth(1)
    1
    >>> synth(1.5)
    1.5
    >>> synth(True)
    True
    >>> synth("hello")
    "hello"
    >>> synth((1, 2))
    Tuple2_Int_Int(1, 2)
    >>> synth({1, 2})
    Store(Store(K(Int, False), 1, True), 2, True)
    >>> synth([1,2,4,6])
    Concat(Unit(1), Concat(Unit(2), Concat(Unit(4), Unit(6))))
    >>> synth(1+2j)
    C(1, 2)
    >>> synth({1: True}).sort()
    Array(Int, Option_Bool)
    """
    if dataclasses.is_dataclass(e) and not isinstance(e, type):
        mk = _dataclass_constructor(e)
        if mk is None:
            # Making a struct here would be wrong if it is in a union
            raise TypeError(
                f"call `sort_of` on `{type(e).__name__}` or its union first"
            )
        return cast(mk.range(), e)
    return smt._py2expr(e)


@synth.register
def _(e: smt.ExprRef) -> smt.ExprRef:
    return e


@synth.register
def _(e: int) -> smt.ExprRef:
    return smt.IntVal(e)


@synth.register
def _(e: float) -> smt.ExprRef:
    return smt.FPVal(e, smt.Float64())


@synth.register
def _(e: fractions.Fraction) -> smt.ExprRef:
    return smt.RealVal(e)


@synth.register
def _(e: bool) -> smt.ExprRef:
    return smt.BoolVal(e)


@synth.register
def _(e: str) -> smt.ExprRef:
    return smt.StringVal(e)


@synth.register
def _(e: tuple) -> smt.ExprRef:
    return kd.tuple_(*[synth(x) for x in e])


@synth.register
def _(e: list) -> smt.ExprRef:
    if not e:
        raise ValueError(
            "Cannot infer an empty list's element sort; use cast(SeqSort(...), [])"
        )
    elements = [synth(x) for x in e]
    element_sort = elements[0].sort()
    if any(x.sort() != element_sort for x in elements):
        raise TypeError(
            "Cannot infer one list element sort; use an explicit sequence cast"
        )
    return cast(smt.SeqSort(element_sort), elements)


@synth.register
def _(e: dict) -> smt.ExprRef:
    if not e:
        raise ValueError("Cannot infer the sort of an empty dict; use cast")
    # Lists check that their elements have one sort
    key, value = synth(list(e.keys())).sort(), synth(list(e.values())).sort()
    assert isinstance(key, smt.SeqSortRef) and isinstance(value, smt.SeqSortRef)
    return cast(smt.ArraySort(key.basis(), kd.OptionSort(value.basis())), e)


@synth.register
def _(e: complex) -> smt.ExprRef:
    return kd.Complex.C(e.real, e.imag)


@synth.register
def _(e: set) -> smt.ExprRef:
    if not e:
        raise ValueError("Can't infer z3 sort of empty set")
    xs = [synth(x) for x in e]
    acc = smt.EmptySet(xs[0].sort())
    for x in xs:
        acc = smt.SetAdd(acc, x)
    return acc


@synth.register
def _(e: frozenset) -> smt.ExprRef:
    return synth(set(e))


def cast_dt(dt: smt.DatatypeSortRef, e: smt.DatatypeRef) -> smt.DatatypeRef:
    """
    Simple field name based downcasting between two struct-like datatypes

    """
    dt1 = e.sort()
    assert dt1.num_constructors() == 1 and dt.num_constructors() == 1
    constr, constr1 = dt.constructor(0), dt1.constructor(0)
    assert constr.arity() <= constr1.arity()
    args = []
    for i in range(constr.arity()):
        acc = dt.accessor(0, i)
        args.append(getattr(e, acc.name()))  # TODO:  consider extra cast here
    return constr(*args)


def subsort(s: smt.SortRef, t: smt.SortRef) -> bool:
    return s.subsort(t)
