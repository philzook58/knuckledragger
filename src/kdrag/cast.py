"""
Contextual conversion of Python values to an expected sort.

``cast(s, e)`` checks ``e`` against the sort ``s``; ``synth(e)`` infers a sort for ``e``.
Python literals (numbers, strings, lists, tuples, dicts, sets, callables) are converted.
An ``ExprRef`` already has a sort and is only converted by a registered entry or Int to Real.
"""

from collections import UserDict
from functools import singledispatch
from typing import Callable
import kdrag.smt as smt
import kdrag as kd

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

    >>> cast(smt.RealSort(), smt.Int("n"))
    ToReal(n)
    >>> cast(smt.ArraySort(smt.RealSort(), smt.RealSort()), 0)
    K(Real, 0)
    >>> cast(smt.ArraySort(smt.IntSort(), smt.IntSort()), lambda i: i + 1)
    Lambda(x!..., x!... + 1)
    >>> cast(smt.SeqSort(smt.RealSort()), [1, 2.5])
    Concat(Unit(1), Unit(5/2))
    >>> cast(kd.TupleSort(smt.IntSort(), smt.RealSort()), (1, 2))
    Tuple_Int_Real(1, 2)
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
    if isinstance(s, smt.ArraySortRef):
        doms = smt.domains(s)
        if isinstance(e, (set, frozenset)) and isinstance(s.range(), smt.BoolSortRef):
            acc = smt.EmptySet(s.domain())
            for x in e:
                acc = smt.SetAdd(acc, cast(s.domain(), x))
            return acc
        if callable(e):
            vs = [smt.FreshConst(d, prefix="x") for d in doms]
            return smt.Lambda(vs, cast(s.range(), e(*vs)))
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
    3/2
    >>> synth(True)
    True
    >>> synth("hello")
    "hello"
    >>> synth((1, 2))
    Tuple_Int_Int(1, 2)
    >>> synth({1, 2})
    Store(Store(K(Int, False), 1, True), 2, True)
    >>> synth([1,2,4,6])
    Concat(Unit(1), Concat(Unit(2), Concat(Unit(4), Unit(6))))
    >>> synth(1+2j)
    C(1, 2)
    """
    return smt._py2expr(e)


@synth.register
def _(e: smt.ExprRef) -> smt.ExprRef:
    return e


@synth.register
def _(e: int) -> smt.ExprRef:
    return smt.IntVal(e)


@synth.register
def _(e: float) -> smt.ExprRef:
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
