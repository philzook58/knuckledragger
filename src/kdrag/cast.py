"""
Contextual conversion of Python values and z3 expressions to an expected sort.

``cast(s, e)`` checks ``e`` against the sort ``s``; ``synth(e)`` infers a sort for ``e``.
Python literals (numbers, lists, tuples, dicts, callables) are the introduction forms.
An ``ExprRef`` already has a sort, so checking it only inserts a coercion.
"""

from collections import UserDict
from functools import singledispatch
from typing import Callable, Optional
import kdrag.smt as smt
import kdrag as kd

type Coercion = Callable[[smt.ExprRef], smt.ExprRef]

# A UserDict, not a dict: Sphinx sorts dict keys to print them, and `<` on sorts is not a comparison.
cast_table: UserDict[tuple[smt.SortRef | type, smt.SortRef], Callable] = UserDict(
    {(smt.IntSort(), smt.RealSort()): smt.ToReal}
)
"""
Registered conversions keyed by ``(source, target)``.
A source sort is a coercion between sorts, lifted through arrays, sequences and anonymous tuples by `coercion`.
A source Python type converts Python values of that type.
The table is not closed under composition: register each path that should be implicit.

:meta hide-value:
"""


def _is_anonymous(s: smt.SortRef) -> bool:
    return kd.is_tuple_sort(s) or kd.is_astruct_sort(s)


def _fields(s: smt.DatatypeSortRef) -> list[smt.FuncDeclRef]:
    return [s.accessor(0, i) for i in range(s.constructor(0).arity())]


def _coercions(pairs) -> Optional[list[Coercion]]:
    cs = []
    for s, t in pairs:
        c = coercion(s, t)
        if c is None:
            return None
        cs.append(c)
    return cs


def coercion(src: smt.SortRef, dst: smt.SortRef) -> Optional[Coercion]:
    """
    A coercion from `src` to `dst`, or None if there is none.

    Arrays coerce contravariantly in their domains and covariantly in their range.
    Sequences and anonymous tuples coerce covariantly.

    >>> coercion(smt.IntSort(), smt.RealSort())(smt.Int("n"))
    ToReal(n)
    >>> a = smt.Array("a", smt.IntSort(), smt.IntSort())
    >>> coercion(a.sort(), smt.ArraySort(smt.IntSort(), smt.RealSort()))(a)
    Lambda(x!..., ToReal(a[x!...]))
    >>> coercion(smt.RealSort(), smt.IntSort()) is None
    True
    """
    if src == dst:
        return lambda e: e
    c = cast_table.get((src, dst))
    if c is not None:
        return c
    if isinstance(src, smt.ArraySortRef) and isinstance(dst, smt.ArraySortRef):
        doms, doms1 = smt.domains(src), smt.domains(dst)
        if len(doms) != len(doms1):
            return None
        cs = _coercions([*zip(doms1, doms), (src.range(), dst.range())])
        if cs is None:
            return None
        *cdoms, cran = cs

        def lift_array(e):
            vs = [smt.FreshConst(d, prefix="x") for d in doms1]
            args = [c(v) for c, v in zip(cdoms, vs)]
            return smt.Lambda(vs, cran(smt.Select(e, *args)))

        return lift_array
    if isinstance(src, smt.SeqSortRef) and isinstance(dst, smt.SeqSortRef):
        c = coercion(src.basis(), dst.basis())
        if c is None:
            return None

        def lift_seq(e):
            x = smt.FreshConst(src.basis(), prefix="x")
            return smt.SeqMap(smt.Lambda(x, c(x)), e)

        return lift_seq
    if (
        isinstance(src, smt.DatatypeSortRef)
        and isinstance(dst, smt.DatatypeSortRef)
        and _is_anonymous(src)
        and _is_anonymous(dst)
    ):
        fields, fields1 = _fields(src), _fields(dst)
        if [f.name() for f in fields] != [f.name() for f in fields1]:
            return None
        cs1 = _coercions((f.range(), f1.range()) for f, f1 in zip(fields, fields1))
        if cs1 is None:
            return None
        return lambda e: dst.constructor(0)(*[c(f(e)) for c, f in zip(cs1, fields)])
    return None


def join(s: smt.SortRef, t: smt.SortRef) -> Optional[smt.SortRef]:
    """
    Whichever of `s` and `t` the other coerces to, or None.
    This does not search for a common supersort of two incomparable sorts.

    >>> join(smt.IntSort(), smt.RealSort())
    Real
    >>> join(smt.IntSort(), smt.BoolSort()) is None
    True
    """
    if coercion(s, t) is not None:
        return t
    if coercion(t, s) is not None:
        return s
    return None


def subsort(s: smt.SortRef, t: smt.SortRef) -> bool:
    """Whether `s` coerces to `t`."""
    return coercion(s, t) is not None


def _broadcast(s: smt.ArraySortRef, v: smt.ExprRef) -> smt.ExprRef:
    doms = smt.domains(s)
    if len(doms) == 1:
        return smt.K(doms[0], v)
    return smt.Lambda([smt.FreshConst(d, prefix="x") for d in doms], v)


def cast(s: smt.SortRef, e: object) -> smt.ExprRef:
    """
    Check `e` against the sort `s`, converting Python values and inserting coercions.

    >>> cast(smt.RealSort(), smt.Int("n"))
    ToReal(n)
    >>> cast(smt.ArraySort(smt.IntSort(), smt.RealSort()), 0)
    K(Int, 0)
    >>> cast(smt.ArraySort(smt.IntSort(), smt.IntSort()), lambda i: i + 1)
    Lambda(x!..., x!... + 1)
    >>> cast(smt.SeqSort(smt.RealSort()), [1, 2.5])
    Concat(Unit(1), Unit(5/2))
    >>> cast(kd.TupleSort(smt.IntSort(), smt.RealSort()), (1, 2))
    Tuple_Int_Real(1, 2)
    >>> cast(smt.IntSort(), smt.Real("r"))
    Traceback (most recent call last):
    ...
    TypeError: No coercion from Real to Int for r
    """
    if isinstance(e, smt.ExprRef):
        c = coercion(e.sort(), s)
        if c is None:
            raise TypeError(f"No coercion from {e.sort()} to {s} for {e}")
        return c(e)
    c = cast_table.get((type(e), s))
    if c is not None:
        return c(e)
    if isinstance(s, smt.ArraySortRef):
        # Python functions and sets check against arrays; other values broadcast.
        if isinstance(e, (set, frozenset)) and isinstance(s.range(), smt.BoolSortRef):
            acc = smt.EmptySet(s.domain())
            for x in e:
                acc = smt.SetAdd(acc, cast(s.domain(), x))
            return acc
        if callable(e):
            vs = [smt.FreshConst(d, prefix="x") for d in smt.domains(s)]
            return smt.Lambda(vs, cast(s.range(), e(*vs)))
        return _broadcast(s, cast(s.range(), e))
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


def zero(s: smt.SortRef) -> smt.ExprRef:
    """
    The zero of a sort: False, 0, the empty sequence,
    pointwise for arrays and fieldwise for single constructor datatypes.

    >>> zero(smt.ArraySort(smt.BitVecSort(32), smt.BitVecSort(8)))
    K(BitVec(32), 0)
    >>> zero(kd.TupleSort(smt.BoolSort(), smt.RealSort()))
    Tuple_Bool_Real(False, 0)
    """
    if isinstance(s, smt.BoolSortRef):
        return s.cast(False)
    if isinstance(s, smt.ArraySortRef):
        return _broadcast(s, zero(s.range()))
    if isinstance(s, smt.SeqSortRef):
        return smt.Empty(s)
    if isinstance(s, smt.DatatypeSortRef) and s.num_constructors() == 1:
        return s.constructor(0)(*[zero(f.range()) for f in _fields(s)])
    try:
        return s.cast(0)
    except smt.Z3Exception as error:
        raise TypeError(f"No zero for sort {s}") from error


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
    >>> synth([1, 2.5])
    Concat(Unit(1), Unit(5/2))
    >>> synth([[], [1]])
    Concat(Unit(Empty(Seq(Int))), Unit(Unit(1)))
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
    # The element sort is the join of the elements that synthesize.
    # All elements, including ones that only check (like `[]`), are then checked against it.
    sort = None
    for x in e:
        try:
            s = synth(x).sort()
        except (smt.Z3Exception, TypeError, ValueError):
            continue
        s1 = s if sort is None else join(sort, s)
        if s1 is None:
            raise TypeError(
                f"List elements of sorts {sort} and {s} have no common sort; use an explicit sequence cast"
            )
        sort = s1
    if sort is None:
        raise ValueError(
            "Cannot infer an empty list's element sort; use cast(SeqSort(...), [])"
        )
    return cast(smt.SeqSort(sort), e)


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
