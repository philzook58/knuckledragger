"""
Datatypes from Python: a union of dataclasses with a name.

>>> from dataclasses import dataclass
>>> @dataclass(frozen=True)
... class Lit:
...     n: int
>>> @dataclass(frozen=True)
... class Plus:
...     left: "Exp"
...     right: "Exp"
>>> type Exp = Lit | Plus

This is plain Python. `sort_of` makes the datatype, the first time that it is asked for `Exp`. `reflect2.reflect`
asks for the types that it is given. Each dataclass is a constructor, and its fields are named `Class_field`.

>>> E = sort_of(Exp)
>>> E.Plus(E.Lit(1), E.Lit(2)).Plus_left
Plus_left(Plus(Lit(1), Lit(2)))
>>> sort_of(Exp) is E
True

A dataclass has no sort of its own, only the unions that it is in. A record is a union of one: `type P = Point`.
The only other union is `T | None`, which is `kd.OptionSort`. Python has one `None`, so an option of an option
is the same option. A name for another type is an abbreviation:

>>> type Env = dict[int, Exp]
>>> sort_of(Env), sort_of(Exp | None)
(Array(Int, Exp), Option_Exp)

`Annotated` gives the sort where the Python type does not determine it:

>>> sort_of(Annotated[int, smt.BitVecSort(8)])
BitVec(8)

A datatype can contain itself in a field, or in a list, dict or function in a field.
"""

import dataclasses
import types
import typing
from collections.abc import Callable
from typing import Annotated

import kdrag as kd
import kdrag.smt as smt
from kdrag.reflect import sort_of_type

__all__ = ["sort_of"]

_sorts: dict[typing.TypeAliasType, smt.SortRef] = {}
"""The sorts of type aliases."""
_classes: dict[smt.SortRef, list[type]] = {}
"""The dataclass of each constructor of a datatype."""
_inside: list[object] = []
"""The types whose sorts are being made, from the outside in."""


def sort_of(t: typing.Any) -> typing.Any:
    """
    The sort of a type.

    >>> sort_of(Callable[[int, Annotated[int, smt.BitVecSort(8)]], list[bool]])
    Array(Int, BitVec(8), Seq(Bool))
    """
    origin, args = typing.get_origin(t), typing.get_args(t)
    if isinstance(t, smt.SortRef):
        raise TypeError("a sort is not a Python type; use `Annotated`")
    if t is float:
        raise TypeError("`float` could be Real or Float64; use `Annotated`")
    if is_dataclass(t):
        name = t.__name__
        raise TypeError(f"`{name}` needs a named union, like `type T = {name} | ...`")
    if isinstance(t, typing.TypeAliasType):
        if t in _inside:
            if t is _inside[-1]:  # z3 replaces this by the datatype being declared
                return smt.DatatypeSort(t.__name__)
            raise NotImplementedError(
                f"`{t}` contains itself other than in a field, or a list, dict or function in a field"
            )
        if t not in _sorts:
            _sorts[t] = _alias(t)
        return _sorts[t]
    if origin is Annotated:
        sorts = [arg for arg in args[1:] if isinstance(arg, smt.SortRef)]
        return sorts[0] if sorts else sort_of(args[0])
    if origin is list:
        return smt.SeqSort(sort_of(args[0]))
    if origin is dict:
        return smt.ArraySort(*map(sort_of, args))
    if origin is Callable and args[0] and args[0] is not ...:
        return smt.ArraySort(*map(sort_of, [*args[0], args[1]]))
    if origin is tuple and ... not in args:
        return kd.TupleSort(*_parts(args, t))
    if _is_union(t):
        others = [arg for arg in args if arg is not types.NoneType]
        if len(others) != 1:
            raise NotImplementedError(
                f"`{t}` is neither `T | None` nor a named union of dataclasses"
            )
        (sort,) = _parts(others, t)
        return sort if option_of(sort) is not None else kd.OptionSort(sort)
    return sort_of_type(t)


def option_of(sort: smt.SortRef) -> smt.SortRef | None:
    """The sort `T` of an option `T | None`, or None if this is another sort."""
    if not isinstance(sort, smt.DatatypeSortRef) or sort.num_constructors() != 2:
        return None
    none, some = sort.constructor(0), sort.constructor(1)
    if (none.name(), none.arity(), some.name(), some.arity()) != (
        "None_",
        0,
        "Some",
        1,
    ):
        return None
    return some.domain(0)


def option(t: smt.ExprRef | None, sort: smt.SortRef) -> smt.ExprRef:
    """`t`, which may be None, as a value of an option sort."""
    assert isinstance(sort, smt.DatatypeSortRef)
    if t is None:
        return sort.constructor(0)()
    if smt.is_app(t) and t.decl().eq(
        sort.accessor(1, 0)
    ):  # `val(o)`, if `o` is not None
        return t.arg(0)
    return sort.constructor(1)(t)


def is_dataclass(t: object) -> typing.TypeGuard[type]:
    return isinstance(t, type) and dataclasses.is_dataclass(t)


def classes(sort: smt.SortRef) -> list[type]:
    """The dataclasses of a datatype's constructors, or [] if it does not come from dataclasses."""
    return _classes.get(sort, [])


def fields(cls: type) -> list[str]:
    return [f.name for f in dataclasses.fields(cls)]  # type: ignore[ty:invalid-argument-type]


def _is_plain(cls: type) -> bool:
    """
    Does Python make, match and compare values of `cls` like a constructor applied to all the fields in order?
    Not with options like `kw_only` or `compare=False`, nor with an `__eq__`, `__init__` or `__post_init__` of its own.
    """
    fs = dataclasses.fields(cls)  # type: ignore[ty:invalid-argument-type]
    # What `dataclass` generates for the same fields without any options
    plain = dataclasses.make_dataclass(
        cls.__name__,
        [
            (
                f.name,
                object,
                dataclasses.field(default=f.default, default_factory=f.default_factory),
            )
            for f in fs
        ],
        frozen=cls.__dataclass_params__.frozen,  # type: ignore[ty:missing-attribute]
    )

    def code(c: type, method: str):
        code = getattr(getattr(c, method), "__code__", None)
        return code and (code.co_code, code.co_names, code.co_consts)

    return getattr(cls, "__match_args__", None) == tuple(fields(cls)) and all(
        code(cls, m) == code(plain, m) for m in ("__init__", "__eq__")
    )


def _is_union(t: object) -> bool:
    return typing.get_origin(t) in (typing.Union, types.UnionType)


def _parts(ts: typing.Iterable[object], *owners: object) -> list[smt.SortRef]:
    """The sorts of `ts`, which are in `owners`."""
    _inside.extend(owners)
    try:
        return [sort_of(t) for t in ts]
    finally:
        del _inside[-len(owners) :]


def _alias(t: typing.TypeAliasType) -> smt.SortRef:
    if t.__type_params__:
        raise NotImplementedError(f"`{t}` is generic")
    v = t.__value__
    parts = list(typing.get_args(v)) if _is_union(v) else [v]
    if not any(map(is_dataclass, parts)):
        return _parts([v], t, v)[0]
    for cls in parts:
        if not is_dataclass(cls):
            raise TypeError(f"`{t}` has dataclasses, so it cannot also have `{cls}`")
        if not _is_plain(cls):
            raise TypeError(
                f"`{cls.__name__}` is not a plain dataclass, which takes, matches and compares all its fields in order"
            )
        if any(is_dataclass(c) and c is not cls and issubclass(cls, c) for c in parts):
            raise TypeError(f"`{cls.__name__}` inherits from another class in `{t}`")
    constructors = []
    for cls in parts:
        # Quoted types are looked up in the globals, where `t` may not be
        hints = typing.get_type_hints(cls, localns={t.__name__: t}, include_extras=True)
        # Not just the name of the field: z3py sets these on the sort, where `name` would hide `sort.name()`
        names = [f"{cls.__name__}_{x}" for x in fields(cls)]
        sorts = _parts([hints[x] for x in fields(cls)], t)
        constructors.append((cls.__name__, *zip(names, sorts)))
    T = kd.Inductive(t.__name__)
    for c in constructors:
        T.declare(*c)
    sort = T.create()
    _classes[sort] = parts
    return sort


def find(cls: type, sort: smt.SortRef | None) -> tuple[smt.DatatypeSortRef, int] | None:
    """The datatype and index of the constructor `cls`, in `sort`, or in the only sort that has it."""
    found = [s for s in (_classes if sort is None else [sort]) if cls in classes(s)]
    if len(found) != 1:
        return None
    assert isinstance(found[0], smt.DatatypeSortRef)
    return found[0], classes(found[0]).index(cls)


def build(
    cls: type,
    sort: smt.SortRef | None,
    field: Callable[[int, smt.SortRef], smt.ExprRef],
) -> smt.ExprRef | None:
    """The constructor `cls` applied to fields, given by index and sort. None if `find` is."""
    at = find(cls, sort)
    if at is None:
        return None
    mk = at[0].constructor(at[1])
    return mk(*[field(i, mk.domain(i)) for i in range(mk.arity())])
