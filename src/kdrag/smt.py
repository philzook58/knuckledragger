# type: ignore
"""
Reexported z3 functionality <https://z3prover.github.io/api/html/namespacez3py.html>

This is a shim file to enable the use of cvc5 and vampire as default solvers.
This is controlled by setting the environment variable KNUCKLE_SOLVER to "cvc5" or "vampire" before importing knuckledragger.
"""

import collections.abc
import dataclasses
import fractions
import math
import functools
import os
import sys
import types
import typing
from . import config
from typing import TypeAlias, Optional, Sequence, TypeGuard

Z3SOLVER = "z3"
CVC5SOLVER = "cvc5"
VAMPIRESOLVER = "vampire"
solver = os.getenv("KNUCKLE_SOLVER")


if solver is None or solver == Z3SOLVER:
    solver = "z3"
    import z3
    from z3 import *

    _py2expr = z3.z3._py2expr

    def _is_kind(x: z3.ExprRef | z3.FuncDeclRef, kind: int) -> bool:
        return x.kind() == kind if isinstance(x, z3.FuncDeclRef) else z3.is_app_of(x, kind)

    def is_int_sort(sort: z3.SortRef) -> bool:
        return sort.kind() == z3.Z3_INT_SORT

    def is_real_sort(sort: z3.SortRef) -> bool:
        return sort.kind() == z3.Z3_REAL_SORT

    def is_bool_sort(sort: z3.SortRef) -> bool:
        return sort.kind() == z3.Z3_BOOL_SORT

    def is_if(x: z3.ExprRef) -> bool:
        """
        Check if an expression is an if-then-else.
        >>> is_if(z3.If(True, 1, 2))
        True
        """
        return z3.is_app_of(x, z3.Z3_OP_ITE)

    def is_neg(x: z3.ExprRef) -> bool:
        """
        Check if an expression is a negation.
        >>> x = z3.Int("x")
        >>> is_neg(-x)
        True
        """
        return z3.is_app_of(x, z3.Z3_OP_UMINUS)

    def is_constructor(x: z3.ExprRef | z3.FuncDeclRef) -> bool:
        """
        Check if an expression is a constructor.
        >>> Color = z3.Datatype("Color")
        >>> Color.declare("red")
        >>> Color = Color.create()
        >>> is_constructor(Color.red)
        True
        >>> is_constructor(Color.red.decl())
        True
        """
        return _is_kind(x, z3.Z3_OP_DT_CONSTRUCTOR)

    def is_accessor(x: z3.ExprRef | z3.FuncDeclRef) -> bool:
        """
        Check if an expression is an accessor.
        >>> Color = z3.Datatype("Color")
        >>> Color.declare("red", ("r", z3.IntSort()))
        >>> Color = Color.create()
        >>> is_accessor(Color.r(Color.red(3)))
        True
        >>> is_accessor(Color.r)
        True
        """
        return _is_kind(x, z3.Z3_OP_DT_ACCESSOR)

    def is_recognizer(x: z3.ExprRef | z3.FuncDeclRef) -> bool:
        """
        Check if recognizer.
        >>> Color = z3.Datatype("Color")
        >>> Color.declare("red")
        >>> Color = Color.create()
        >>> is_recognizer(Color.is_red(Color.red))
        True
        >>> is_recognizer(Color.is_red)
        True
        """
        return _is_kind(x, z3.Z3_OP_DT_IS) or _is_kind(x, z3.Z3_OP_DT_RECOGNISER)

    def is_recfunction(x: z3.ExprRef | z3.FuncDeclRef) -> bool:
        """
        Check if a function was made by `RecFunction`.
        >>> is_recfunction(z3.RecFunction("f", z3.IntSort(), z3.IntSort()))
        True
        >>> is_recfunction(z3.Function("f", z3.IntSort(), z3.IntSort()))
        False
        """
        return _is_kind(x, z3.Z3_OP_RECURSIVE)

    def is_power(x: z3.ExprRef) -> bool:
        """
        Check if an expression is a power.
        >>> x = z3.Real("x")
        >>> is_power(x**3)
        True
        """
        return z3.is_app_of(x, z3.Z3_OP_POWER)

    def is_uninterp(x: z3.ExprRef | z3.FuncDeclRef) -> bool:
        """
        Check if uninterpreted function.
        >>> x = z3.Real("x")
        >>> f = z3.Function("f", RealSort(), RealSort())
        >>> is_uninterp(x)
        True
        >>> is_uninterp(f(x))
        True
        >>> is_uninterp(f)
        True
        >>> is_uninterp(x + 1)
        False
        >>> is_uninterp(z3.RealVal(42.1))
        False
        """
        return _is_kind(x, z3.Z3_OP_UNINTERPRETED)

    Z3Solver = Solver
elif solver == VAMPIRESOLVER:
    from z3 import *
    from kdrag.solvers import VampireSolver

    Z3Solver = Solver
    Solver = VampireSolver


elif solver == CVC5SOLVER:
    import cvc5
    from cvc5.pythonic import *

    Z3PPObject = object
    FuncDecl = FuncDeclRef

    class Solver(cvc5.pythonic.Solver):
        def __init__(self):
            super().__init__()
            self.set("produce-unsat-cores", "true")

        def set(self, option, value):
            if option == "timeout":
                self.set("tlimit-per", value)
            else:
                super().set(option, value)

        def assert_and_track(self, thm, name):
            x = Bool(name)
            self.add(x)
            return self.add(Implies(x, thm))

        def unsat_core(self):
            return [cvc5.pythonic.BoolRef(x) for x in self.solver.getUnsatCore()]

    def Const(name, sort):
        # _to_expr doesn't have a DatatypeRef case
        x = cvc5.pythonic.Const(name, sort)
        if isinstance(sort, DatatypeSortRef):
            x = DatatypeRef(x.ast, x.ctx, x.reverse_children)
        return x

    def Consts(names, sort):
        return [Const(name, sort) for name in names.split()]

    def _qsort(self):
        if self.is_lambda():
            return ArraySort(self.var_sort(0), self.body().sort())
        else:
            return BoolSort(self.ctx)

    QuantifierRef.sort = _qsort
else:
    raise ValueError(
        "Unknown solver in environment variable KNUCKLE_SOLVER: {}".format(solver)
    )

config.solver = Solver


def set_timeout(s, timeout: int) -> None:
    """
    Set a solver timeout in milliseconds.
    For z3, also set an rlimit backstop of ``config.rlimit_per_ms`` units per ms,
    because z3 can occasionally lose a timeout and run unbounded (knuckledragger#159).

    >>> s = Solver()
    >>> set_timeout(s, 100)
    >>> s.add(BoolVal(True))
    >>> s.check()
    sat
    """
    import z3

    s.set("timeout", timeout)
    if isinstance(s, z3.Solver):
        per_ms = 10_000 if sys.platform == "emscripten" else config.rlimit_per_ms
        if per_ms:
            # z3 reads rlimit as an unsigned 32-bit int and silently wraps larger values
            s.set("rlimit", min(timeout * per_ms, 2**32 - 1))

RawEq = ExprRef.__eq__


def Eq(x, y):
    """Python __eq__ resolution rules flips the order if y is a subclass of x.
    This function corrects that.

    >>> IntVal(1) + IntVal(2) == IntVal(3)
    3 == 1 + 2
    >>> Eq(IntVal(1) + IntVal(2), IntVal(3))
    1 + 2 == 3
    """
    return RawEq(x, y)


def substitute_body(q: QuantifierRef, *ts: ExprRef) -> ExprRef:
    """Substitute into a quantifier or lambda, checking arity and exact sorts.

    Terms follow binder order, unlike smt.substitute_vars's de Bruijn order.
    Python literals must be converted to expressions by the caller. Z3 itself
    does not enforce sorts and can silently leave loose variables on mismatch.

    >>> r, n = Real("r"), Int("n")
    >>> substitute_body(Lambda([r, n], r + n), RealVal(42), IntVal(7))
    42 + ToReal(7)
    """
    if not isinstance(q, QuantifierRef):
        raise TypeError(f"Expected QuantifierRef, got {type(q).__name__}")
    if len(ts) != q.num_vars():
        raise ValueError(f"Binder expects {q.num_vars()} terms, got {len(ts)}")
    for i, t in enumerate(ts):
        if not isinstance(t, ExprRef) or t.sort() != q.var_sort(i):
            actual = t.sort() if isinstance(t, ExprRef) else type(t).__name__
            raise TypeError(
                f"Term {i + 1} for bound variable {q.var_name(i)} must have "
                f"sort {q.var_sort(i)}, got {t!r} ({actual})"
            )
    return substitute_vars(q.body(), *reversed(ts))


def update_body(q: QuantifierRef, body: ExprRef) -> QuantifierRef:
    """`q` with its raw (de Bruijn) body replaced, keeping binder names and sorts.

    >>> x = Int("x")
    >>> q = ForAll([x], x > 0)
    >>> update_body(q, q.body().arg(0) > 1)
    ForAll(x, x > 1)
    >>> update_body(q, IntVal(1))
    Traceback (most recent call last):
    ...
    TypeError: update_body: ForAll/Exists body must be Bool, got 1
    """
    # Z3_update_term doesn't check the body's sort, so it would build an ill-sorted quantifier.
    if not isinstance(q, QuantifierRef):
        raise TypeError(f"update_body: expected a quantifier or lambda, got {q}")
    if not q.is_lambda() and not isinstance(body, BoolRef):
        raise TypeError(f"update_body: ForAll/Exists body must be Bool, got {body}")
    ast = Z3_update_term(q.ctx_ref(), q.as_ast(), 1, (Ast * 1)(body.as_ast()))
    return QuantifierRef(ast, q.ctx)


NEq = ExprRef.__ne__

# TODO: Overload them?
RawForAll = ForAll
RawExists = Exists
RawAnd = And
RawOr = Or


def _nary(raw, unit: bool, args: tuple):
    # A single list or generator holds the arguments
    if len(args) == 1 and (isinstance(args[0], (list, tuple)) or hasattr(args[0], "__next__")):
        args = tuple(args[0])
    # Probes and an explicit Context keep the solver's own handling
    if any(not isinstance(a, (ExprRef, bool)) for a in args):
        return raw(*args)
    if len(args) == 0:
        return BoolVal(unit)
    if len(args) == 1:
        return BoolVal(args[0]) if isinstance(args[0], bool) else args[0]
    return raw(*args)


def And(*args) -> BoolRef:
    """
    Conjunction. `And()` is `True` and `And(p)` is `p`: SMT-LIB's `and`
    takes at least two arguments, and some solvers reject the others.
    `RawAnd` builds the term as given.

    >>> p, q = Bools("p q")
    >>> And(), And(p), And([p, q]), And(p, q, True)
    (True, p, And(p, q), And(p, q, True))
    """
    return _nary(RawAnd, True, args)


def Or(*args) -> BoolRef:
    """
    Disjunction. `Or()` is `False` and `Or(p)` is `p`. `RawOr` builds the term
    as given.

    >>> p, q = Bools("p q")
    >>> Or(), Or(p), Or(x for x in [p, q])
    (False, p, Or(p, q))
    """
    return _nary(RawOr, False, args)


def ForAll(vs: list[ExprRef] | ExprRef, *hyp_conc, **kwargs) -> QuantifierRef:
    """
    Quantified ForAll

    Shorthand for `ForAll(vars, Implies(hyp[0], Implies(hyp[1], ..., conc)))`.
    Use an explicit `And` to group premises.

    >>> x,y = Ints("x y")
    >>> ForAll([x,y], x > 0, y > 0, x + y > 0)
    ForAll([x, y], Implies(x > 0, Implies(y > 0, x + y > 0)))
    >>> x = Const("x", Lambda([x], x >= 0))
    >>> ForAll([x], x > 3)
    ForAll(x, Implies(x >= 0, x > 3))

    """
    try:
        if isinstance(vs, ExprRef):
            vs = [vs]
        assert hyp_conc  # before `assumes` is added, or that would be the conclusion
        if any(v.assumes is not None for v in vs):
            # fast path avoids this
            hyp_conc0 = hyp_conc
            hyp_conc = [v.assumes for v in vs if v.assumes is not None]
            hyp_conc.extend(hyp_conc0)
        body = hyp_conc[-1]
        for hyp in reversed(hyp_conc[:-1]):
            body = Implies(hyp, body)
        return RawForAll(vs, body, **kwargs)
    except (Z3Exception, AttributeError, TypeError, AssertionError) as error:
        raise Z3Exception(
            f"ForAll: variables {vs!r}, bodies {hyp_conc!r}: {error}"
        ) from error


def Exists(vs: list[ExprRef] | ExprRef, *concs, **kwargs) -> QuantifierRef:
    """
    Quantified Exists

    Shorthand for `Exists(vars, And(conc[0], conc[1], ...))`

    >>> x,y = Ints("x y")
    >>> Exists([x,y], x > 0, y > 0)
    Exists([x, y], And(x > 0, y > 0))
    >>> x = Const("x", Lambda([x], x >= 0))
    >>> Exists([x], x > 3)
    Exists(x, And(x >= 0, x > 3))
    """
    try:
        if isinstance(vs, ExprRef):
            vs = [vs]
        if any(v.assumes is not None for v in vs):
            # fast path avoids this
            concs0 = concs
            concs = [v.assumes for v in vs if v.assumes is not None]
            concs.extend(concs0)
        if len(concs) == 1:
            return RawExists(vs, concs[0], **kwargs)
        else:
            return RawExists(vs, And(concs), **kwargs)
    except (Z3Exception, AttributeError, TypeError, AssertionError) as error:
        raise Z3Exception(
            f"Exists: variables {vs!r}, bodies {concs!r}: {error}"
        ) from error


RawLambda = Lambda


def Lambda(vs, body):
    try:
        return RawLambda(vs, body)
    except (Z3Exception, AttributeError, TypeError) as error:
        raise Z3Exception(f"Lambda: variables {vs!r}, body {body!r}: {error}") from error


# Shorthands
All = ForAll
Any = Exists
A = ForAll
E = Exists
Imp = Implies
Lam = Lambda


ExprRef.induct = lambda x, P: None
ExprRef.__add__ = lambda x, y: None
ExprRef.__sub__ = lambda x, y: None

FuncDeclRef.defn = None

# These properties belong to the Python wrapper that carries them.
ExprRef.assumes = None
ExprRef.prop = None
FuncDeclRef.prop = None


FuncRef: TypeAlias = ArrayRef | QuantifierRef

FuncDeclRef.subdomain = None
FuncDeclRef.subrange = None

FuncDeclRef.implicits: Optional[Sequence[Optional[str]]] = None
old_call = FuncDeclRef.__call__


def new_call(self: FuncDeclRef, *args, **kwargs):
    """
    Implicit arguments are enabled.
    If you add an field of keyword names to a FuncDeclRef, you can leave them out and they
    will be filled in by metavariables

    >>> f = Function("f", IntSort(), RealSort(), BoolSort(), IntSort())
    >>> f.implicits = ["x", None, "y"]
    >>> f(RealVal(1), y=BoolVal(True))
    f(?x!..., 1, True)
    """
    if self.subdomain is not None:
        required = self.subdomain(*args)
        supplied = [arg.assumes for arg in args if arg.assumes is not None]
        s = Solver()
        s.add(Not(Implies(And(supplied), required)))
        if s.check() != unsat:
            raise ValueError(
                f"Arguments {args} do not satisfy subdomain requirement {required} for {self}"
            )

    if self.implicits is None or len(args) == self.arity():
        assert len(kwargs) == 0, "Keyword arguments not supported for this function"
        new_args = args
    else:
        argi = 0
        new_args = []
        for new_argi, fieldname in enumerate(self.implicits):
            if fieldname is None:
                new_args.append(args[argi])
                argi += 1
            else:
                a = kwargs.get(fieldname)
                if a is None:
                    # Note that this ? prefix needs to be kept in sync with definitions in kd.MetaVar
                    new_args.append(
                        FreshConst(self.domain(new_argi), prefix="?" + fieldname)
                    )
                else:
                    new_args.append(a)
        assert argi == len(args), "Too many positional arguments"
        assert len(new_args) == self.arity(), (
            "Something has gone wrong with implicit argument filling"
        )
    if (
        len(new_args) == 1
        and isinstance(new_args[0], (list, tuple))
        and self.arity() == 1
    ):
        # z3 reads `f([x])` as `f(x)`, but here the list may be a value
        (v,), D = new_args, self.domain(0)
        if _is_tuple(D, len(v)) if isinstance(v, tuple) else _is_seq(D):
            if not (len(v) == 1 and is_expr(v[0]) and v[0].sort() == D):
                new_args = [[v]]
    try:
        res = old_call(self, *new_args)
    except Z3Exception as error:
        # Native errors that already show the declaration have enough context.
        if self.sexpr() in str(error):
            raise
        arguments = ", ".join(
            f"{arg!r} ({arg.sort() if is_expr(arg) else type(arg).__name__})"
            for arg in new_args
        )
        raise Z3Exception(
            f"Cannot apply {self.sexpr()} to arguments [{arguments}]: {error}"
        ) from error
    if self.subrange is not None:
        res.assumes = self.subrange(res)
    return res


FuncDeclRef.__call__ = new_call


def is_func(f: ExprRef) -> TypeGuard[FuncRef]:
    """
    Check if a term is a function or an array.

    >>> x = Int("x")
    >>> assert is_func(Lambda([x], x))
    """
    return is_array(f) or (isinstance(f, QuantifierRef) and f.is_lambda())


def is_set(term: object) -> TypeGuard[FuncRef]:
    """Check for a set represented by a unary Boolean array, including lambdas.

    >>> x = Int("x")
    >>> is_set(EmptySet(IntSort()))
    True
    >>> is_set(Lambda(x, x > 0))
    True
    >>> is_set(Array("relation", IntSort(), IntSort(), BoolSort()))
    False
    >>> is_set(x)
    False
    """
    return (
        isinstance(term, ExprRef)
        and isinstance(term.sort(), ArraySortRef)
        and is_bool_sort(term.sort().range())
        and len(domains(term.sort())) == 1
    )


def domains(f: FuncRef | ArraySortRef) -> list[SortRef]:
    """
    Get the domain sorts of a lambda or an array.

    >>> x = Int("x")
    >>> y = Real("y")
    >>> f = Array("f", IntSort(), RealSort(), IntSort())
    >>> domains(f)
    [Int, Real]
    >>> lam = Lambda([x, y], x + y)
    >>> domains(lam)
    [Int, Real]
    """
    if isinstance(f, ArrayRef) or isinstance(f, ArraySortRef):
        res = []
        i = 0
        try:  # I do not know a better way than to try and catch to determine arity of array
            while True:
                res.append(f.domain_n(i))
                i += 1
        except Z3Exception:
            return res
    elif isinstance(f, QuantifierRef) and f.is_lambda():
        return [f.var_sort(i) for i in range(f.num_vars())]
    else:
        raise TypeError(f"Expected ArrayRef or Lambda, got {f}")


def codomain(f: FuncRef | ArraySortRef) -> SortRef:
    """
    >>> x = Int("x")
    >>> y = Int("y")
    >>> f = Array("f", IntSort(), RealSort())
    >>> codomain(f)
    Real
    >>> lam = Lambda([x, y], x + y)
    >>> codomain(lam)
    Int

    """
    if isinstance(f, ArrayRef) or isinstance(f, ArraySortRef):
        return f.range()
    elif isinstance(f, QuantifierRef) and f.is_lambda():
        return f.body().sort()
    else:
        raise TypeError(f"Expected ArrayRef or Lambda, got {f}")


RawConst = Const


def Const(name: str, sort: SortRef | FuncRef) -> ExprRef:
    """
    Create a constant of a given sort.
    If a set value is given as the sort, this is treated as a constraint
    held in the `assumes` field of the constant.
    This field may be used by quantifiers.

    >>> n = Int("n")
    >>> x = Const("x", Lambda([n], n >= 0))
    >>> x.assumes
    x >= 0
    """
    if isinstance(sort, SortRef):
        return RawConst(name, sort)
    else:
        doms = domains(sort)
        assert len(doms) == 1 and codomain(sort) == BoolSort()
        x = RawConst(name, doms[0])
        x.assumes = sort(x)
        return x


RawConsts = Consts


def Consts(names: str, sort: SortRef | FuncRef) -> Sequence[ExprRef]:
    """
    >>> n = Int("n")
    >>> xs = Consts("x y z", Lambda([n], n >= 0))
    >>> [x.assumes for x in xs]
    [x >= 0, y >= 0, z >= 0]
    """
    if isinstance(sort, SortRef):
        return RawConsts(names, sort)
    else:
        doms = domains(sort)
        assert len(doms) == 1 and codomain(sort) == BoolSort()
        xs = RawConsts(names, doms[0])
        for x in xs:
            x.assumes = sort(x)
        return xs


def Relation(name: str, *domains: SortRef) -> FuncDeclRef:
    """
    Create a relation with the given name and domains.
    A relation is a function that returns a Bool.

    >>> Relation("R", IntSort(), IntSort())
    R
    """
    return Function(name, *domains, BoolSort())


BV1 = BitVecSort(1)
BV8 = BitVecSort(8)
BV16 = BitVecSort(16)
BV32 = BitVecSort(32)
BV64 = BitVecSort(64)


def sort_of(
    t: type | types.GenericAlias | types.UnionType | typing.TypeAliasType,
) -> SortRef:
    """
    The sort of a Python type.

    >>> sort_of(list[int])
    Seq(Int)
    >>> sort_of(tuple[float, bool]).constructor(0).domain(0) == Float64()
    True
    >>> sort_of(dict[int, str])
    Array(Int, Option_String)
    >>> from collections.abc import Callable
    >>> sort_of(Callable[[int, typing.Annotated[int, BitVecSort(8)]], bool])
    Array(Int, BitVec(8), Bool)

    A dataclass is a struct, and a named union of dataclasses is a datatype with them as its constructors.

    >>> @dataclasses.dataclass(frozen=True)
    ... class Circle:
    ...     radius: int
    >>> @dataclasses.dataclass(frozen=True)
    ... class Square:
    ...     side: int
    >>> type Shape = Circle | Square
    >>> sort_of(Shape).Circle(1)
    Circle(1)

    The functions of this module that take sorts also take types.

    >>> f = Function("f", Shape, list[bool], bool)
    >>> f.domain(1), f.range()
    (Seq(Bool), Bool)
    >>> Const("x", int) + 1
    x + 1
    """
    import kdrag as kd  # it is built on this module

    if isinstance(t, SortRef):
        raise TypeError("a sort is not a Python type; use `Annotated`")
    if t is int:
        return IntSort()
    if t is bool:
        return BoolSort()
    if t is float:
        assert sys.float_info.mant_dig == 53
        return Float64()
    if t is str:
        return StringSort()
    if t is fractions.Fraction:
        return RealSort()
    if t is tuple:
        return kd.Unit
    if isinstance(t, typing.TypeAliasType) or dataclasses.is_dataclass(t):
        if t not in _sorts:
            _sorts[t] = None  # while it is being made
            try:
                make = _alias if isinstance(t, typing.TypeAliasType) else _struct
                _sorts[t] = make(t)
            finally:
                if _sorts[t] is None:
                    del _sorts[t]
        elif _sorts[t] is None:
            raise NotImplementedError(f"`{t}` contains itself other than as a field")
        return _sorts[t]
    origin, args = typing.get_origin(t), typing.get_args(t)
    if origin is typing.Annotated:
        sorts = [arg for arg in args[1:] if isinstance(arg, SortRef)]
        return sorts[0] if sorts else sort_of(args[0])
    if origin is list:
        return SeqSort(sort_of(args[0]))
    if origin is tuple:
        return kd.TupleSort(*map(sort_of, args))
    if origin is dict:
        return ArraySort(sort_of(args[0]), kd.OptionSort(sort_of(args[1])))
    if origin is collections.abc.Callable and args[0] and args[0] is not ...:
        return ArraySort(*map(sort_of, [*args[0], args[1]]))
    raise NotImplementedError(f"Type {t} is not supported")


_sorts: dict[typing.Any, Optional[SortRef]] = {}
_constructors: dict[type, FuncDeclRef] = {}
"""The constructor that each dataclass stands for."""


def _struct(cls: type) -> SortRef:
    """The struct of a dataclass that is not in a union."""
    import kdrag as kd

    if cls in _constructors:
        sort = _constructors[cls].range()
        raise TypeError(f"`{cls.__name__}` is a constructor of {sort}, not a sort")
    hints = typing.get_type_hints(cls, include_extras=True)
    fields = [(f.name, sort_of(hints[f.name])) for f in dataclasses.fields(cls)]
    for x, _ in fields:
        if x in ("ast", "ctx") or hasattr(DatatypeSortRef, x):
            raise TypeError(
                f"z3 already uses the name of the field `{x}` of `{cls.__name__}`"
            )
    sort = kd.Struct(cls.__name__, *fields)
    _constructors[cls] = sort.constructor(0)
    return sort


def _alias(t: typing.TypeAliasType) -> SortRef:
    """The datatype of a named union of dataclasses, or the sort of any other named type."""
    import kdrag as kd

    v = t.__value__
    classes = typing.get_args(v)
    is_union = typing.get_origin(v) in (typing.Union, types.UnionType)
    if not is_union or not all(map(dataclasses.is_dataclass, classes)):
        return sort_of(v)
    T = kd.Inductive(t.__name__)
    for c in classes:
        # Quoted types are looked up in the globals, where `t` may not be
        hints = typing.get_type_hints(c, localns={t.__name__: t}, include_extras=True)
        fields = [(f.name, hints[f.name]) for f in dataclasses.fields(c)]
        # z3py sets these on the sort, where a field `name` would hide `sort.name()`
        T.declare(
            c.__name__,
            *[(f"{c.__name__}_{x}", T if h is t else sort_of(h)) for x, h in fields],
        )
    # After making the sorts of the fields, which may be structs of these classes
    if used := [c.__name__ for c in classes if c in _constructors]:
        raise TypeError(f"{used} of `{t}` are already structs, or in another union")
    sort = T.create()
    _constructors.update((c, sort.constructor(i)) for i, c in enumerate(classes))
    return sort


def expr_of(
    v: object,
    T: type
    | types.GenericAlias
    | types.UnionType
    | typing.TypeAliasType
    | SortRef
    | None = None,
) -> ExprRef:
    """
    A Python value as an expression, of the sort that `sort_of` gives its type.

    >>> expr_of([1, 2])
    Concat(Unit(1), Unit(2))
    >>> expr_of({1: "a"})
    Store(K(Int, None_), 1, Some("a"))

    The type is needed if the value does not determine it. It can also be a sort.

    >>> expr_of([], list[int])
    Empty(Seq(Int))
    >>> expr_of(255, BitVecSort(8))
    255
    >>> expr_of([])
    Traceback (most recent call last):
    ...
    TypeError: the sort of [] is not known; give its type, like `expr_of([], list[int])`

    A dataclass becomes its constructor. Its type is needed if `sort_of` has not made the sort yet.

    >>> @dataclasses.dataclass(frozen=True)
    ... class Leaf: ...
    >>> @dataclasses.dataclass(frozen=True)
    ... class Node:
    ...     left: "Tree"
    ...     right: "Tree"
    >>> type Tree = Leaf | Node
    >>> expr_of(Node(Leaf(), Leaf()), Tree)
    Node(Leaf, Leaf)

    An expression is returned as it is, so values can contain expressions.

    >>> expr_of([1, Int("x")])
    Concat(Unit(1), Unit(x))

    The expression means what the value does in Python. A value that the sort does not have is an error.

    >>> expr_of(1.5, int)
    Traceback (most recent call last):
    ...
    TypeError: 1.5 is not a value of sort Int
    """
    import kdrag as kd

    sort = _sort_of_value(v) if T is None else _as_sort(T)
    if isinstance(v, ExprRef):
        if v.sort() == sort:
            return v
        # As for values: `True` is also an int, and an int is also a fraction
        if isinstance(sort, ArithSortRef) and (is_bool(v) or is_int(v)):
            return sort.cast(v)
        raise TypeError(f"{v} has sort {v.sort()}, not {sort}")
    if type(v) in _constructors:
        mk = _constructors[type(v)]
        if mk.range() == sort:
            fields = [getattr(v, f.name) for f in dataclasses.fields(v)]
            return mk(*[expr_of(x, mk.domain(i)) for i, x in enumerate(fields)])
    elif isinstance(v, tuple) and _is_tuple(sort, len(v)):
        mk = sort.constructor(0)
        return mk(*[expr_of(x, mk.domain(i)) for i, x in enumerate(v)])
    elif isinstance(v, tuple) and not v and sort == kd.Unit:
        return kd.Unit.tt
    elif isinstance(v, list) and _is_seq(sort):
        return _seq([expr_of(x, sort.basis()) for x in v], sort)
    # Not a defaultdict, which has values at all keys
    elif type(v) is dict and (sorts := _dict_sorts(sort)):
        key, option = sorts
        d = K(key, option.None_)
        for k, x in v.items():
            x = option.Some(expr_of(x, option.val.range()))
            d = Store(d, expr_of(k, key), x)
        return d
    elif isinstance(v, FuncDeclRef):
        if v.arity() == 0:
            return expr_of(v(), sort)
        if _sort_of_value(v) == sort:
            xs = [FreshConst(s) for s in domains(sort)]
            return Lambda(xs, v(*xs))
    elif isinstance(sort, ArraySortRef) and callable(v):
        # Running a Python function on a term would take one side of each `if`
        raise TypeError(f"Reflect {v} to use it as a term")
    elif isinstance(v, bool) and isinstance(sort, BoolSortRef):
        return BoolVal(v, sort.ctx)
    elif isinstance(v, int):
        if isinstance(sort, ArithSortRef):
            return sort.cast(int(v))
        if isinstance(sort, BitVecSortRef):
            # z3 would wrap, and Python does not
            if not 0 <= v < 1 << sort.size():
                raise OverflowError(f"{v} does not fit in {sort}")
            return BitVecVal(int(v), sort)
        if isinstance(sort, FPSortRef) and (x := _float(v, sort)) is not None:
            return x
    elif isinstance(v, float):
        if isinstance(sort, FPSortRef) and (x := _float(v, sort)) is not None:
            return x
        # `RealVal` reads the decimal that Python prints, which for 0.1 is not the value
        if sort.kind() == Z3_REAL_SORT and math.isfinite(v):
            if fractions.Fraction(repr(v)) == fractions.Fraction(v):
                return RealVal(v, sort.ctx)
    elif isinstance(v, fractions.Fraction) and sort.kind() == Z3_REAL_SORT:
        return RealVal(v, sort.ctx)
    elif isinstance(v, str) and isinstance(sort, SeqSortRef) and sort.is_string():
        return _string(v, sort.ctx)
    raise TypeError(f"{v!r} is not a value of sort {sort}")


def _float(v: int | float, sort: FPSortRef) -> ExprRef | None:
    """`v` as a float of this sort, or `None` if it would be rounded."""
    x = FPVal(v, sort, ctx=sort.ctx)
    if isinstance(v, float):
        has_all = sort.ebits() >= 11 and sort.sbits() >= 53
        if has_all or not math.isfinite(v):
            return x
    r = simplify(fpToReal(x, sort.ctx))
    return x if is_rational_value(r) and r.as_fraction() == v else None


def _sort_of_value(v: object) -> SortRef:
    import kdrag as kd

    if isinstance(v, ExprRef):
        return v.sort()
    if isinstance(v, FuncDeclRef):
        if v.arity() == 0:
            return v.range()
        return ArraySort(*[v.domain(i) for i in range(v.arity())], v.range())
    for t in (bool, int, float, str, fractions.Fraction):
        if isinstance(v, t):
            return sort_of(t)
    if type(v) in _constructors:
        return _constructors[type(v)].range()
    if dataclasses.is_dataclass(v) and not isinstance(v, type):
        # Making a struct here would be wrong if it is in a union
        raise TypeError(
            f"`{type(v).__name__}` has no sort yet; give the type of {v!r}, or call `sort_of` on it"
        )
    if isinstance(v, tuple):
        return kd.TupleSort(*map(_sort_of_value, v)) if v else kd.Unit
    if isinstance(v, list) and v:
        return SeqSort(_common_sort(v))
    if type(v) is dict and v:
        option = kd.OptionSort(_common_sort(list(v.values())))
        return ArraySort(_common_sort(list(v)), option)
    if callable(v):
        raise TypeError(f"Reflect {v} to use it as a term")
    raise TypeError(
        f"the sort of {v!r} is not known; give its type, like `expr_of([], list[int])`"
    )


def _common_sort(vs: list) -> SortRef:
    sorts = list(dict.fromkeys(map(_sort_of_value, vs)))
    if len(sorts) > 1:
        raise TypeError(f"{vs} has values of sorts {sorts}; give its type")
    return sorts[0]


def _string(v: str, ctx=None) -> ExprRef:
    """`StringVal` would read `\\u0041` in `v` as an escape, and mangle a character z3 does not have (#292)."""
    if any(ord(c) > 0x2FFFF for c in v):
        raise TypeError(f"z3 has no characters above U+2FFFF, as in {v!a}")
    return StringVal(v.replace("\\", "\\u{5c}"), ctx)


def _seq(elts: list[ExprRef], sort: SeqSortRef) -> ExprRef:
    if len(elts) < 2:
        return Unit(elts[0]) if elts else Empty(sort)
    # Balanced, since what traverses a term recursively fails on a deep one
    mid = len(elts) // 2
    return Concat(_seq(elts[:mid], sort), _seq(elts[mid:], sort))


def _is_tuple(s: SortRef, n: int) -> TypeGuard[DatatypeSortRef]:
    import kdrag as kd

    return (
        isinstance(s, DatatypeSortRef)
        and kd.is_tuple_sort(s)
        and s.constructor(0).arity() == n
    )


def _is_seq(s: SortRef) -> TypeGuard[SeqSortRef]:
    return isinstance(s, SeqSortRef) and not s.is_string()


def _dict_sorts(s: SortRef) -> tuple[SortRef, DatatypeSortRef] | None:
    """
    The sort of the keys and the `OptionSort` of the values, if `s` is the sort of a dict.
    A dict is an array to options, with `None_` at the keys it does not have.
    """
    import kdrag as kd

    if isinstance(s, ArraySortRef) and len(domains(s)) == 1:
        V = s.range()
        if isinstance(V, DatatypeSortRef) and V.num_constructors() == 2:
            some = V.constructor(1)
            if some.name() == "Some" and V.eq(kd.OptionSort(some.domain(0))):
                if _has_function(s.domain()) or _has_float(s.domain()):
                    raise TypeError("functions and floats cannot be keys of a dict")
                # `V` itself lacks attributes like `Some`
                return s.domain(), kd.OptionSort(some.domain(0))
    return None


def _has_function(s: SortRef) -> bool:
    """Is a value of this sort a function, or a list or tuple with one in it?"""
    import kdrag as kd

    if _is_seq(s):
        return _has_function(s.basis())
    if isinstance(s, DatatypeSortRef) and kd.is_tuple_sort(s):
        mk = s.constructor(0)
        return any(_has_function(mk.domain(i)) for i in range(mk.arity()))
    return isinstance(s, ArraySortRef)


def _has_float(s: SortRef, seen: tuple[SortRef, ...] = ()) -> bool:
    """
    Is a value of this sort a float, or something with one in it?

    Two floats are compared with `fpEQ`, as in Python. But z3 compares what contains them with its own `==`,
    for which `0.0` is not `-0.0` and NaN equals itself. So `[0.0] == [-0.0]` would be false, and in Python
    it is true. This finds such comparisons, and keys of dicts, so that they are errors.
    """
    if isinstance(s, SeqSortRef):
        parts = [s.basis()]
    elif isinstance(s, ArraySortRef):
        parts = [*domains(s), s.range()]
    elif isinstance(s, DatatypeSortRef) and s not in seen:
        seen = (*seen, s)
        mks = [s.constructor(i) for i in range(s.num_constructors())]
        parts = [mk.domain(i) for mk in mks for i in range(mk.arity())]
    else:
        return isinstance(s, FPSortRef)
    return any(_has_float(part, seen) for part in parts)


_sort_cast = SortRef.cast


def _cast(self: SortRef, v: object) -> ExprRef:
    """
    z3 calls this on the arguments of functions and `==`, with the sort it expects.
    Int, Real, Bool, bitvectors and floats have their own `cast`. For the rest z3 only took expressions.

    >>> f = Function("f", list[int], tuple[int, bool], int)
    >>> f([1, 2], (3, True))
    f(Concat(Unit(1), Unit(2)), Tuple2_Int_Bool(3, True))
    """
    if isinstance(v, ExprRef):
        return _sort_cast(self, v)
    try:
        return expr_of(v, self)
    except TypeError as err:
        raise Z3Exception(str(err)) from err


SortRef.cast = _cast


def _as_sort(t: object) -> object:
    """The sort of a type. Anything else is returned unchanged."""
    if isinstance(t, (type, typing.TypeAliasType)) or typing.get_origin(t) is not None:
        return sort_of(t)
    return t


def _takes_types(f):
    """Call `_as_sort` on each argument. None of these functions has another use for a type."""

    @functools.wraps(f)
    def wrapper(*args, **kwargs):
        return f(*map(_as_sort, args), **{k: _as_sort(v) for k, v in kwargs.items()})

    return wrapper


Const = _takes_types(Const)
Consts = _takes_types(Consts)
FreshConst = _takes_types(FreshConst)
Var = _takes_types(Var)
Function = _takes_types(Function)
FreshFunction = _takes_types(FreshFunction)
Array = _takes_types(Array)
ArraySort = _takes_types(ArraySort)
K = _takes_types(K)
SetSort = _takes_types(SetSort)
EmptySet = _takes_types(EmptySet)
FullSet = _takes_types(FullSet)
SeqSort = _takes_types(SeqSort)
Empty = _takes_types(Empty)
