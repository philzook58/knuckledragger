# type: ignore
"""
Reexported z3 functionality <https://z3prover.github.io/api/html/namespacez3py.html>

Terms are always z3 terms. Other solvers are chosen per call, `prove(..., solver="cvc5")`,
and get the problem as text, see `kdrag.solvers`.
"""

import collections.abc
import dataclasses
import fractions
import functools
import inspect
import sys
import types
import typing
from . import config
from typing import TypeAlias, Optional, Sequence, TypeGuard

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


_datatype_names: dict[str, bool] = {}
"""The names of the datatypes made so far, and if they lead only to datatypes that are made."""


def _new_names(names: list[str]) -> list[str]:
    """
    The names to give new datatypes. z3 would let a datatype replace an older one with its name,
    and theorems about the constructors of the older one would then prove `False`.
    So a name that is taken is an error, or gets a number if `config.strict_define` is off.
    """
    new: list[str] = []
    for name in names:
        n, fresh = 0, name
        while fresh in _datatype_names or fresh in new:
            if config.strict_define:
                raise ValueError(f"Duplicate datatype name {name}")
            n += 1
            fresh = f"{name}!{n}"
        if n > 0:
            print(f"WARNING: Duplicate datatype name {name}, using {fresh}")
        new.append(fresh)
    return new


def _name_builders(ds: Sequence["RawDatatype"]):
    """Give the builders `ds` new names, and check those of their constructors and fields."""
    for d in ds:
        names = [c[0] for c in d.constructors]
        names += [field for c in d.constructors for field, _ in c[2]]
        if len(set(names)) != len(names):
            raise ValueError(f"Duplicate constructor or field name in {d.name}", names)
    for d, name in zip(ds, _new_names([d.name for d in ds])):
        d.name = name


def _check_recursion(block: dict[SortRef, list[list[SortRef]]]) -> dict[str, bool]:
    """
    Refuse the new datatypes `block`, given by the fields of their constructors, if they lead to a datatype that is
    in the domain of its own array, which proves `False`, or that has no values.
    z3 checks only the fields of the new datatypes. It misses a cycle through an older datatype, which can refer
    to a new one with `DatatypeSort` (#407). The datatype made last closes the cycle.
    Returns the names that now lead only to datatypes that are made. Later checks do not look into them.
    """

    def parts(s: SortRef, in_domain=False):
        """The datatypes in a sort, and if they are in the domain of an array."""
        if isinstance(s, DatatypeSortRef):
            # `s` has its fields as attributes, and one called `name` would hide the method
            yield DatatypeSortRef(s.ast, s.ctx), in_domain
        elif isinstance(s, ArraySortRef):
            for d in domains(s):
                yield from parts(d, True)
            yield from parts(s.range(), in_domain)
        elif isinstance(s, (SeqSortRef, ReSortRef)):
            yield from parts(s.basis(), in_domain)
        elif isinstance(s, FiniteSetSortRef):
            yield from parts(s.element_sort(), in_domain)

    fields: dict[SortRef, list[list[SortRef]]] = {}
    unknown = set()  # not made yet, so checked later, or z3 refuses it
    done = set()  # leads only to datatypes that are made, so not to `block`
    todo = list(block)
    while todo:
        s = todo.pop()
        if s in fields:
            continue
        if s in block:
            fields[s] = block[s]
        elif s.sexpr().startswith("("):
            # Only raw z3 makes these, so nothing would check a cycle through the parameters
            raise ValueError(f"{s.sexpr()} has parameters, which is not supported")
        elif _datatype_names.get(s.name()):
            fields[s] = []
            done.add(s)
        elif s.name() in _datatype_names:
            fields[s] = [
                [s.accessor(i, j).range() for j in range(s.constructor(i).arity())]
                for i in range(s.num_constructors())
            ]
        else:
            # Do not ask z3 for the constructors: it remembers that there are none, and crashes later
            fields[s] = []
        if not fields[s] and s not in done:
            unknown.add(s)
        todo += [t for c in fields[s] for f in c for t, _ in parts(f)]

    edges = {
        s: {p for c in cs for f in c for p in parts(f)} for s, cs in fields.items()
    }

    def reaches(s: SortRef, goal: SortRef) -> bool:
        seen, todo = {s}, [s]
        while todo:
            new = {t for t, _ in edges[todo.pop()]} - seen
            seen |= new
            todo += new
        return goal in seen

    for s in fields:
        for t, in_domain in edges[s]:
            if in_domain and reaches(t, s):
                via = "" if s == t else f", inside {t}"
                raise ValueError(
                    f"Datatype {s} is in the domain of an array in its own fields{via}"
                )

    def has_value(f: SortRef) -> bool:
        if isinstance(f, ArraySortRef):
            return has_value(f.range())
        return not isinstance(f, DatatypeSortRef) or f in inhabited

    inhabited, size = unknown | done, -1
    while size != len(inhabited):
        size = len(inhabited)
        inhabited |= {
            s for s, cs in fields.items() if any(all(map(has_value, c)) for c in cs)
        }
    for s in block:
        if s not in inhabited:
            raise ValueError(f"Datatype {s} has no values: its fields always need one")

    pending, size = unknown, -1
    while size != len(pending):
        size = len(pending)
        pending |= {s for s, ps in edges.items() if any(t in pending for t, _ in ps)}
    return {s.name(): True for s in fields if s not in pending}


RawDatatype = Datatype
RawCreateDatatypes = CreateDatatypes


class Datatype(RawDatatype):
    """
    Declare a datatype. `kd.Inductive` is another name for it. A name can be used once.

    >>> Nat = Datatype("Nat909")
    >>> Nat.declare("zero")
    >>> Nat.declare("succ", ("pred", Nat))
    >>> Nat = Nat.create()
    >>> Nat.succ(Nat.zero)
    succ(zero)
    """

    def declare(self, name: str, *args):
        """Declare a constructor. Fields are `(name, sort)`, or sorts, which get numbered names."""
        fields = [
            arg if isinstance(arg, tuple) else (f"{name}{n}", arg)
            for n, arg in enumerate(args)
        ]
        super().declare(name, *fields)

    def create(self) -> DatatypeSortRef:
        return CreateDatatypes(self)[0]

    create_polymorphic = None  # see `DeclareTypeVar`


def CreateDatatypes(*ds) -> tuple[DatatypeSortRef, ...]:
    """Create datatypes that refer to each other."""
    if len(ds) == 1 and isinstance(ds[0], (list, tuple)):
        ds = ds[0]
    _name_builders(ds)

    def sort(f):
        return DatatypeSort(f.name, ctx=f.ctx) if isinstance(f, RawDatatype) else f

    done = _check_recursion(
        {sort(d): [[sort(f) for _, f in c[2]] for c in d.constructors] for d in ds}
    )
    sorts = RawCreateDatatypes(*ds)
    _datatype_names.update(dict.fromkeys((d.name for d in ds), False) | done)
    return sorts


# No type variables. z3 takes an assertion to hold for every value of its type variables. The negation
# of a goal then says that the goal is false at every type, so `prove` could prove `False`.
DeclareTypeVar = None
CreatePolymorphicDatatype = None


def _checks_name(f):
    """`f`, with the checks of `CreateDatatypes`."""
    signature = inspect.signature(f)

    @functools.wraps(f)
    def wrapped(name, *args, **kwargs):
        [name] = _new_names([name])
        given = signature.bind(name, *args, **kwargs).arguments
        sorts = given.get("sorts", ())  # `EnumSort` has none
        fields = [[s] for s in sorts] if f is RawDisjointSum else [list(sorts)]
        done = _check_recursion({DatatypeSort(name, ctx=given.get("ctx")): fields})
        res = f(name, *args, **kwargs)
        _datatype_names.update({name: False} | done)
        return res

    return wrapped


RawDisjointSum = DisjointSum
EnumSort = _checks_name(EnumSort)
TupleSort = _checks_name(TupleSort)
DisjointSum = _checks_name(DisjointSum)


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
    >>> sort_of(int | None)
    Option_Int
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
            raise NotImplementedError(
                f"`{t}` contains itself other than as a field. Instead of a field `T | None`,"
                " use a union with a dataclass for the empty case, like `type List = Nil | Cons`"
            )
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
    if origin in (typing.Union, types.UnionType) and len(args) == 2:
        if types.NoneType in args:
            T = sort_of(args[0] if args[1] is types.NoneType else args[1])
            if _option(T) is not None:
                raise TypeError(f"`{t}` has two ways to be None")
            return kd.OptionSort(T)
    if origin is collections.abc.Callable and args[0] and args[0] is not ...:
        return ArraySort(*map(sort_of, [*args[0], args[1]]))
    raise NotImplementedError(f"Type {t} is not supported")


_options: dict[SortRef, DatatypeSortRef] = {}
"""The sorts that `kd.OptionSort` made. Equal sorts may lack attributes like `Some`."""


def _option(s: SortRef) -> Optional[DatatypeSortRef]:
    """The `OptionSort` that `s` is, if any."""
    return _options.get(s)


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
    v = t.__value__
    classes = typing.get_args(v)
    is_union = typing.get_origin(v) in (typing.Union, types.UnionType)
    if not is_union or not all(map(dataclasses.is_dataclass, classes)):
        return sort_of(v)
    T = Datatype(t.__name__)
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
