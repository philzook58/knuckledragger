# type: ignore
"""
Reexported z3 functionality <https://z3prover.github.io/api/html/namespacez3py.html>

This is a shim file to enable the use of cvc5 and vampire as default solvers.
This is controlled by setting the environment variable KNUCKLE_SOLVER to "cvc5" or "vampire" before importing knuckledragger.
"""

import os
import sys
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
        if any(v.assumes is not None for v in vs):
            # fast path avoids this
            hyp_conc0 = hyp_conc
            hyp_conc = [v.assumes for v in vs if v.assumes is not None]
            hyp_conc.extend(hyp_conc0)
        assert hyp_conc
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

"""
Caching.
The CFFI interface to z3 is very costly. Caching calls can help some of that pain.
"""


AstRef._cache_id = None
get_id_orig = AstRef.get_id


def get_id(self):
    if self._cache_id is None:
        self._cache_id = get_id_orig(self)
    return self._cache_id


AstRef.get_id = get_id
ExprRef.get_id = get_id
FuncDeclRef.get_id = get_id


def eq(x, y):
    return x.get_id() == y.get_id()


AstRef.eq = eq
AstRef.__hash__ = lambda x: hash(x.get_id())
SortRef.__eq__ = eq
FuncDeclRef.__eq__ = eq
SortRef.__ne__ = lambda x, y: not eq(x, y)
FuncDeclRef.__ne__ = lambda x, y: not eq(x, y)


decl_orig = ExprRef.decl
ExprRef._cache_decl = None

# Caching of decls so they can be tagged with properties
# TODO: There are other ways of getting decls, so this is not a complete cache.
decls: dict[int, FuncDeclRef] = {}


def decl(self):
    if self._cache_decl is None:
        decl = decl_orig(self)
        self._cache_decl = decl
    else:
        decl = self._cache_decl
    if decl.ctx is not main_ctx():  # AST ids are per context; the cache is for the main one
        return decl
    id_ = decl.get_id()
    if id_ in decls:
        return decls[id_]
    else:
        decls[id_] = decl
        return decl


OldFunction = Function


def Function(*args, **kwargs):
    decl = OldFunction(*args, **kwargs)
    if decl.ctx is not main_ctx():
        return decl
    if decl.get_id() not in decls:
        decls[decl.get_id()] = decl
    else:
        decl = decls[decl.get_id()]
    return decl


ExprRef.decl = decl

ExprRef._cache_args = None
old_arg = ExprRef.arg


def arg(self, i):
    if self._cache_args is None:
        self._cache_args = {}
    a = self._cache_args.get(i, None)
    if a is None:
        a = old_arg(self, i)
        self._cache_args[i] = a  # old_arg(self, i)
    return a


ExprRef.arg = arg

ExprRef._cache_num_args = None

num_args_orig = ExprRef.num_args


def num_args(self):
    if self._cache_num_args is None:
        self._cache_num_args = num_args_orig(self)
    return self._cache_num_args


ExprRef.num_args = num_args

ExprRef._is_app = None

orig_is_app = is_app


def is_app(self):
    if self._is_app is None:
        self._is_app = orig_is_app(self)
    return self._is_app


is_app = is_app

ExprRef._cache_kind = None
orig_kind = ExprRef.kind


def expr_kind(self):
    if self._cache_kind is None:
        self._cache_kind = orig_kind(self)
    return self._cache_kind


ExprRef.kind = expr_kind

SortRef._cache_kind = None
orig_sort_kind = SortRef.kind


def sort_kind(self):
    if self._cache_kind is None:
        self._cache_kind = orig_sort_kind(self)
    return self._cache_kind


SortRef.kind = sort_kind

FuncDeclRef._cache_kind = None
orig_func_kind = FuncDeclRef.kind


def func_kind(self):
    if self._cache_kind is None:
        self._cache_kind = orig_func_kind(self)
    return self._cache_kind


FuncDeclRef.kind = func_kind

ExprRef._cache_sort = None
orig_sort = ExprRef.sort


def sort(self):
    if self._cache_sort is None:
        self._cache_sort = orig_sort(self)
    return self._cache_sort


ExprRef.sort = sort

"""
sort_registry is for interning sorts.
Properties can be naturally tagged onto sorts, which can then be looked up by id.
"""

sort_registry: dict[int, SortRef] = {}
_orig_expr_sort = ExprRef.sort


def _expr_sort(self):
    T = _orig_expr_sort(self)
    tid = T.get_id()
    return sort_registry.get(tid, T)


ExprRef.sort = _expr_sort


_IntSort = IntSort
IntS: SortRef = IntSort()
sort_registry[IntS.get_id()] = IntS


def IntSort(ctx=None) -> SortRef:
    if ctx is None:
        return IntS
    else:
        return _IntSort(ctx)


_BoolSort = BoolSort
BoolS: SortRef = BoolSort()
sort_registry[BoolS.get_id()] = BoolS


def BoolSort(ctx=None) -> SortRef:
    if ctx is None:
        return BoolS
    else:
        return _BoolSort(ctx)


_RealSort = RealSort
RealS: SortRef = RealSort()
sort_registry[RealS.get_id()] = RealS


def RealSort(ctx=None) -> SortRef:
    if ctx is None:
        return RealS
    else:
        return _RealSort(ctx)


_DeclareSort = DeclareSort


def DeclareSort(name):
    """
    Declare a sort with the given name.
    >>> DeclareSort("MySort")
    MySort
    """
    T = _DeclareSort(name)
    tid = T.get_id()
    if tid not in sort_registry:
        sort_registry[tid] = T
        return T
    else:
        return sort_registry[tid]


# Implicit tags for properties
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


well_formed: dict[SortRef, Callable[[ExprRef], BoolRef]] = {}


def register_well_formed(sort: SortRef, predicate: Callable[[ExprRef], BoolRef]):
    """
    Register a well-formedness predicate for a sort.

    >>> register_well_formed(IntSort(), lambda x: x >= 0)
    >>> Const("x", IntSort()).assumes
    x >= 0
    >>> del well_formed[IntSort()]
    """
    well_formed[sort] = predicate


def is_wf(e: ExprRef) -> BoolRef:
    wf = well_formed.get(e.sort())
    if wf is None:
        raise ValueError(f"No well formedness predicate for sort {e.sort()}")
    return wf(e)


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
        x = RawConst(name, sort)
        wf = well_formed.get(sort)
        if wf is not None:
            x.assumes = well_formed[sort](x)
        return x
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
        xs = RawConsts(names, sort)
        wf = well_formed.get(sort)
        if wf is not None:
            for x in xs:
                x.assumes = wf(x)
        return xs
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
