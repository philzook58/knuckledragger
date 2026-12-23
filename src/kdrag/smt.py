# type: ignore
"""
Reexported z3 functionality <https://z3prover.github.io/api/html/namespacez3py.html>

This is a shim file to enable the use of cvc5 and vampire as default solvers.
This is controlled by setting the environment variable KNUCKLE_SOLVER to "cvc5" or "vampire" before importing knuckledragger.
"""

import functools
import os
import sys
import weakref
from . import config
from typing import TypeAlias, Optional, Sequence, TypeGuard

Z3SOLVER = "z3"
CVC5SOLVER = "cvc5"
VAMPIRESOLVER = "vampire"
solver = os.getenv("KNUCKLE_SOLVER")


def _all_subclasses(cls):
    seen = []
    stack = list(cls.__subclasses__())
    while stack:
        sub = stack.pop()
        if sub not in seen:
            seen.append(sub)
            stack.extend(sub.__subclasses__())
    return seen


def _install_z3_caches(z3_pkg):
    """Cache immutable Z3 sort, declaration, and AST-id metadata per wrapper/Context.

    Avoids repeated ctypes calls and transient SortRef allocations inside Z3Py
    (e.g., BoolSort(ctx), expr.sort(), FuncDeclRef.domain(i), AstRef.get_id()).
    Sorts are interned per Context via WeakValueDictionary so distinct contexts
    stay isolated and dynamically created sorts can still be garbage-collected.
    """
    z = z3_pkg.z3
    if getattr(z, "_kd_caches_installed", False):
        return
    z._kd_caches_installed = True

    def _sort_cache(ctx):
        cache = getattr(ctx, "_kd_sorts", None)
        if cache is None:
            cache = weakref.WeakValueDictionary()
            ctx._kd_sorts = cache
            ctx._kd_bool_sort = None
            ctx._kd_int_sort = None
            ctx._kd_real_sort = None
        return cache

    _orig_ctx_del = z.Context.__del__

    def _ctx_del(self):
        self._kd_bool_sort = None
        self._kd_int_sort = None
        self._kd_real_sort = None
        cache = getattr(self, "_kd_sorts", None)
        if cache is not None:
            cache.clear()
            self._kd_sorts = None
        _orig_ctx_del(self)

    z.Context.__del__ = _ctx_del

    # Cache scalar sorts per Context (skip if Z3Py already caches them natively).
    if not hasattr(z.ExprRef, "_sort"):

        @functools.wraps(z.BoolSort)
        def _bool_sort(ctx=None):
            ctx = z._get_ctx(ctx)
            s = getattr(ctx, "_kd_bool_sort", None)
            if s is None:
                cache = _sort_cache(ctx)
                raw = z.Z3_mk_bool_sort(ctx.ref())
                s = cache.get(raw.value)
                if s is None:
                    s = z.BoolSortRef(raw, ctx)
                    s._kd_kind = z.Z3_BOOL_SORT
                    cache[raw.value] = s
                ctx._kd_bool_sort = s
            return s

        @functools.wraps(z.IntSort)
        def _int_sort(ctx=None):
            ctx = z._get_ctx(ctx)
            s = getattr(ctx, "_kd_int_sort", None)
            if s is None:
                cache = _sort_cache(ctx)
                raw = z.Z3_mk_int_sort(ctx.ref())
                s = cache.get(raw.value)
                if s is None:
                    s = z.ArithSortRef(raw, ctx)
                    s._kd_kind = z.Z3_INT_SORT
                    cache[raw.value] = s
                ctx._kd_int_sort = s
            return s

        @functools.wraps(z.RealSort)
        def _real_sort(ctx=None):
            ctx = z._get_ctx(ctx)
            s = getattr(ctx, "_kd_real_sort", None)
            if s is None:
                cache = _sort_cache(ctx)
                raw = z.Z3_mk_real_sort(ctx.ref())
                s = cache.get(raw.value)
                if s is None:
                    s = z.ArithSortRef(raw, ctx)
                    s._kd_kind = z.Z3_REAL_SORT
                    cache[raw.value] = s
                ctx._kd_real_sort = s
            return s

        z.BoolSort = z3_pkg.BoolSort = _bool_sort
        z.IntSort = z3_pkg.IntSort = _int_sort
        z.RealSort = z3_pkg.RealSort = _real_sort

        _orig_to_sort_ref = z._to_sort_ref

        def _to_sort_ref(s, ctx):
            if isinstance(s, z.Sort):
                cache = _sort_cache(ctx)
                res = cache.get(s.value)
                if res is not None:
                    return res
                res = _orig_to_sort_ref(s, ctx)
                cache[s.value] = res
                return res
            return _orig_to_sort_ref(s, ctx)

        z._to_sort_ref = _to_sort_ref

        z.SortRef._kd_kind = None
        _orig_sort_kind = z.SortRef.kind

        @functools.wraps(_orig_sort_kind)
        def _sort_kind(self):
            k = self._kd_kind
            if k is None:
                k = _orig_sort_kind(self)
                self._kd_kind = k
            return k

        z.SortRef.kind = _sort_kind

        _orig_ast_eq = z.AstRef.eq

        def _ast_eq(self, other):
            if self is other:
                return True
            return _orig_ast_eq(self, other)

        z.AstRef.eq = _ast_eq

        _orig_sort_eq = z.SortRef.__eq__

        def _sort_eq(self, other):
            if self is other:
                return True
            return _orig_sort_eq(self, other)

        z.SortRef.__eq__ = _sort_eq

        _orig_sort_ne = z.SortRef.__ne__

        def _sort_ne(self, other):
            if self is other:
                return False
            return _orig_sort_ne(self, other)

        z.SortRef.__ne__ = _sort_ne

        # Cache ExprRef.sort() across ExprRef and every subclass that overrides it.
        z.ExprRef._kd_sort = None

        def _wrap_expr_sort(orig_sort):
            @functools.wraps(orig_sort)
            def sort(self):
                sr = self._kd_sort
                if sr is None:
                    raw = z.Z3_get_sort(self.ctx_ref(), self.as_ast())
                    cache = _sort_cache(self.ctx)
                    sr = cache.get(raw.value)
                    if sr is None:
                        sr = orig_sort(self)
                        cache[raw.value] = sr
                    self._kd_sort = sr
                return sr

            return sort

        z.ExprRef.sort = _wrap_expr_sort(z.ExprRef.sort)
        z.BoolRef.sort = lambda self: _bool_sort(self.ctx)

        def _quant_sort(self):
            sr = self._kd_sort
            if sr is None:
                sr = (
                    z._sort(self.ctx, self.as_ast())
                    if self.is_lambda()
                    else _bool_sort(self.ctx)
                )
                self._kd_sort = sr
            return sr

        z.QuantifierRef.sort = _quant_sort

        for sub in _all_subclasses(z.ExprRef):
            if sub in (z.BoolRef, z.QuantifierRef):
                continue
            if "sort" in sub.__dict__:
                sub.sort = _wrap_expr_sort(sub.__dict__["sort"])

        def _check_same_sort(a, b, ctx=None):
            if not isinstance(a, z.ExprRef) or not isinstance(b, z.ExprRef):
                return False
            if a.ctx is not b.ctx:
                return False
            sa = a.sort()
            sb = b.sort()
            return sa is sb or sa.eq(sb)

        z._check_same_sort = _check_same_sort

        # Cache ArraySortRef domain/range.
        z.ArraySortRef._kd_domain = None
        z.ArraySortRef._kd_domains_n = None
        z.ArraySortRef._kd_range = None
        _orig_arr_dom = z.ArraySortRef.domain
        _orig_arr_dom_n = z.ArraySortRef.domain_n
        _orig_arr_rng = z.ArraySortRef.range

        def _arr_domain(self):
            d = self._kd_domain
            if d is None:
                d = _orig_arr_dom(self)
                self._kd_domain = d
            return d

        def _arr_domain_n(self, i):
            dn = self._kd_domains_n
            if dn is None:
                dn = {}
                self._kd_domains_n = dn
            d = dn.get(i)
            if d is None:
                d = _orig_arr_dom_n(self, i)
                dn[i] = d
            return d

        def _arr_range(self):
            r = self._kd_range
            if r is None:
                r = _orig_arr_rng(self)
                self._kd_range = r
            return r

        z.ArraySortRef.domain = _arr_domain
        z.ArraySortRef.domain_n = _arr_domain_n
        z.ArraySortRef.range = _arr_range

    # Cache AstRef.get_id() lazily across AstRef and all subclasses.
    if not hasattr(z.AstRef, "_id"):
        for sub in _all_subclasses(z.AstRef):
            if "get_id" in sub.__dict__:
                delattr(sub, "get_id")
        z.AstRef._kd_id = None
        _orig_get_id = z.AstRef.get_id

        @functools.wraps(_orig_get_id)
        def _get_id(self):
            i = self._kd_id
            if i is None:
                i = _orig_get_id(self)
                self._kd_id = i
            return i

        z.AstRef.get_id = _get_id

    # Cache FuncDeclRef arity, domain(i), and range().
    if not hasattr(z.FuncDeclRef, "_domains"):
        z.FuncDeclRef._kd_arity = None
        z.FuncDeclRef._kd_domains = None
        z.FuncDeclRef._kd_range = None
        _orig_arity = z.FuncDeclRef.arity
        _orig_domain = z.FuncDeclRef.domain
        _orig_range = z.FuncDeclRef.range

        @functools.wraps(_orig_arity)
        def _fd_arity(self):
            a = self._kd_arity
            if a is None:
                a = _orig_arity(self)
                self._kd_arity = a
            return a

        @functools.wraps(_orig_domain)
        def _fd_domain(self, i):
            d = self._kd_domains
            if d is None:
                d = {}
                self._kd_domains = d
            sr = d.get(i)
            if sr is None:
                sr = _orig_domain(self, i)
                d[i] = sr
            return sr

        @functools.wraps(_orig_range)
        def _fd_range(self):
            r = self._kd_range
            if r is None:
                r = _orig_range(self)
                self._kd_range = r
            return r

        z.FuncDeclRef.arity = _fd_arity
        z.FuncDeclRef.domain = _fd_domain
        z.FuncDeclRef.range = _fd_range


if solver is None or solver == Z3SOLVER:
    solver = "z3"
    import z3

    _install_z3_caches(z3)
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
    import z3

    _install_z3_caches(z3)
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
