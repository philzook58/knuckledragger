"""
Knuckledragger is an attempt at creating a down to earth,
highly automated interactive proof assistant in python.
It is not attempting to be the most interesting, expressive,
or flexible logic in the world.

The goal is to support applications like software/hardware verification,
calculus, equational reasoning, and numerical bounds.
"""

from . import smt
from . import kernel
from . import notation
from . import utils
from . import datatype
from . import rewrite
from . import tactics
from . import reflect
import functools
import re
from .parsers import microlean
from .printers.pretty import pretty_expr, register_infix
import typing


Proof = kernel.Proof


prove = tactics.prove
exact = tactics.exact
vprove = tactics.vprove

axiom = kernel.axiom


define = kernel.define


trigger = kernel.trigger


def define_const(name: str, body: smt.ExprRef) -> smt.ExprRef:
    """
    Define a constant expression with a `.defn` proof of its definition.

    >>> x = define_const("define_const_example", smt.IntVal(42))
    >>> x
    define_const_example
    >>> rewrite.unfold(x)
    42
    """
    return kernel.define(name, [], body)()



QImplies = notation.QImplies

QForAll = notation.QForAll

QExists = notation.QExists


cond = notation.cond


Inductive = kernel.Inductive


Struct = datatype.Struct


NewType = datatype.NewType


InductiveRel = datatype.InductiveRel


Enum = datatype.Enum


Lemma = tactics.Lemma
Theorem = tactics.Theorem
Fun = tactics.Fun
PTheorem = tactics.PTheorem

simp = rewrite.simp
full_simp = rewrite.full_simp

search = utils.search


def suggest(thm: smt.BoolRef, k=10, cutoff=0.5, check=3, timeout=30, budget=0.1) -> None:
    """Print library lemmas likely to help prove the theorem."""
    print(
        utils.suggest(thm, k=k, cutoff=cutoff, check=check, timeout=timeout, budget=budget)
    )


lean = microlean.lean
inductive = microlean.inductive
ldefine = microlean.define

# TODO: Remove this
R = smt.RealSort()
RPosP = smt.Lambda([smt.Real("x")], smt.Real("x") > 0)

Z = smt.IntSort()
RSeq = smt.ArraySort(Z, R)
RFun = smt.ArraySort(R, R)
ZSeq = smt.ArraySort(Z, Z)


IntSet = smt.FullSet(smt.IntSort())
BoolSet = smt.FullSet(smt.BoolSort())
IntP = IntSet
BoolP = BoolSet


def seq(*args):
    """
    Helper to construct sequences.
    >>> seq(1, 2, 3)
    Concat(Unit(1), Concat(Unit(2), Unit(3)))
    >>> seq(1)
    Unit(1)
    """
    if len(args) == 0:
        raise ValueError(
            "seq() requires at least one argument. use smt.Empty(sort) instead."
        )
    elif len(args) == 1:
        return smt.Unit(smt._py2expr(args[0]))
    else:
        return smt.Concat(*[smt.Unit(smt._py2expr(a)) for a in args])


def SeqStore(s: smt.SeqRef, i: smt.ExprRef, v: smt.ExprRef) -> smt.SeqRef:
    """
    >>> _ = prove(SeqStore(seq(1,2,3), 2, 42) == seq(1,2,42))
    >>> _ = prove(SeqStore(seq(1,2,3), 0, 42) == seq(42,2,3))
    """
    i = smt._py2expr(i)
    v = smt._py2expr(v)
    # Check if we've gone off the end?
    return smt.Concat(
        smt.Extract(s, 0, i),
        smt.Unit(v),
        smt.Extract(s, i + 1, smt.Length(s) - (i + 1)),
    )


def Vec(n: smt.ArithRef | int, A: smt.SortRef) -> smt.QuantifierRef:
    l = smt.Const("l", smt.SeqSort(A))
    if isinstance(A, smt.SortRef):
        return smt.Lambda([l], smt.Length(l) == n)
    else:
        # TODO: If A is a subsort
        # x = smt.Const("x", A)
        # return smt.Lambda([l], smt.And(smt.Length(l) == a, smt.ForAll([x], smt.Contains(l,x))))
        raise TypeError("A must be a SortRef")


def Tail(s: smt.SeqRef):
    """
    >>> x = smt.Const("x", smt.SeqSort(smt.BoolSort()))
    >>> Tail(x)
    seq.extract(x, 1, Length(x) - 1)
    """
    return smt.SubSeq(s, 1, smt.Length(s) - 1)


def Head(s: smt.SeqRef):
    """
    >>> x = smt.Const("x", smt.SeqSort(smt.BoolSort()))
    >>> Head(x)
    Nth(x, 0)
    >>> prove(smt.Implies(smt.Length(x) > 0, smt.Concat([smt.Unit(Head(x)), Tail(x)]) == x))
    |= Implies(Length(x) > 0,
        Concat(Unit(Nth(x, 0)),
                seq.extract(x, 1, Length(x) - 1)) ==
        x)
    """
    return s[0]


Unit = Inductive("Unit")
Unit.declare("tt")
Unit = Unit.create()


def UnitSort() -> smt.DatatypeSortRef:
    global Unit
    assert isinstance(Unit, smt.DatatypeSortRef)
    return Unit


def Pf(p: smt.BoolRef) -> smt.QuantifierRef:
    """
    >>> Pf(smt.Int("x") > 0)
    Lambda(pf!..., x > 0)
    """
    pf = smt.FreshConst(Unit, prefix="pf")
    return smt.Lambda([pf], p)


_i = smt.Int("i")
NatP = smt.Lambda([_i], _i >= 0)
"""Predicate for natural numbers"""


def FinP(n: smt.ExprRef | int) -> smt.QuantifierRef:
    """
    Predicate for finite index less than n

    >>> FinP(3)
    Lambda(i, And(i >= 0, i < 3))
    >>> x = smt.Const("x", FinP(3)) # Predicate defined constants have predicate auto inserted in quantifiers
    >>> prove(smt.ForAll([x], x < 4))
    |= ForAll(x, Implies(And(x >= 0, x < 3), x < 4))
    """
    i = smt.Int("i")
    return smt.Lambda([i], smt.And(i >= 0, i < n))


Nat = Inductive("Nat")
Nat.declare("Z")
Nat.declare("S", ("pred", Nat))
Nat = Nat.create()


def NatSort() -> smt.DatatypeSortRef:
    global Nat
    assert isinstance(Nat, smt.DatatypeSortRef)
    return Nat


# A user sort with one of these names could be taken for a builtin one
_BUILTIN = r"(Array|BitVec|Bool|Int|List|Option|Real|Seq|String|Tuple)\d*"


def _sort_name(s: smt.SortRef) -> str:
    """
    A name for `s` as a parameter of another sort. Unlike `s.name()` it tells `Seq(Int)` from `Seq(Bool)`.
    It is made of letters, digits and underscores. A user's name that is not a plain word gets
    its length in front, so that `(A_B, C)` and `(A, B_C)` get different names.

    >>> _sort_name(smt.SeqSort(smt.BitVecSort(8)))
    'Seq_BitVec8'
    >>> _sort_name(smt.ArraySort(smt.IntSort(), smt.IntSort(), smt.BoolSort()))
    'Array3_Int_Int_Bool'
    >>> _sort_name(smt.DeclareSort("A_B"))
    '3_A_B'
    """
    if isinstance(s, smt.BitVecSortRef):
        return f"BitVec{s.size()}"
    elif isinstance(s, smt.SeqSortRef) and not s.is_string():
        return "Seq_" + _sort_name(s.basis())
    elif isinstance(s, smt.ArraySortRef):
        args = [*smt.domains(s), s.range()]
        # Only the usual two arguments go without a number
        name = "Array" if len(args) == 2 else f"Array{len(args)}"
        return "_".join([name, *map(_sort_name, args)])
    elif isinstance(s, smt.DatatypeSortRef) or type(s) is smt.SortRef:
        name = s.name()
        if _is_generic(s):
            return name
        plain = re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name)
        if plain and not re.fullmatch(_BUILTIN, name):
            return name
        return f"{len(name)}_{name}"
    else:
        return re.sub(r"\W+", "_", s.sexpr()).strip("_")


def _is_generic(s: smt.SortRef) -> bool:
    """Was `s` made by `TupleSort`, `ListSort` or `OptionSort`? Then its name spells out its fields."""
    if not isinstance(s, smt.DatatypeSortRef):
        return False
    if not re.match(r"(List|Option|Tuple\d+)(_|$)", s.name()):
        return False
    fields = [
        s.accessor(i, j).range()
        for i in range(s.num_constructors())
        for j in range(s.constructor(i).arity())
    ]
    args = [_sort_name(field) for field in fields if field != s]
    heads = ["List", "Option", f"Tuple{len(args)}"]
    return s.name() in ["_".join([head, *args]) for head in heads]


@functools.cache
def ListSort(Elt: smt.SortRef) -> smt.DatatypeSortRef:
    """
    >>> ListSort(smt.IntSort())
    List_Int...
    """
    T = Inductive("List_" + _sort_name(Elt))
    T.declare("Nil")
    T.declare("Cons", ("head", Elt), ("tail", T))
    return T.create()


def list(*args: smt.ExprRef) -> smt.DatatypeRef:
    """
    Helper to construct List values

    >>> list(1, 2, 3)
    Cons(1, Cons(2, Cons(3, Nil)))
    """
    if len(args) == 0:
        raise ValueError("list() requires at least one argument")
    LT = ListSort(smt._py2expr(args[0]).sort())
    acc = LT.Nil
    for a in reversed(args):
        acc = LT.Cons(a, acc)
    return acc


@functools.cache
def OptionSort(T: smt.SortRef) -> smt.DatatypeSortRef:
    """
    Define an Option type for a given type T

    >>> OInt = OptionSort(smt.IntSort())
    >>> OInt.Some(1)
    Some(1)
    >>> OInt.None_
    None_
    >>> OInt.Some(1).val
    val(Some(1))
    """
    Option = Inductive("Option_" + _sort_name(T))
    Option.declare("None_")
    Option.declare("Some", ("val", T))
    return Option.create()


# I guess I could make this a SortDispatch for regularity. I just don't see why I'd need to overload in any way but the default
def Some(x: smt.ExprRef) -> smt.DatatypeRef:
    """
    Helper to create Option values

    >>> Some(42)
    Some(42)
    >>> Some(42).sort()
    Option_Int
    """
    x = smt._py2expr(x)
    return OptionSort(x.sort()).Some(x)


@functools.cache
def TupleSort(*elts: smt.SortRef) -> smt.DatatypeSortRef:
    """
    Define a Tuple type for given element types

    >>> T = TupleSort(smt.IntSort(), smt.BoolSort())
    >>> t = T(42, True)
    >>> t
    Tuple2_Int_Bool(42, True)
    >>> t._0
    _0(Tuple2_Int_Bool(42, True))
    >>> t._1
    _1(Tuple2_Int_Bool(42, True))
    >>> TupleSort(smt.SeqSort(smt.IntSort()), smt.BitVecSort(8))
    Tuple2_Seq_Int_BitVec8
    >>> TupleSort(T, smt.IntSort())
    Tuple2_Tuple2_Int_Bool_Int
    """
    # The length tells `((Int, Bool), Int)` from `((Int,), Bool, Int)`
    name = "_".join([f"Tuple{len(elts)}", *map(_sort_name, elts)])
    Tuple = Inductive(name)
    Tuple.declare(name, *[(f"_{i}", elt) for i, elt in enumerate(elts)])
    return Tuple.create()


def tuple_(*args: smt.ExprRef) -> smt.DatatypeRef:
    """
    Helper to create Tuple values

    >>> t = tuple_(42, True)
    >>> t
    Tuple2_Int_Bool(42, True)
    >>> t.sort()
    Tuple2_Int_Bool
    """
    # debatably this should take in a iterator like built in python `tuple`
    args1 = [smt._py2expr(a) for a in args]
    T = TupleSort(*(a.sort() for a in args1))
    return T(*args1)


def is_tuple_sort(s: smt.SortRef) -> bool:
    return (
        isinstance(s, smt.DatatypeSortRef)
        and re.match(r"Tuple\d+(_|$)", s.name()) is not None
    )


def is_tuple(e: smt.ExprRef) -> bool:
    sort = e.sort()
    return isinstance(sort, smt.DatatypeSortRef) and is_tuple_sort(sort)


@functools.cache
def _AStruct(key_types: tuple[tuple[str, smt.SortRef], ...]) -> smt.DatatypeSortRef:
    sort_name = "AStruct_" + "_".join(f"{k}_{v.sexpr()}" for k, v in key_types)
    return Struct(sort_name, *key_types)


def AStruct(**kwargs) -> smt.DatatypeSortRef:
    """
    Build an anonymous struct type with the given key types.
    >>> S = AStruct(a=smt.IntSort(), b=smt.BoolSort())
    >>> s = S(a=42, b=True)
    """
    return _AStruct(tuple(sorted(kwargs.items())))


def astruct(**kwargs) -> smt.DatatypeRef:
    """
    Build an anonymous struct value with the given key values.
    >>> s = astruct(a=42, b=True)
    >>> smt.simplify(s.a)
    42
    """
    key_types = sorted((k, smt._py2expr(v).sort()) for k, v in kwargs.items())
    return _AStruct(tuple(key_types))(**kwargs)


def is_astruct_sort(s: smt.SortRef) -> bool:
    return isinstance(s, smt.DatatypeSortRef) and s.name().startswith("AStruct_")


def is_astruct(e: smt.ExprRef) -> bool:
    sort = e.sort()
    return isinstance(sort, smt.DatatypeSortRef) and is_astruct_sort(sort)


Complex = datatype.Struct("C", ("re", smt.RealSort()), ("im", smt.RealSort()))
ComplexP = smt.FullSet(Complex)


def is_complex(e: smt.ExprRef) -> bool:
    return e.sort() == Complex


z, w, u, z1, z2 = smt.Consts("z w u z1 z2", Complex)
complex_add = notation.add.define([z1, z2], Complex.C(z1.re + z2.re, z1.im + z2.im))
complex_mul = notation.mul.define(
    [z1, z2], Complex.C(z1.re * z2.re - z1.im * z2.im, z1.re * z2.im + z1.im * z2.re)
)
complex_div = notation.div.define(
    [z1, z2],
    Complex.C(
        (z1.re * z2.re + z1.im * z2.im) / (z2.re**2 + z2.im**2),
        (z1.im * z2.re - z1.re * z2.im) / (z2.re**2 + z2.im**2),
    ),
)
J = Complex.C(0, 1)
complex_one = Complex.C(1, 0)


def ComplexSort() -> smt.DatatypeSortRef:
    """
    >>> C = ComplexSort()
    >>> z, w = smt.Consts("z w", C)
    >>> full_simp(J + J)
    C(0, 2)
    >>> full_simp(J * J)
    C(-1, 0)
    >>> full_simp(J / J)
    C(1, 0)
    """
    return Complex


def Id(T: smt.SortRef) -> smt.QuantifierRef:
    """
    >>> Id(smt.IntSort())
    Lambda(x, x)
    """
    x = smt.Const("x", T)
    return smt.Lambda([x], x)


def Undef(sort: smt.SortRef, *args) -> smt.ExprRef:
    """
    Create an "undefined" value possibly dependent on other values.
    You will not be able to prove anything about this value that is not true of any symbol.

    >>> Undef(smt.IntSort())
    undef!...
    >>> x = smt.Const("x", smt.IntSort())
    >>> Undef(smt.IntSort(), x)
    f!...(x)
    """
    if len(args) == 0:
        return smt.FreshConst(sort, prefix="undef")
    else:
        return smt.FreshFunction(*[arg.sort() for arg in args], sort)(*args)


@functools.cache
def guard(T: smt.SortRef):
    T.name()
    cond = smt.Bool("cond")
    x = smt.Const("x", T)
    return define(T.name() + ".guard", [cond, x], smt.If(cond, x, Undef(T, x)))


def Guard(cond: smt.BoolRef, body: smt.ExprRef) -> smt.ExprRef:
    """
    Make a guard over an expression.
    If the condition is true, this is just the expression.
    If the condition is false, this is an unconstrained value of the same sort as the expression.

    >>> x = smt.Real("x")
    >>> Guard(x >= 0, smt.Sqrt(x))
    Real.guard(x >= 0, x**(1/2))
    """
    return guard(body.sort())(cond, body)


def _infer_sort(
    F: smt.FuncRef, sort: typing.Optional[smt.ArraySortRef]
) -> smt.ArraySortRef:
    if sort is not None:
        return sort
    elif smt.is_func(F):
        S = smt.domains(F)[0]
        assert isinstance(S, smt.ArraySortRef) and S.range() == smt.BoolSort(), (
            "sort must be Set(T) for some T"
        )
        return S
    else:
        raise ValueError("sort must be provided for non-function F")


def SetMonotone(F, sort=None):
    """
    >>> ZSet = smt.SetSort(smt.IntSort())
    >>> F = smt.Array("F", ZSet, ZSet)
    >>> SetMonotone(F)
    ForAll([A!..., B!...], Implies(subset(A!..., B!...), subset(F[A!...], F[B!...])))
    """

    SetSort = _infer_sort(F, sort)
    A = smt.FreshConst(SetSort, prefix="A")
    B = smt.FreshConst(SetSort, prefix="B")
    return smt.ForAll([A, B], A <= B, F(A) <= F(B))


def PreFix(F, A):
    return F(A) <= A


def PostFix(F, A):
    return A <= F(A)


def LFP(F, sort=None):
    """
    >>> ZSet = smt.SetSort(smt.IntSort())
    >>> F = smt.Array("F", ZSet, ZSet)
    >>> LFP(F)
    Lambda(x!...,
        ForAll(A!...,
                Implies(subset(F[A!...], A!...), A!...[x!...])))
    """
    SetSort = _infer_sort(F, sort)
    x = smt.FreshConst(SetSort.domain(), prefix="x")
    A = smt.FreshConst(SetSort, prefix="A")
    return smt.Lambda([x], smt.ForAll([A], PreFix(F, A), A[x]))


def GFP(F, sort=None):
    """
    >>> ZSet = smt.SetSort(smt.IntSort())
    >>> F = smt.Array("F", ZSet, ZSet)
    >>> GFP(F)
    Lambda(x!...,
        Exists(A!...,
                And(subset(A!..., F[A!...]), A!...[x!...])))
    """
    SetSort = _infer_sort(F, sort)
    x = smt.FreshConst(SetSort.domain(), prefix="x")
    A = smt.FreshConst(SetSort, prefix="A")
    return smt.Lambda([x], smt.Exists([A], PostFix(F, A), A[x]))


@functools.cache
def trans(step: smt.FuncDeclRef) -> smt.FuncDeclRef:
    """
    The transitive closure of a step function. Takes a function of type `State -> State`
    and returns a function of type `Int, State -> State` where the first argument is the number of steps to take.

    >>> hr = smt.Int("hr")
    >>> clk_step = define("clk_step", [hr], smt.If(hr == 12, 1, hr + 1))
    >>> clk_trans = trans(clk_step)
    >>> full_simp(clk_trans(4, 1))
    5
    >>> full_simp(clk_trans(12, 1))
    1
    >>> full_simp(clk_trans(-3, 42)) # stutters on negative steps
    42
    """
    name = "trans_" + step.name()
    n = smt.Int("n")
    State = step.range()
    st = smt.Const("st", State)
    trans = smt.Function(name, smt.IntSort(), State, State)
    return define(
        "trans_" + step.name(), [n, st], smt.If(n <= 0, st, step(trans(n - 1, st)))
    )


def MetaVar(name: str, sort: smt.SortRef) -> smt.ExprRef:
    """
    A metavariable is just a regular smt constant whose names starts with "?".
    It is not used in the kernel, but certain utility functions may use this property to try
    and find a replacement for the metavariable.

    >>> foo = MetaVar("foo", smt.IntSort())
    >>> foo
    ?foo
    >>> smt.is_const(foo)
    True
    """
    return smt.Const("?" + name, sort)


def is_metavar(c: smt.ExprRef) -> bool:
    """
    >>> assert is_metavar(MetaVar("foo", smt.IntSort()))
    """
    return smt.is_const(c) and c.decl().name().startswith("?")


symdef = reflect.reflect
struct = reflect.struct
# Shortenings
Expr = smt.ExprRef
Sort = smt.SortRef
Decl = smt.FuncDeclRef

add = notation.add
sub = notation.sub
mul = notation.mul
div = notation.div
le = notation.le
lt = notation.lt
ge = notation.ge
gt = notation.gt
eq = notation.eq
ne = notation.ne
and_ = notation.and_
or_ = notation.or_
invert = notation.invert


__all__ = [
    "pretty_expr",
    "register_infix",
    "prove",
    "exact",
    "axiom",
    "define",
    "Proof",
    "QImplies",
    "QForAll",
    "QExists",
    "cond",
    "Struct",
    "NewType",
    "Inductive",
    "Lemma",
    "Theorem",
    "Fun",
    "PTheorem",
    "R",
    "Z",
    "RSeq",
    "RFun",
    "simp",
    "search",
    "suggest",
    "symdef",
]
