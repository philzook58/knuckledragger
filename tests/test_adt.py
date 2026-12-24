import runpy
from dataclasses import dataclass
from pathlib import Path
from typing import Annotated, Callable

import pytest

import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.adt import sort_of
from kdrag.contrib.reflect2 import reflect

BV8 = smt.BitVecSort(8)


@dataclass(frozen=True)
class AdtApp:
    f: "AdtTerm"
    arg: "AdtTerm"


@dataclass(frozen=True)
class AdtLam:
    body: "AdtTerm"


@dataclass(frozen=True)
class AdtVar:
    name: int


type AdtTerm = AdtApp | AdtLam | AdtVar


def test_datatype():
    T = sort_of(AdtTerm)  # before any `reflect`
    names = [T.constructor(i).name() for i in range(T.num_constructors())]
    assert names == ["AdtApp", "AdtLam", "AdtVar"]
    kd.prove(T.AdtLam(T.AdtVar(3)).AdtLam_body == T.AdtVar(3))

    def swap_adt(t):
        match t:
            case AdtApp():
                return t
            case AdtLam(b):
                return AdtApp(b, b)
            case AdtVar(name=n):
                return AdtLam(AdtVar(n))
            case _:
                raise ValueError(t)

    # The type and its sort are interchangeable
    by_type, by_sort = reflect(AdtTerm, AdtTerm)(swap_adt), reflect(T, T)(swap_adt)
    assert by_type.defn.thm.eq(by_sort.defn.thm)
    assert "undef" not in str(by_type.defn)  # the match is exhaustive
    for t in [AdtVar(1), AdtLam(AdtVar(1)), AdtApp(AdtVar(1), AdtVar(2))]:
        assert by_type.agrees(t)


@dataclass(frozen=True)
class AdtCpu:
    pc: Annotated[int, BV8]
    regs: dict[int, Annotated[int, BV8]]


type AdtCpuState = AdtCpu
type AdtByte = Annotated[int, BV8]


def test_annotated_and_record():
    S = sort_of(AdtCpuState)
    assert [S.accessor(0, i).range() for i in range(2)] == [
        BV8,
        smt.ArraySort(smt.IntSort(), BV8),
    ]

    @reflect(AdtCpuState, AdtByte, Annotated[int, BV8], AdtCpuState)
    def jump_adt(s, a, b):
        return AdtCpu(regs=s.regs, pc=a + b)

    assert [jump_adt.domain(i) for i in range(3)] == [S, BV8, BV8]
    s = smt.Const("s", S)
    a, b = smt.BitVecs("a b", 8)
    kd.prove(
        smt.ForAll([s, a, b], jump_adt(s, a, b).AdtCpu_pc == b + a), by=[jump_adt.defn]
    )


def test_fields():
    P = kd.Struct("AdtPlainStruct", ("x", smt.IntSort()))

    def typo_adt(s):
        return s.oops

    for S in [AdtCpuState, P]:
        with pytest.raises(SyntaxError):
            reflect(S, int)(typo_adt)
    with pytest.raises(SyntaxError, match="`match` on this AdtTerm"):

        @reflect(AdtTerm, int)
        def partial_adt(t):
            return t.name


def test_nested_patterns():
    @reflect(AdtTerm, AdtTerm)
    def beta_adt(t):
        match t:
            case AdtApp(AdtLam(AdtVar(0)), a):
                return beta_adt(a)
            case AdtApp(f, arg=a):
                return AdtApp(beta_adt(f), beta_adt(a))
            case AdtLam(b):
                u = AdtLam(beta_adt(b))  # the only datatype with this class
                return u
        return t

    v, one = AdtLam(AdtVar(0)), AdtVar(1)
    for t in [one, v, AdtApp(v, one), AdtApp(one, AdtApp(v, AdtLam(one)))]:
        assert beta_adt.agrees(t)
    assert beta_adt(AdtApp(v, AdtApp(v, one))) == one


@dataclass(frozen=True)
class AdtRose:
    kids: "list[AdtTree]"
    names: dict[str, "AdtTree"]


type AdtTree = AdtRose | AdtVar


def test_itself_in_a_list():
    T = sort_of(AdtTree)
    assert T.accessor(0, 0).range() == smt.SeqSort(T)
    assert T.accessor(0, 1).range() == smt.ArraySort(smt.StringSort(), T)


@dataclass(frozen=True)
class AdtZero:
    pass


@dataclass(frozen=True)
class AdtSuccOdd:
    pred: "AdtOdd"


@dataclass(frozen=True)
class AdtSuccEven:
    pred: "AdtEven"


@dataclass(frozen=True)
class AdtMaybe:
    next: "tuple[int, AdtChain]"


@dataclass(frozen=True)
class AdtNoPos:
    f: "Callable[[AdtNeg], int]"


@dataclass(frozen=True, eq=False)
class AdtById:
    x: int


type AdtEven = AdtZero | AdtSuccOdd
type AdtOdd = AdtSuccEven
type AdtChain = AdtMaybe
type AdtNeg = AdtNoPos | AdtZero
type AdtList = list[AdtList]
type AdtMixed = AdtZero | int
type AdtNested = AdtZero | AdtTerm
type AdtIds = AdtById
type AdtGeneric[X] = AdtZero | X


@pytest.mark.parametrize(
    "t, error, match",
    [
        (AdtZero, TypeError, "needs a named union"),
        (AdtMixed, TypeError, "cannot also have"),
        (AdtNested, TypeError, "cannot also have"),
        (AdtIds, TypeError, "does not compare"),
        (int | None, NotImplementedError, "not a named union"),
        (AdtZero | AdtVar, NotImplementedError, "not a named union"),
        (AdtEven, NotImplementedError, "contains itself"),
        (AdtChain, NotImplementedError, "contains itself"),
        (AdtList, NotImplementedError, "contains itself"),
        (AdtGeneric, NotImplementedError, "generic"),
        (AdtNeg, smt.Z3Exception, "co-variant"),
    ],
)
def test_refused(t, error, match):
    for _ in range(2):  # a failure leaves nothing behind
        with pytest.raises(error, match=match):
            sort_of(t)


type AdtSmall = AdtVar | AdtZero


def test_class_in_two_unions():
    T, S = sort_of(AdtTerm), sort_of(AdtSmall)

    @reflect(AdtSmall, AdtTerm)
    def grow_adt(s):
        match s:
            case AdtVar(n):
                return AdtVar(n)
            case _:
                return AdtLam(AdtVar(0))

    assert (grow_adt.domain(0), grow_adt.range()) == (S, T)
    assert grow_adt.agrees(AdtVar(1)) and grow_adt.agrees(AdtZero())

    with pytest.raises(SyntaxError, match="annotate the variable"):

        @reflect(int, AdtTerm)
        def unclear_adt(n):
            v = AdtVar(n)
            return v

    @reflect(int, AdtTerm)
    def clear_adt(n):
        v: AdtTerm = AdtVar(n)
        w = AdtLam(v)  # only in one
        return w

    assert clear_adt.agrees(1)
    with pytest.raises(TypeError, match="not a value"):
        grow_adt.term(AdtLam(AdtVar(1)))


def test_example():
    root = Path(__file__).parents[1]
    runpy.run_path(str(root / "examples" / "dataclass_sorts" / "simp.py"))
