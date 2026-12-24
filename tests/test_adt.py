import runpy
from dataclasses import InitVar, dataclass, field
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


def test_raise():
    # `test_datatype` has one that cannot be reached
    with pytest.raises(SyntaxError, match="unsupported"):

        @reflect(AdtTerm, AdtTerm)
        def partial_adt(t):
            match t:
                case AdtLam(b):
                    return b
                case _:
                    raise ValueError(t)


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


type AdtMaybeInt = int | None


def test_option_sort():
    T = sort_of(AdtTerm)
    O = kd.OptionSort(T)
    assert sort_of(AdtTerm | None) == sort_of(None | AdtTerm) == O
    assert sort_of(AdtMaybeInt | None) == sort_of(AdtMaybeInt)
    assert sort_of(list[int | None]).basis() == kd.OptionSort(smt.IntSort())

    @reflect(AdtTerm | None, int)
    def name_adt(t):
        match t:
            case AdtVar(n):
                return n
            case None:
                return -1
            case AdtApp(AdtVar(n), _):
                return n
            case AdtApp():
                return 0
            case AdtLam():
                return 0

    v = AdtVar(5)
    for t in [None, v, AdtApp(v, v), AdtApp(AdtLam(v), v), AdtLam(v)]:
        assert name_adt.agrees(t)
    x = smt.Const("x", T)
    kd.prove(name_adt(O.None_) == -1, by=[name_adt.defn])
    kd.prove(name_adt.term(None) == -1, by=[name_adt.defn])
    kd.prove(name_adt(O.Some(T.AdtLam(x))) == 0, by=[name_adt.defn])


MaybeInt = int | None


def _returns(x):
    if x is None:
        return 0
    return x + 1


def _returns_not(x):
    if not (x is not None):
        return 0
    return x + 1


def _default(x):
    if x is None:
        x = 7
    return x + 1


def _and(x):
    if x is not None and x > 3:
        return x
    return 0


def _or(x):
    if x is None or x < 3:
        return 0
    return x


def _expression(x):
    return (0 if x is None else x) + (x * 2 if x is not None else 5)


def _match_rest(x):
    match x:
        case None:
            y = 0
        case n:
            y = n + x
    return y


def _match_value(x):
    match x:
        case 3:
            return 30
        case None:
            return -1
        case _:
            return x


def _match_then_on(x):
    match x:
        case None:
            return 0
    return x


def _set_to_none(x):
    if x is not None and x > 3:
        x = None
    if x is None:
        return -1
    return x


def _nothing_left(x):
    if x is None:
        return 0
    if x is None:
        return 1
    match x:
        case None:
            return 2
        case n:
            return n


@pytest.mark.parametrize(
    "f",
    [
        _returns,
        _returns_not,
        _default,
        _and,
        _or,
        _expression,
        _match_rest,
        _match_value,
        _match_then_on,
        _set_to_none,
        _nothing_left,
    ],
)
def test_narrowing(f):
    g = reflect(MaybeInt, int)(f)
    for x in [None, -1, 0, 3, 4, 7]:
        assert g.agrees(x), x


def test_option_results():
    @reflect(int, MaybeInt)
    def half_adt(n):
        return n // 2 if n % 2 == 0 else None

    @reflect(int, MaybeInt)
    def quarter_adt(n):
        m = half_adt(n)
        if m is not None:
            m = half_adt(m)
        return m

    @reflect(int, AdtTerm | None)
    def var_adt(n):
        if n < 0:
            return None
        t: AdtTerm = AdtVar(n)
        return t if n > 5 else AdtLam(t)

    for n in [-4, 0, 1, 2, 6, 8]:
        assert half_adt.agrees(n) and quarter_adt.agrees(n) and var_adt.agrees(n)


def test_option_in_loops():
    @reflect(list[int], MaybeInt)
    def largest_adt(xs):
        best: int | None = None
        for x in xs:
            if best is None or x > best:
                best = x
        return best

    @reflect(list[int | None], MaybeInt)
    def first_adt(xs):
        found: int | None = None
        for x in xs:
            if x is None:
                continue
            found = x + 1
            break
        return found

    @reflect(MaybeInt, int)
    def count_adt(x):
        n = 0
        while x is not None and n < 9:
            n += 1
            x = x - 1 if x > 0 else None
        return n

    for xs in [[], [3], [1, 5, 2], [-2, -7]]:
        assert largest_adt.agrees(xs)
    for ys in [[], [None], [None, 4, 5], [2, None]]:
        assert first_adt.agrees(ys)
    for x in [None, 0, 3, 20]:
        assert count_adt.agrees(x)


def test_option_errors():
    def unchecked_adt(x):
        return x + 1

    def no_sort_adt(x):
        y = None
        return 0 if y is None else x

    def wrong_adt(x):
        if x is None:
            x = True
        return 0

    with pytest.raises(SyntaxError, match="Option_Int"):
        reflect(MaybeInt, int)(unchecked_adt)
    with pytest.raises(SyntaxError, match="annotate the variable"):
        reflect(int, int)(no_sort_adt)
    with pytest.raises(SyntaxError, match="has sort Bool, expected Int"):
        reflect(MaybeInt, int)(wrong_adt)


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
class AdtNext:
    next: "AdtLinked | None"


@dataclass(frozen=True)
class AdtNoPos:
    f: "Callable[[AdtNeg], int]"


@dataclass(frozen=True, eq=False)
class AdtById:
    x: int


type AdtEven = AdtZero | AdtSuccOdd
type AdtOdd = AdtSuccEven
type AdtChain = AdtMaybe
type AdtLinked = AdtNext
type AdtNeg = AdtNoPos | AdtZero
type AdtList = list[AdtList]
type AdtMixed = AdtZero | int
type AdtNested = AdtZero | AdtTerm
type AdtIds = AdtById
type AdtFamily = AdtParent | AdtChild
type AdtGeneric[X] = AdtZero | X


@pytest.mark.parametrize(
    "t, error, match",
    [
        (AdtZero, TypeError, "needs a named union"),
        (AdtMixed, TypeError, "cannot also have"),
        (AdtNested, TypeError, "cannot also have"),
        (AdtIds, TypeError, "not a plain dataclass"),
        # In Python `case AdtParent()` matches both
        (AdtFamily, TypeError, "inherits from"),
        (int | str, NotImplementedError, "neither"),
        (AdtZero | AdtVar, NotImplementedError, "neither"),
        (AdtZero | AdtVar | None, NotImplementedError, "neither"),
        (AdtLinked, NotImplementedError, "contains itself"),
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


def test_plain_dataclasses():
    @dataclass(order=True)
    class Fine:
        x: int
        y: list[int] = field(default_factory=list, repr=False)

        def double(self):
            return self.x * 2

    type AdtFine = Fine
    assert sort_of(AdtFine).num_constructors() == 1

    @dataclass(frozen=True)
    class KwOnly:
        x: int
        y: int = field(kw_only=True)

    @dataclass(frozen=True)
    class NotCompared:
        x: int = field(compare=False)

    @dataclass(frozen=True)
    class NotTaken:
        x: int = field(init=False, default=1)

    @dataclass(frozen=True)
    class OwnEq:
        x: int

        def __eq__(self, other):
            return True

    @dataclass
    class OwnInit:
        x: int

        def __init__(self, x):
            self.x = x + 1

    @dataclass
    class PostInit:
        x: int

        def __post_init__(self):
            self.x += 1

    @dataclass(frozen=True)
    class Extra:
        x: int
        y: InitVar[int]

    @dataclass(frozen=True)
    class OwnMatch:
        __match_args__ = ("y", "x")
        x: int
        y: int

    @dataclass(frozen=True, match_args=False)
    class NoMatch:
        x: int

    for cls in [
        *(KwOnly, NotCompared, NotTaken, OwnEq, OwnInit, PostInit, Extra),
        *(OwnMatch, NoMatch, AdtById),
    ]:
        type AdtOdd1 = cls
        with pytest.raises(TypeError, match="not a plain dataclass"):
            sort_of(AdtOdd1)


@dataclass(frozen=True)
class AdtParent:
    x: int


@dataclass(frozen=True)
class AdtChild(AdtParent):
    y: int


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
