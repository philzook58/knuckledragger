import functools
import kdrag.smt as smt
from kdrag.smt import And, Const, Consts, ForAll, FullSet, RealSort, SetSort  # noqa: F401
import kdrag as kd
from kdrag import Struct, define, prove
import kdrag.contrib.junk_drawer.theories.set as set_


@functools.cache
def Filter(T: smt.SortRef):
    """
    A sort generic filter over sets of type T.

    >>> Filter(RealSort())
    Filter_Real
    """
    dt = Struct(f"Filter_{T}", ("sets", SetSort(SetSort(T))))
    kd.notation.call.register(dt, lambda F, A: dt.sets(F)[A])
    return dt


@functools.cache
def is_filter(T: smt.SortRef) -> smt.FuncDeclRef:
    """
    Is a value of `Filter(T)` closed under supersets and intersections?

    >>> is_filter(RealSort())
    Filter_Real.wf
    """
    dt = Filter(T)
    A, B = Consts("A B", SetSort(T))
    F = Const("F", dt)
    return define(
        dt.sexpr() + ".wf",
        [F],
        And(
            F(FullSet(T)),
            ForAll([A, B], F(A), A <= B, F(B)),
            ForAll([A, B], F(A), F(B), F(A & B)),
        ),
    )


class FilterMod:
    """
    A module encapsulating filter theory over sets of type T.

    >>> FilterMod(RealSort()).filter_full
    |= ForAll(F, Implies(Filter_Real.wf(F), sets(F)[K(Real, True)]))
    """

    def __init__(self, T: smt.SortRef):
        self.T = T
        self.S = Filter(T)
        F = Const("F", self.S)
        set_.Set(T)
        wf = is_filter(T)
        A, B = Consts("A B", SetSort(T))
        self.filter_full = prove(ForAll([F], wf(F), F(FullSet(T))), unfold=1)
        self.filter_mono = prove(
            ForAll([F], wf(F), ForAll([A, B], F(A), A <= B, F(B))), unfold=1
        )
        self.filter_inter = prove(
            ForAll([F], wf(F), ForAll([A, B], F(A), F(B), F(A & B))), unfold=1
        )

    # @functools,cached_property
