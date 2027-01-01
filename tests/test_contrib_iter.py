import itertools

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import iter as it

Int = smt.IntSort()
SORTS = [
    smt.BoolSort(),
    smt.BitVecSort(8),
    smt.RealSort(),
    smt.SeqSort(Int),
    smt.ArraySort(Int, Int),
    kd.TupleSort(smt.BitVecSort(8), Int),
    smt.DeclareSort("IterSort"),
]


@pytest.mark.parametrize("T", SORTS, ids=str)
def test_nth_eq_of_bisim_at_sort(T):
    # A proof that works at one sort can time out at another
    for sorts in itertools.product([T, Int], repeat=3):
        assert isinstance(it.nth_eq_of_bisim(*sorts), kd.Proof)


def test_not_a_bisimulation():
    """The states stay equal, but the items differ"""
    x, y = smt.Ints("x y")
    p, q = smt.Lambda(x, it.some(x, x + 1)), smt.Lambda(x, it.some(x + 1, x + 1))
    with pytest.raises(kd.kernel.LemmaError, match="countermodel"):
        kd.prove(it.is_bisim(p, q, smt.Lambda([x, y], x == y)))
