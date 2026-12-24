import inspect

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import seq

Int = smt.IntSort()

LEMMAS = [
    seq.contains_iff,
    seq.any_map_iff,
    seq.all_map_iff,
    seq.map_id,
    seq.map_map,
    seq.map_append,
    seq.length_map,
    seq.nth_map,
    seq.map_congr,
    seq.foldl_append,
    seq.foldl_map,
    seq.filter_nil,
    seq.filter_append,
    seq.filter_cons,
    seq.length_filter_le,
    seq.contains_filter,
    seq.all_filter,
    seq.filter_filter,
    seq.filter_map,
]


@pytest.mark.parametrize(
    "T",
    [
        smt.BoolSort(),
        smt.BitVecSort(1),
        smt.BitVecSort(8),
        smt.RealSort(),
        smt.Float32(),
        smt.CharSort(),
        smt.StringSort(),
        smt.SeqSort(Int),
        smt.ArraySort(Int, Int),
        kd.TupleSort(smt.BitVecSort(8), Int),
        kd.OptionSort(Int),
        smt.DeclareSort("SeqElement"),
    ],
    ids=str,
)
def test_lemmas_at_sort(T):
    # A proof that works at one sort can time out at another
    for lemma in LEMMAS:
        n = len(inspect.signature(lemma).parameters)
        for sorts in {(T,) * n, (T, *[Int] * (n - 1)), (*[Int] * (n - 1), T)}:
            assert isinstance(lemma(*sorts), kd.Proof)


# If this passes, z3 is fixed: add the sort to the list above and remove the note in the docs of `seq`
@pytest.mark.xfail(strict=True, raises=ValueError, reason="z3 loops, issue #353")
def test_contains_at_rounding_mode():
    seq.contains_iff(smt.RNE().sort())


def test_lemmas_are_cached():
    assert seq.filter_append(Int) is seq.filter_append(smt.IntSort())
