import inspect

import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import seq
from kdrag.contrib.wasm import WasmFunction
from kdrag.int import induct_nat

Int = smt.IntSort()
a, x = smt.Ints("a x")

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


def test_range():
    ranges = [[*range(lo, hi)] for lo in range(-3, 4) for hi in range(-3, 9)]
    n, k = smt.Ints("n k")
    length = WasmFunction([n, k], smt.Length(seq.range(n, k)))
    nth = WasmFunction([n, k], seq.range(-3, n)[k])
    assert [length(lo, hi) for lo in range(-3, 4) for hi in range(-3, 9)] == [
        len(r) for r in ranges
    ]
    # Far more numbers than there is stack for if each was a call within the last
    assert length(0, 200_000) == 200_000 and nth(200_000, 150_000) == 149_997


def test_range_proof():
    # Induction one number at a time does not need to know about the halves
    n = smt.Int("n")
    doubled = seq.foldl(smt.Lambda([a, x], a + 2 * x), smt.IntVal(0), seq.range(0, n))

    @kd.Theorem(smt.ForAll([n], n >= 0, doubled == n * (n - 1)))
    def _(l):
        n = l.fix()
        l.intro()
        l.induct(n, using=induct_nat)
        l.auto(by=[seq.length_range(0, 0), seq.range.defn(0, 0)])
        n = l.fix()
        l.intros()
        l.auto(by=[seq.range_split(0, n, n + 1), seq.range.defn(n, n + 1)])
