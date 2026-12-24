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
    seq.nth_append,
    seq.ext_nth,
    seq.length_enumerate,
    seq.nth_enumerate,
    seq.enumerate_append,
    seq.map_snd_enumerate,
    seq.length_zip,
    seq.nth_zip,
    seq.zip_append,
    seq.zip_cons,
    seq.map_fst_zip,
    seq.map_snd_zip,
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


def test_enumerate_and_zip_agree_with_python():
    Bool = smt.BoolSort()

    def lit(S, values):
        return kd.seq(*values) if values else smt.Empty(smt.SeqSort(S))

    def pairs(S, T, values):
        return lit(kd.TupleSort(S, T), [kd.tuple_(*v) for v in values])

    ints, bools = [7, -2, 7], [True, False, False]
    for m in range(4):
        xs = ints[:m]
        for n in range(4):
            bs = bools[:n]
            numbered = seq.enumerate(lit(Int, xs), n)
            kd.prove(smt.Eq(numbered, pairs(Int, Int, list(enumerate(xs, n)))))
            zipped = seq.zip(lit(Int, xs), lit(Bool, bs))
            kd.prove(
                smt.Eq(zipped, pairs(Int, Bool, list(zip(xs, bs)))),
                by=[seq.zip_decl(Int, Bool).defn],
            )
