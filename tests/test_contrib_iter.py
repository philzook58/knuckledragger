import pytest

import kdrag as kd
from kdrag import smt
from kdrag.contrib import iter as it

Int = smt.IntSort()
n, k, x = smt.Ints("n k x")


@pytest.mark.parametrize(
    "T",
    [
        smt.BoolSort(),
        smt.BitVecSort(8),
        smt.RealSort(),
        smt.StringSort(),
        smt.SeqSort(Int),
        smt.ArraySort(Int, Int),
        kd.TupleSort(smt.BitVecSort(8), Int),
        smt.DeclareSort("IterElement"),
    ],
    ids=str,
)
def test_lemmas_at_sort(T):
    # A proof that works at one sort can time out at another
    S = it.SeqIter(T)
    lemmas = [
        it.nth_eq_of_bisim(S, S),
        it.nth_iter(T),
        it.fold_iter(T, T),
        it.fold_iter(T, Int),
        it.map_map(S, T, T),
        it.map_map(S, Int, T),
        it.map_map(it.Map(S, T), T, Int),
    ]
    assert all(isinstance(lemma, kd.Proof) for lemma in lemmas)


def test_any_iterator():
    """`map_map` needs no definition of `next`"""
    A, S = smt.DeclareSort("IterA"), smt.DeclareSort("IterS")
    s = smt.Const("s", S)
    it.next.declare(S, it.some(smt.Const("a", A), s).sort())
    assert it.iter(s).eq(s) and it.item_sort(S) == A
    it.map_map(S, Int, smt.BoolSort())


def test_nth():
    xs = it.iter(smt.Unit(smt.IntVal(5)) + smt.Unit(smt.IntVal(7)))
    O = kd.OptionSort(Int)
    by = [it.nth_iter(Int)]
    kd.prove(smt.Eq(it.nth(xs, 1), O.Some(7)), by=by)
    kd.prove(smt.Eq(it.nth(xs, 2), O.None_), by=by)


def test_coinduct_hyps():
    """`map` over a sequence is the iterator of any sequence that has the mapped elements"""
    xs, ys = smt.Consts("xs ys", smt.SeqSort(Int))
    f, i, j = smt.Const("f", smt.ArraySort(Int, Int)), smt.Int("i"), smt.Int("j")
    S = it.SeqIter(Int)
    same = smt.ForAll([j], j >= 0, j < smt.Length(xs), smt.Eq(ys[j], f[xs[j]]))
    hyps = [i >= 0, smt.Eq(smt.Length(xs), smt.Length(ys)), same]
    pf = it.coinduct([xs, ys, f, i], it.map(f, S(xs, i)), S(ys, i), hyps=hyps)
    assert isinstance(pf, kd.Proof)


def test_different_items():
    succ = smt.Lambda(x, x + 1)
    with pytest.raises((kd.kernel.LemmaError, TimeoutError)):
        it.coinduct([n], it.map(succ, it.count(n)), it.count(n))


def test_not_iterable():
    with pytest.raises(TypeError, match="Int is not iterable"):
        it.iter(n)
    with pytest.raises(NotImplementedError, match="No implementation of next"):
        it.next(n)
