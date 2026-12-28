"""Datatypes that reach themselves through an older datatype, which z3 does not look into (#407)."""

import pytest

import kdrag as kd
import kdrag.smt as smt

Int, Bool, Ref = smt.IntSort(), smt.BoolSort(), smt.DatatypeSort


def _builder(name, *constructors, ctx=None):
    T = smt.Datatype(name, ctx=ctx)
    for n, fields in enumerate(constructors):
        T.declare(f"c{n}", *fields)
    return T


def _make(name, *constructors):
    return _builder(name, *constructors).create()


def test_z3_proves_false_without_the_check(monkeypatch):
    # If this fails, z3 looks into the fields of older datatypes, and `_check_recursion` may not be needed
    monkeypatch.setattr(smt, "_check_recursion", lambda block: {})
    W = _make("RecUnsoundW", [Ref("RecUnsound")])
    T = _make("RecUnsound", [], [smt.ArraySort(W, Ref("RecUnsound"))])
    # `diag` differs from every `f` at `f` itself, but it is one of them
    w = smt.Const("w", W)
    t = W.c00(w)
    body = smt.If(smt.And(T.is_c1(t), T.c10(t)[w] == T.c0), T.c1(smt.K(W, T.c0)), T.c0)
    diag = kd.define("rec_unsound_diag", [w], body)
    d = W.c0(T.c1(smt.Lambda(w, diag(w))))
    kd.prove(smt.BoolVal(False), by=[diag.defn(d)])


@pytest.mark.parametrize("dom", [lambda t: t, smt.SeqSort, kd.OptionSort])
def test_domain_through_an_older_datatype(dom):
    name = f"RecDomain{dom(Int).name()}"
    W = _make(name + "W", [Ref(name)])
    with pytest.raises(
        ValueError, match=f"{name} is in the domain .* inside .*{name}W"
    ):
        _make(name, [], [smt.ArraySort(Int, dom(W), Int)])


def test_array_in_the_older_datatype():
    W = _make("RecArrayW", [smt.ArraySort(Ref("RecArray"), Bool)])
    with pytest.raises(ValueError, match="in the domain of an array in its own fields"):
        _make("RecArray", [], [W])


def test_tuples_and_sums_can_close_a_cycle():
    for f in (smt.TupleSort, smt.DisjointSum):
        name = "RecClose" + f.__name__
        T = _make(name, [], [smt.ArraySort(Ref(name + "W"), Int)])
        with pytest.raises(ValueError, match="in the domain of an array"):
            f(name + "W", [T])


def test_no_values():
    W = _make("RecEmptyW", [Int, Ref("RecEmpty")])
    with pytest.raises(ValueError, match="RecEmpty has no values"):
        _make("RecEmpty", [W], [smt.ArraySort(Int, W)])
    with pytest.raises(ValueError, match="RecEmptyT has no values"):
        smt.TupleSort("RecEmptyT", [Ref("RecEmptyT")])
    # The names are still free, and asking about them did not break z3
    T = _make("RecEmpty", [], [W])
    kd.prove(T.c1(W.c0(0, T.c0)) != T.c0)


def test_datatypes_with_parameters_are_refused():
    with pytest.raises(ValueError, match="has parameters"):
        _make("RecEarly", [], [Ref("RecLate", [Ref("RecEarly")])])


def test_cycles_that_are_fine():
    W = _make("RecFineW", [Ref("RecFine")])
    _make("RecFine", [], [W], [smt.SeqSort(W)], [smt.ArraySort(Int, W)])
    Opt = kd.OptionSort(Ref("RecFineOpt"))
    _make("RecFineOpt", [Opt, smt.FiniteSetSort(Opt)])
    a, b = smt.Datatype("RecFineA"), smt.Datatype("RecFineB")
    a.declare("nil")
    a.declare("cons", ("head", b), ("tail", a))
    b.declare("node", ("children", a))
    A, B = smt.CreateDatatypes(a, b)
    assert A.head(A.cons(B.node(A.nil), A.nil)).sort() == B


def test_fields_named_like_methods():
    W = smt.Datatype("RecNamesW")
    names = ["name", "sexpr", "num_constructors"]
    W.declare("w", ("un", Ref("RecNames")), *[(n, Int) for n in names])
    W = W.create()
    with pytest.raises(ValueError, match="in the domain"):
        _make("RecNames", [], [smt.ArraySort(W, Int)])
    _make("RecNames", [], [W])


def test_other_context():
    ctx = smt.Context()
    W = _builder("RecCtxW", [Ref("RecCtx", ctx=ctx)], ctx=ctx).create()
    with pytest.raises(ValueError, match="in the domain"):
        _builder("RecCtx", [], [smt.ArraySort(W, smt.IntSort(ctx))], ctx=ctx).create()


def test_finished_datatypes_are_not_checked_again():
    names = smt._datatype_names
    W = _make("RecDoneW", [Ref("RecDone")])
    X = _make("RecDoneX", [], [W])
    assert not names["RecDoneW"] and not names["RecDoneX"]
    with pytest.raises(ValueError, match="in the domain"):
        _make("RecDone", [], [smt.ArraySort(X, Int)])
    assert not names["RecDoneX"] and "RecDone" not in names
    _make("RecDone", [], [X])
    assert names["RecDoneW"] and names["RecDoneX"] and names["RecDone"]
