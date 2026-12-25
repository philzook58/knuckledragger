import copy

import pytest

import kdrag as kd
import kdrag.smt as smt

# z3 replaces a datatype when another gets its name. A theorem that the first has two values
# would then contradict that the second has three.


def _enum(name, *constructors, ctx=None):
    T = smt.Datatype(name, ctx=ctx)
    for c in constructors:
        T.declare(c)
    return T


@pytest.fixture(params=[True, False])
def strict(request, monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", request.param)
    return request.param


def test_name_cannot_be_reused(strict):
    A = _enum("DupEnum" + str(strict), "a", "b").create()
    x = smt.Const("x", A)
    two = kd.prove(smt.ForAll([x], smt.Or(x == A.a, x == A.b)))
    B = _enum("DupEnum" + str(strict), "c", "d", "e")
    if strict:
        with pytest.raises(ValueError, match="Duplicate datatype name"):
            B.create()
    else:
        B = B.create()
        assert B != A and A.num_constructors() == 2
        s = smt.Solver()
        s.add(two.thm, smt.Distinct(B.c, B.d, B.e))
        assert s.check() == smt.sat


def test_pending_and_mutual_datatypes_cannot_share_a_name(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    first, second = _enum("DupPending", "a"), _enum("DupPending", "b")
    first.create()
    with pytest.raises(ValueError, match="Duplicate datatype name"):
        second.create()
    with pytest.raises(ValueError, match="Duplicate datatype name"):
        smt.CreateDatatypes(_enum("DupMutual", "a"), _enum("DupMutual", "b"))
    # Nothing was made, so the name is still free
    _enum("DupMutual", "a").create()


def test_contexts_have_their_own_names(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    for ctx in (None, smt.Context(), smt.Context()):
        assert _enum("DupContext", "a", ctx=ctx).create().num_constructors() == 1


def test_constructor_and_field_names_are_distinct():
    T = smt.Datatype("DupField")
    T.declare("a", ("x", smt.IntSort()))
    T.declare("b", ("x", smt.BoolSort()))
    with pytest.raises(ValueError, match="Duplicate constructor or field name"):
        T.create()


def test_every_datatype_has_induction():
    T = smt.Datatype("InductDatatype")
    T.declare("leaf")
    T.declare("node", T, smt.IntSort())
    T = T.create()
    size = smt.Function("induct_datatype_size", T, smt.IntSort())
    t = smt.Const("t", T)
    size = kd.define(
        "induct_datatype_size", [t], smt.If(t.is_leaf, 0, 1 + size(t.node0))
    )
    l = kd.Lemma(smt.ForAll([t], size(t) >= 0))
    l.induct(l.fix())
    l.auto(by=[size.defn])
    l.auto(by=[size.defn])
    l.qed()


MAKERS = {
    "Datatype": lambda name: _enum(name, "a", "b").create(),
    "deepcopy": lambda name: copy.deepcopy(_enum(name, "a", "b")).create(),
    "EnumSort": lambda name: smt.EnumSort(name, ["a", "b"])[0],
    "TupleSort": lambda name: smt.TupleSort(name, [smt.IntSort()])[0],
    "DisjointSum": lambda name: smt.DisjointSum(name, [smt.IntSort()] * 2)[0],
    "CreatePolymorphicDatatype": lambda name: smt.CreatePolymorphicDatatype(
        _enum(name, "a", "b"), [smt.DeclareTypeVar("A")]
    ),
}


@pytest.mark.parametrize("second", MAKERS)
@pytest.mark.parametrize("first", MAKERS)
def test_no_way_of_making_a_datatype_replaces_another(first, second, monkeypatch):
    name = f"Dup_{first}_{second}"
    T = MAKERS[first](name)
    before = [T.constructor(i).sexpr() for i in range(T.num_constructors())]
    monkeypatch.setattr(kd.config, "strict_define", True)
    with pytest.raises(ValueError, match="Duplicate datatype name"):
        MAKERS[second](name)
    monkeypatch.setattr(kd.config, "strict_define", False)
    assert MAKERS[second](name).name() == name + "!1"
    assert [T.constructor(i).sexpr() for i in range(T.num_constructors())] == before


def test_named_sorts_take_the_arguments_of_z3(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", True)
    ctx = smt.Context()
    Int = smt.IntSort(ctx)
    for make, key, values in [
        (smt.EnumSort, "values", ["a", "b"]),
        (smt.TupleSort, "sorts", [Int]),
        (smt.DisjointSum, "sorts", [Int, Int]),
    ]:
        name = "Args" + make.__name__
        assert make(**{"name": name, key: values, "ctx": ctx})[0].ctx is ctx
        with pytest.raises(ValueError, match="Duplicate datatype name"):
            make(name, values, ctx)
        make(name + "2", values, ctx=ctx)
        with pytest.raises(ValueError, match="Duplicate datatype name"):
            make(name + "2", **{key: values}, ctx=ctx)
        with pytest.raises(TypeError):
            make(name + "3")


def test_names_have_no_nul():
    for T in (_enum("Nul\0x", "a"), _enum("Nul", "a\0x")):
        with pytest.raises(ValueError, match="NUL"):
            T.create()
    with pytest.raises(ValueError, match="NUL"):
        smt.EnumSort("Nul\0x", ["a"])


def test_builders_keep_their_names(monkeypatch):
    monkeypatch.setattr(kd.config, "strict_define", False)
    _enum("DupBuilder", "a").create()
    d = _enum("DupBuilder", "b")
    with pytest.raises(ValueError, match="given twice"):
        smt.CreateDatatypes(d, d)
    bad = _enum("DupBuilderBad", "a", "a")
    with pytest.raises(ValueError, match="Duplicate constructor"):
        smt.CreateDatatypes(d, bad)
    # z3 refuses this one, because it has no constructors
    with pytest.raises(smt.Z3Exception):
        smt.CreateDatatypes(d, smt.Datatype("DupBuilderEmpty"))
    assert d.name == "DupBuilder"
    assert d.create().name() == "DupBuilder!1"
    assert d.create().name() == "DupBuilder!2"


def test_deepcopy_of_a_recursive_builder():
    T = smt.Datatype("CopiedList")
    T.declare("nil")
    T.declare("cons", ("tail", T))
    U = copy.deepcopy(T).create()
    assert U.cons(U.nil).sort() == U
