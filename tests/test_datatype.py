import pytest

import kdrag as kd
import kdrag.smt as smt

# z3 replaces a datatype when another gets its name. A theorem that the first has two values
# would then contradict that the second has three.


def _enum(name, *constructors):
    T = smt.Datatype(name)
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
    "EnumSort": lambda name: smt.EnumSort(name, ["a", "b"])[0],
    "TupleSort": lambda name: smt.TupleSort(name, [smt.IntSort()])[0],
    "DisjointSum": lambda name: smt.DisjointSum(name, [smt.IntSort()] * 2)[0],
    "create_polymorphic": lambda name: _enum(name, "a", "b").create_polymorphic(
        [smt.DeclareTypeVar("A")]
    ),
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
