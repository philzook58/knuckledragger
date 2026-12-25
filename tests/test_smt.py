import kdrag.smt as smt


def test_is_set():
    x, y = smt.Ints("x y")
    assert smt.is_set(smt.Const("s", smt.SetSort(smt.IntSort())))
    assert smt.is_set(smt.EmptySet(smt.IntSort()))
    assert smt.is_set(smt.FullSet(smt.SetSort(smt.IntSort())))
    assert smt.is_set(smt.Lambda(x, x > 0))
    assert not smt.is_set(smt.Lambda([x, y], x > y))
    assert not smt.is_set(smt.Array("p", smt.IntSort(), smt.IntSort(), smt.BoolSort()))
    assert not smt.is_set(smt.Array("f", smt.IntSort(), smt.IntSort()))
    assert not smt.is_set(smt.ForAll(x, x == x))
    assert not smt.is_set(x)
    assert not smt.is_set(smt.SetSort(smt.IntSort()))
    assert not smt.is_set(None)
    assert not smt.is_set(False)
    ctx = smt.Context()
    assert smt.is_set(smt.EmptySet(smt.IntSort(ctx)))


def test_is_uninterp():
    x = smt.Int("x")
    f = smt.Function("field", smt.IntSort(), smt.IntSort())
    assert smt.is_uninterp(x)
    assert smt.is_uninterp(x.decl())
    assert smt.is_uninterp(f)
    assert smt.is_uninterp(f(x))
    assert not smt.is_uninterp(smt.IntVal(1))
    assert not smt.is_uninterp(x + 1)
    assert not smt.is_uninterp((x + 1).decl())
    assert not smt.is_uninterp(smt.ForAll([x], x == x))


def test_datatype_predicates():
    D = smt.Datatype("SMTPredicateRecord")
    D.declare("unit")
    D.declare("record", ("field", smt.IntSort()))
    D = D.create()
    assert smt.is_constructor(D.unit)
    assert smt.is_constructor(D.unit.decl())
    assert smt.is_constructor(D.record)
    assert smt.is_constructor(D.record(1))
    assert smt.is_accessor(D.field)
    assert smt.is_accessor(D.field(D.unit))
    assert smt.is_recognizer(D.is_record)
    assert smt.is_recognizer(D.is_record(D.unit))
    assert smt.is_recognizer(D.is_record(D.unit).decl())
    assert not smt.is_constructor(D.field)
    assert not smt.is_accessor(D.record)
    assert not smt.is_recognizer(D.record)
    assert not smt.is_uninterp(D.field)
    # The same printed name does not make a user function a datatype accessor.
    f = smt.Function("field", smt.IntSort(), smt.IntSort())
    assert not smt.is_accessor(f)


def test_builtin_sort_predicates():
    assert smt.is_int_sort(smt.IntSort())
    assert smt.is_real_sort(smt.RealSort())
    assert smt.is_bool_sort(smt.BoolSort())
    assert not smt.is_int_sort(smt.RealSort())
    assert not smt.is_real_sort(smt.BoolSort())
    assert not smt.is_bool_sort(smt.IntSort())
    assert not smt.is_int_sort(smt.DeclareSort("Int"))
    assert not smt.is_real_sort(smt.DeclareSort("Real"))
    assert not smt.is_bool_sort(smt.DeclareSort("Bool"))
    assert not smt.is_int_sort(smt.ArraySort(smt.IntSort(), smt.RealSort()))


def test_sort_predicates_in_another_context():
    ctx = smt.Context()
    assert smt.is_int_sort(smt.IntSort(ctx))
    assert smt.is_real_sort(smt.RealSort(ctx))
    assert smt.is_bool_sort(smt.BoolSort(ctx))


def test_function_in_another_context():
    ctx = smt.Context()
    x = smt.Int("x", ctx)
    for i in range(100):
        f = smt.Function(f"f{i}", smt.IntSort(ctx), smt.IntSort(ctx))
        assert f.ctx is ctx
        assert f(x).decl().ctx is ctx


def test_sorts_and_declarations_from_different_contexts_compare_unequal():
    a, b = smt.Context(), smt.Context()
    left_sort, right_sort = smt.IntSort(a), smt.IntSort(b)
    left = smt.Function("same_name", left_sort, left_sort)
    right = smt.Function("same_name", right_sort, right_sort)
    assert len({left_sort, right_sort}) == 2
    assert len({left, right}) == 2


def test_option_and_tuple_sorts():
    import kdrag as kd

    assert kd.OptionSort is smt.OptionSort and kd.TupleSort is smt.TupleSort
    assert smt.OptionSort(int) == smt.OptionSort(smt.IntSort())
    pair = smt.TupleSort(int, list[bool])
    assert pair == smt.TupleSort(smt.IntSort(), smt.SeqSort(smt.BoolSort()))
    assert pair == smt.sort_of(tuple[int, list[bool]])
    assert smt.is_tuple_sort(pair) and smt.is_tuple_sort(smt.TupleSort())
    # z3's own form, which names the sort
    ctx = smt.Context()
    sort, mk, (first,) = smt.TupleSort("named", [smt.IntSort(ctx)], ctx=ctx)
    assert sort.name() == "named" and not smt.is_tuple_sort(sort)
    assert smt.simplify(first(mk(1))).as_long() == 1
