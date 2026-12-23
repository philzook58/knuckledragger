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


def test_sort_caching_semantics():
    import gc
    import weakref

    # Interning within a context and isolation across contexts
    c1, c2 = smt.Context(), smt.Context()
    assert smt.BoolSort(c1) is smt.BoolSort(c1)
    assert smt.IntSort(c1) is smt.IntSort(c1)
    assert smt.RealSort(c1) is smt.RealSort(c1)
    assert smt.IntSort(c1) is not smt.IntSort(c2)
    assert smt.IntSort(c1) != smt.IntSort(c2)

    # ExprRef.sort() across subclasses (including QuantifierRef ForAll vs Lambda)
    x = smt.Int("x", c1)
    p = smt.Bool("p", c1)
    q = smt.ForAll([x], p)
    lam = smt.Lambda([x], x + 1)
    assert x.sort() is smt.IntSort(c1)
    assert p.sort() is smt.BoolSort(c1)
    assert q.sort() is smt.BoolSort(c1)
    assert lam.sort() == smt.ArraySort(smt.IntSort(c1), smt.IntSort(c1))
    assert lam.sort() is lam.sort()

    # Polymorphic datatypes and functions still instantiate sorts properly
    A = smt.DeclareTypeVar("A", c1)
    Pair = smt.Datatype("PairCacheTest", c1)
    Pair.declare("mk", ("fst", A), ("snd", A))
    Pair = Pair.create_polymorphic([A])
    e = Pair.mk(smt.IntVal(1, c1), smt.IntVal(2, c1))
    assert not smt.eq(e.sort(), Pair.mk.range())
    poly_f = smt.Function("poly_f", A, A)
    fe = poly_f(smt.IntVal(1, c1))
    assert isinstance(fe, smt.ArithRef)
    assert fe.sort() is smt.IntSort(c1)

    # Explicit contexts share live sort wrappers without retaining them.
    c3 = smt.Context()
    live_expr = smt.Int("live_scalar", c3)
    sort = live_expr.sort()
    assert smt.Int("other_scalar", c3).sort() is sort
    scalar = weakref.ref(sort)
    del sort
    for i in range(500):
        s = smt.DeclareSort(f"TmpSort_{i}", c3)
        smt.Const("v", s).sort()
    del s
    gc.collect()
    cache = getattr(c3, "_kd_sorts", None)
    if cache is not None:
        assert scalar() is None
        assert len(cache) == 0
    assert live_expr.sort() == smt.IntSort(c3)


def test_sort_cache_preserves_third_party_overrides():
    import subprocess
    import sys
    from textwrap import dedent

    subprocess.run(
        [
            sys.executable,
            "-c",
            dedent("""
                import z3

                class TaggedSort(z3.ArithSortRef):
                    pass

                class TaggedInt(z3.ArithRef):
                    def sort(self):
                        return TaggedSort(super().sort().ast, self.ctx)

                    def get_id(self):
                        return 123456

                import kdrag.smt

                x = z3.Int("x")
                tagged = TaggedInt(x.ast, x.ctx)
                assert type(tagged.sort()) is TaggedSort
                assert type(x.sort()) is z3.ArithSortRef
                assert tagged.get_id() == 123456
            """),
        ],
        check=True,
    )


def test_cached_signature_indices_preserve_z3py_conversion():
    from ctypes import ArgumentError, c_uint

    import pytest

    ctx = smt.Context()
    ints, bools = smt.IntSort(ctx), smt.BoolSort(ctx)
    function = smt.Function("signature", ints, bools)
    array = smt.ArraySort(ints, bools)
    assert function.arity() == 1
    assert function.range() is bools
    assert array.domain() is ints
    assert array.range() is bools
    for domain in (array.domain_n, function.domain):
        assert domain(0) is ints
        assert domain(c_uint(0)) is ints
        with pytest.raises(ArgumentError):
            domain(0.0)

    x, y, z = smt.Ints("x y z", ctx)
    add = (x + y).decl()
    assert add.arity() == 2
    assert str(add(x, y, z)) == "x + y + z"
    assert add.domain(2) is ints


def test_get_id_is_cached_on_each_z3_wrapper(monkeypatch):
    import z3

    x = smt.Int("cached_id")
    f = smt.Function("cached_id_fn", smt.IntSort(), smt.IntSort())
    q = smt.ForAll([x], f(x) == x, patterns=[f(x)])
    calls = 0
    original = z3.z3.Z3_get_ast_id

    def count(ctx, ast):
        nonlocal calls
        calls += 1
        return original(ctx, ast)

    monkeypatch.setattr(z3.z3, "Z3_get_ast_id", count)
    wrappers = (x.sort(), f, x, q, q.pattern(0))
    for wrapper in wrappers:
        assert wrapper.get_id() == wrapper.get_id()
    assert calls == len(wrappers)
