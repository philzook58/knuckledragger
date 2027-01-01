import kdrag as kd
from kdrag import smt
from kdrag.printers.pretty import pretty_expr, pretty_goal
from kdrag.tactics import Goal


def test_precedence_and_width():
    a, b, c = smt.Ints("a b c")
    p, q, r = smt.Bools("p q r")
    assert pretty_expr(a - (b - c)) == "a - (b - c)"
    assert pretty_expr(a + b != c) == "a + b ≠ c"
    assert pretty_expr(smt.Distinct(a, b, c)) == "distinct(a, b, c)"
    assert pretty_expr(smt.Implies(smt.Implies(p, q), r)) == "(p → q) → r"
    assert pretty_expr(smt.Implies(p, smt.Implies(q, r))) == "p → q → r"
    f = smt.Function("long_call", smt.IntSort(), smt.IntSort(), smt.IntSort())
    assert pretty_expr(f(a, b)) == "long_call(a, b)"
    assert pretty_expr(f(a, b), width=12) == "long_call(a,\n  b)"


def test_goal_names_and_binders():
    eps, epsilon, x, xsub = smt.Ints("eps!4 ε₀ x!2 x₀")
    target = smt.RawForAll(
        [smt.Real("x₀")],
        smt.Exists([smt.Real("x₀")], x > xsub),
    )
    goal = Goal([eps, epsilon, x, xsub], [eps < epsilon], target)
    conclusion = "⊢ ∀x₀′1 : ℝ, ∃x₀′2 : ℝ, x!2 > x₀"
    assert pretty_goal(goal).splitlines() == [
        "eps!4 ε₀ x!2 x₀ : ℤ",
        "0: eps!4 < ε₀",
        "─" * len(conclusion),
        conclusion,
    ]
    assert pretty_goal(goal, width=12).splitlines()[2] == "─" * 12
    assert pretty_goal(Goal([], [], eps > 0)) == "⊢ ε₀ > 0"
    assert pretty_expr(eps > 0) == "ε₀ > 0"
    a, b = smt.Reals("alpha beta")
    assert pretty_expr(smt.RawForAll([a, b], a < b)) == "∀α β : ℝ, α < β"
    nested = smt.RawForAll([a], smt.Exists([b], a < b))
    assert pretty_expr(nested) == "∀α : ℝ, ∃β : ℝ, α < β"


def test_goal_separator_with_locals_only():
    x = smt.Int("x")
    assert pretty_goal(Goal([x], [], x >= 0)).splitlines() == [
        "x : ℤ",
        "─" * len("⊢ x ≥ 0"),
        "⊢ x ≥ 0",
    ]


def test_datatype_cases():
    color = smt.Datatype("Color")
    color.declare("red")
    color.declare("blue")
    color = color.create()
    x = smt.Const("x", color)
    term = smt.If(color.is_red(x), 1, smt.If(color.is_blue(x), 2, 0))
    assert pretty_expr(term, width=25).splitlines() == [
        "if x.is_red then 1",
        "else if x.is_blue then 2",
        "else 0",
    ]


def test_ambiguous_datatype_recognizer_names():
    tag = smt.Datatype("Tag")
    tag.declare("left.ready", ("is_ready", smt.BoolSort()))
    tag.declare("right.ready")
    tag = tag.create()
    v = smt.Const("v", tag)
    left, right = (tag.recognizer(i)(v) for i in range(2))
    assert pretty_expr(smt.And(left, right)) == "v.is_[left.ready] ∧ v.is_[right.ready]"
    assert (
        pretty_expr(smt.And(left, tag.accessor(0, 0)(v)))
        == "v.is_[left.ready] ∧ v.is_ready"
    )


def test_datatype_field_updates():
    point = smt.Datatype("Point")
    point.declare("mk_point", ("x", smt.IntSort()), ("y", smt.IntSort()))
    point = point.create()
    p = smt.Const("p", point)
    updated = p.update_field(point.x, smt.IntVal(7))
    assert pretty_expr(updated) == "{ p with x := 7 }"
    assert pretty_expr(updated, width=14) == "{ p with\n  x := 7 }"
    assert pretty_expr(point.y(updated)) == "{ p with x := 7 }.y"
    both = updated.update_field(point.y, smt.IntVal(9))
    assert pretty_expr(both) == "{ p with x := 7, y := 9 }"
    assert pretty_expr(both, width=16) == "{ p with\n  x := 7,\n  y := 9 }"
    repeated = both.update_field(point.x, point.y(both))
    assert (
        pretty_expr(repeated)
        == "{ p with x := 7, y := 9, x := { p with x := 7, y := 9 }.y }"
    )


def test_fresh_names_follow_numeric_order():
    later, earlier = smt.Ints("x!100 x!20")
    assert pretty_expr(later > earlier) == "x₁ > x₀"
    assert pretty_expr(later > 0) == "x₀ > 0"
    y = smt.Int("y!10")
    assert pretty_expr(later + earlier > y) == "x₁ + x₀ > y₀"


def test_registered_notation():
    from kdrag.contrib.junk_drawer.theories import nat
    from kdrag.real import rseq

    x, y = smt.Consts("x y", nat.Nat)
    assert pretty_expr(nat.add(x, y)) == "x + y"
    assert pretty_expr(nat.add(x, nat.add(y, x))) == "x + (y + x)"
    a, b = smt.Consts("a b", rseq.RSeq)
    assert pretty_expr((a + b)[0]) == "(a + b)[0]"


def test_bitvector_operators():
    a, b, c = smt.BitVecs("a b c", 32)
    assert pretty_expr(a + b * c) == "a + b * c"
    assert pretty_expr(a - (b - c)) == "a - (b - c)"
    assert pretty_expr(a <= b) == "a ≤ₛ b"
    assert pretty_expr(smt.ULE(a, b)) == "a ≤ᵤ b"
    assert pretty_expr((a & b) | c) == "(a & b) | c"
    assert pretty_expr(smt.LShR(a, b)) == "a >>ᵤ b"
    assert pretty_expr(a >> b) == "a >>ₛ b"
    assert pretty_expr(smt.UDiv(a, b)) == "a /ᵤ b"
    assert pretty_expr(a / b) == "a /ₛ b"
    assert pretty_expr(~(a + b)) == "~(a + b)"


def test_datatype_accessors():
    record = smt.Datatype("PrettyRecord")
    record.declare("record", ("value", smt.IntSort()))
    record = record.create()
    a, b = smt.Consts("a b", record)
    p = smt.Bool("p")
    assert pretty_expr(record.value(a)) == "a.value"
    assert pretty_expr(record.value(smt.If(p, a, b))) == "(if p then a else b).value"
    f = smt.Function("value", record, smt.IntSort())
    assert pretty_expr(f(a)) == "value(a)"


def test_set_operators():
    for element in (smt.IntSort(), smt.RealSort(), smt.SetSort(smt.IntSort())):
        a, b, c = smt.Consts("A B C", smt.SetSort(element))
        union = smt.SetUnion(a, b, c)
        inter = smt.SetIntersect(a, b)
        assert pretty_expr(union) == "A ∪ B ∪ C"
        assert pretty_expr(smt.IsSubset(inter, union)) == "A ∩ B ⊆ A ∪ B ∪ C"
        assert pretty_expr(smt.SetComplement(union)) == "(A ∪ B ∪ C)ᶜ"
        assert (
            pretty_expr(smt.SetDifference(a, smt.SetDifference(b, c))) == "A ∖ (B ∖ C)"
        )
        x = smt.Const("x", element)
        assert pretty_expr(smt.Select(inter, x)) == "(A ∩ B)[x]"


def test_zf_notation():
    import kdrag.zf as zf

    a, b, c = smt.Consts("A B C", zf.ZFSet)
    x = smt.Const("x", zf.ZFSet)
    assert pretty_expr(zf.elem(x, (a | b) * c)) == "x ∈ (A ∪ B) × C"
    assert pretty_expr((a - b) <= (a & c)) == "A ∖ B ⊆ A ∩ C"


def test_ptheorem_solver_failure(capsys):
    from kdrag import PTheorem

    x = smt.Int("x")

    @PTheorem(x >= 0)
    def unfinished(l):
        l.have(x > 0, by=[])

    output = capsys.readouterr().out
    assert "❌ l.have(x > 0, by=[]) failed at tests/test_pretty.py:" in output
    assert " in unfinished: z3 found a countermodel" in output
    assert ": z3 found a countermodel" in output
    assert "[x = 0]" not in output
    assert output.index("⊢ x > 0") < output.index("❌")
    assert "Traceback" not in output


def test_ptheorem_propagates_python_errors():
    import pytest

    from kdrag import PTheorem

    with pytest.raises(ValueError, match="Unknown solver"):

        @PTheorem(smt.BoolVal(True))
        def unfinished(l):
            l.auto(solver="not-a-solver")


def test_deep_expression_uses_smtlib():
    x = smt.Int("x")
    term = x
    for _ in range(1100):
        term = term + 1
    target = term == x
    hyp = x >= 0
    assert pretty_expr(target) == target.sexpr()
    assert pretty_goal(Goal([x], [hyp], target), width=8) == (
        f"x : Int\n0: {hyp.sexpr()}\n" + "─" * 8 + f"\n⊢ {target.sexpr()}"
    )


def test_custom_infix_precedence():
    import pytest

    from kdrag import register_infix

    sort = smt.ArraySort(smt.IntSort(), smt.IntSort())
    combine = smt.Function("combine_pretty_test", sort, sort, sort)
    a, b = smt.Consts("a b", sort)
    for precedence in (0, 9, 10):
        with pytest.raises(ValueError, match="between 1 and 8"):
            register_infix(combine, "⊕", precedence)
    register_infix(combine, "⊕", 8)
    assert pretty_expr(combine(a, b)[0]) == "(a ⊕ b)[0]"


def test_let():
    x, y, z = smt.Ints("x y z")
    assert pretty_expr(smt.Lambda(y, kd.Let(y, y + 1, y))) == (
        "λy : ℤ, let y′1 := y + 1; y′1"
    )
    chain = kd.Let(y, x + 1, kd.Let(y, y + 1, y * z))
    assert pretty_expr(chain * 2) == "(let y := x + 1; let y′1 := y + 1; y′1 * z) * 2"
    assert pretty_expr(chain * 2, width=30) == (
        "(\n  let y := x + 1;\n  let y′1 := y + 1;\n  y′1 * z) * 2"
    )
    # Applied to something other than a lambda, it is a function like any other
    f = smt.Array("f", smt.IntSort(), smt.IntSort())
    assert pretty_expr(chain.decl()(x, f)) == "let_Int_Int(x, f)"
