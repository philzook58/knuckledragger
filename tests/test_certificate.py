"""The exporter is optional. Run the Lean checks with the pinned toolchain."""

import json
import shutil
import subprocess

import pytest
import z3 as z

import kdrag as kd
from kdrag.contrib import certificate as cert


def require_lean():
    if not shutil.which("elan") or "v4.35.0" not in subprocess.check_output(
        ["elan", "toolchain", "list"], text=True
    ):
        pytest.skip("Requires Lean v4.35.0")


def check(source, *, ok=True):
    require_lean()
    result = subprocess.run(
        ["elan", "run", "leanprover/lean4:v4.35.0", "lean", "--stdin"],
        input=source,
        capture_output=True,
        timeout=60,
        text=True,
    )
    assert (result.returncode == 0) == ok, result.stdout + result.stderr + source
    assert "sorry" not in source
    return result.stdout


def _proofs():
    x, y, t = z.Ints("x y t")
    ab = kd.Lemma(z.ForAll([x, y], x + y == y + x))
    ab.fixes()
    ab.auto()
    exists = z.Exists([x, y], z.And(x == 0, y == x + 1))
    (_, b), obtain = kd.kernel.obtain(exists)
    witness = kd.kernel.modus(obtain, kd.prove(exists))
    positive = z.Exists(y, y > 0)
    obtained = kd.kernel.modus(
        kd.kernel.forget([b], positive), kd.prove(b > 0, by=[witness])
    )
    (_, g_choice), chosen = kd.kernel.choose(
        kd.prove(z.ForAll(t, z.Exists([x, y], z.And(x == t, y == x + 1))))
    )
    bigger = z.ForAll(t, z.Exists(y, y > t))
    (a,), herb = kd.kernel.herb(bigger)
    gt = kd.prove(g_choice(a) > a, by=[chosen(a)])
    instance = kd.kernel.modus(kd.kernel.forget([g_choice(a)], herb.thm.arg(0)), gt)
    f = kd.define("cert.double", [x], x + x)
    g = kd.define("cert.quad", [x], f(f(x)))
    return {
        "comm": ab.qed(),
        "obtained": obtained,
        "chosen": kd.kernel.modus(herb, instance),
        "quad": kd.prove(z.ForAll(x, g(x) == 4 * x), by=[g.defn, f.defn]),
        "unfold": kd.prove(f(1) == 2, unfold=1),
        "existence": kd.kernel.forget([z.IntVal(0), z.IntVal(1)], exists),
        "special": kd.kernel.specialize([z.IntVal(7)], z.ForAll(x, x == x)),
    }


@pytest.mark.parametrize("mode", ["auto", "steps", "direct"])
def test_lean(mode):
    proofs = _proofs()
    if mode == "direct":
        # Existentials with computed witnesses require the recorded steps.
        proofs = {"comm": proofs["comm"]}
    source = cert.lean(proofs, mode=mode)
    assert ("Classical.epsilon" in source) == (mode != "direct")
    assert "import Mathlib" not in source
    result = check(source + "#print axioms KDrag.comm\n")
    assert "sorryAx" not in result


def test_assumptions():
    u = z.DeclareSort("U")
    x, y = z.Consts("x y", u)
    f = z.Function("f", u, u)
    fixed = kd.axiom(z.ForAll(x, f(x) == x))
    with pytest.raises(ValueError, match="Unlisted axiom"):
        cert.lean({"point": fixed(y)})
    one = fixed(y)
    two = kd.kernel.trans(fixed(f(y)), one)
    # Both paths to one should share a single step.
    proof = kd.prove(f(f(y)) == y, by=[two, one])
    source = cert.lean({"point": proof}, assumptions={"fixed": fixed}, mode="steps")
    assert source.count("have step") == 3
    assert "Nonempty" in source and "axiom" not in source
    check(source)


def test_hostile_names():
    x = z.Int("v0")
    shadow = z.Int("v1")
    marker = z.Bool("v0")
    other = z.Bool("»\naxiom bad : False\n--")
    goal = z.ForAll([shadow], z.Implies(z.And(marker, other, shadow > x), x < shadow))
    source = cert.lean({"safe": kd.prove(goal)})
    assert "axiom bad" not in source
    assert "(k0_v0 : Prop)" in source
    assert "_v0 : Int)" in source
    check(source)
    with pytest.raises(ValueError, match="name"):
        cert.lean({"bad\naxiom": kd.prove(goal)})


def test_rejections():
    true = kd.prove(z.BoolVal(True))
    bad = kd.Proof(frozenset(), z.BoolVal(False), [], admit=True)
    with pytest.raises(ValueError, match="Admitted"):
        cert.lean({"target": kd.prove(true.thm, by=[bad])})
    with pytest.raises(ValueError, match="non-admitted"):
        cert.lean({"target": true}, assumptions={"bad": bad})
    x = z.Int("x")
    with pytest.raises(ValueError, match="escapes"):
        cert.lean({"escape": kd.kernel.herb(z.ForAll(x, x == 0))[1]})
    p = kd.prove(true.thm)
    p.reason.append(p)
    with pytest.raises(ValueError, match="Cyclic"):
        cert.lean({"target": p})
    rec = z.Function("cert.rec", x.sort(), x.sort())
    rec = kd.define("cert.rec", [x], rec(x - 1))
    with pytest.raises(ValueError, match="Recursive"):
        cert.lean({"target": rec.defn})
    bv = z.BitVec("a", 8)
    with pytest.raises(NotImplementedError, match="sort"):
        cert.lean({"target": kd.prove(bv == bv)})
    with pytest.raises(NotImplementedError, match="operator"):
        cert.lean({"target": kd.prove(x**x == x**x)})


def test_forged_proofs():
    false = kd.Proof(frozenset(), z.BoolVal(False), ["prove"])
    check(cert.lean({"lie": false}), ok=False)
    # A false intermediate is fatal in steps mode even with a valid conclusion.
    check(
        cert.lean({"trueGoal": kd.prove(z.BoolVal(True), by=[false])}, mode="steps"),
        ok=False,
    )
    x = z.Int("x")
    ws, lemma = kd.kernel.obtain(z.Exists(x, x == 0))
    wrong = kd.Proof(frozenset(), z.Implies(lemma.thm.arg(0), ws[0] == 1), lemma.reason)
    check(
        cert.lean({"badChoice": kd.prove(z.BoolVal(True), by=[wrong])}, mode="steps"),
        ok=False,
    )


def test_project(tmp_path):
    import kdrag.int as integers

    proofs = {"comm": integers.add_comm, "monotone": integers.add_monotone}
    root = cert.project(tmp_path / "example", proofs)
    solution = (root / "Solution.lean").read_text()
    assert solution == cert.lean(proofs)
    assert json.loads((root / "comparator.json").read_text())["theorem_names"] == [
        "KDrag.comm",
        "KDrag.monotone",
    ]
    assert "sorry" in (root / "Challenge.lean").read_text()
    with pytest.raises(FileExistsError):
        cert.project(root, proofs)
    check(solution)


def test_real():
    x = z.Real("x")
    source = cert.lean({"realTest": kd.prove(z.ForAll(x, x + z.RealVal("1/2") > x))})
    assert "import Mathlib.Basic.Real.Basic" in source
    assert "((1 : ℝ) / 2)" in source


def test_cvc5():
    from kdrag.contrib.certificate import replay

    x = z.Int("x")
    with pytest.raises(ValueError, match="solver step"):
        replay.smt2(kd.axiom(x == 0))
    pf = kd.prove(x >= 0, by=[kd.axiom(x > 1)])
    assert replay.smt2(pf).endswith("(check-sat)\n")
    if shutil.which("cvc5"):
        replay.cvc5(pf)
        with pytest.raises(ValueError, match="did not confirm"):
            replay.cvc5(kd.Proof(frozenset(), x > 0, ["prove"]))


def test_print_collisions():
    # Z3 #12017. A future printer may safely rename instead of refusing.
    from kdrag.contrib.certificate import replay

    x, xr = z.Int("x"), z.Real("x")
    f = z.Function("f", z.IntSort(), z.IntSort())
    dt = z.Datatype("CertDT")
    dt.declare("certCtor")
    dt.declare("certOther")
    dt = dt.create()
    c = z.Const("certCtor", dt)
    big = f(f(f(x))) + f(f(f(x)))
    cases = [
        z.Exists(x, z.ToReal(f(x)) < xr),
        z.And(z.Int("a!1") == 7, big != big + z.Int("a!1") - 7),
        z.Exists(c, c != dt.certCtor),
        z.And(x == 1, xr == 0.5),
        z.Function("abs", x.sort(), x.sort())(-1) == -5,
    ]
    for expr in cases:
        pf = kd.Proof(frozenset(), expr, ["prove"])
        try:
            text = replay.smt2(pf)
        except ValueError as error:
            assert "SMT-LIB" in str(error)
        else:
            assert z.parse_smt2_string(text)[0].eq(z.Not(expr))


def test_generator_dependencies():
    p = kd.axiom(z.Bool("p"))
    proof = kd.kernel.prove(p.thm, by=iter([p]))
    assert proof.reason[1] is p
    with pytest.raises(ValueError, match="Unlisted"):
        cert.lean({"target": proof})


def test_arrays_and_booleans():
    x = z.Int("x")
    f = z.Lambda(x, x + 1)
    a, b = z.Bools("a b")
    same = kd.axiom(a == b)
    premise = kd.axiom(a)
    proof = kd.kernel.modus(same, premise)
    check(
        cert.lean(
            {"point": kd.prove(f[2] == 3), "deduce": proof},
            assumptions={"same": same, "premise": premise},
            mode="steps",
        )
    )


def test_frozen_challenge(tmp_path):
    from tools.export_certificate import export

    require_lean()
    x = z.Int("x")
    f = kd.define("cert.inc", [x], x + 1)
    goal = kd.prove(z.ForAll(x, f(x) > x), by=[f.defn])
    root = cert.project(tmp_path / "tamper", {"inc": goal}, mode="direct")
    solution = root / "Solution.lean"
    src = solution.read_text()
    for changed in [
        src.replace(" + (1 : Int)", " + (2 : Int)"),
        src.replace(" > v0", " ≥ v0"),
        src.replace("theorem «inc»", "axiom cheat : False\ntheorem «inc»").replace(
            "  grind", "  exact False.elim cheat"
        ),
    ]:
        assert changed != src
        solution.write_text(changed)
        export(root)
        result = subprocess.run(
            [
                "lake",
                "comparator",
                "--challenge-from-export",
                "Challenge.ndjson",
                "--solution-from-export",
                "Solution.ndjson",
            ],
            cwd=root,
            capture_output=True,
            text=True,
            timeout=30,
        )
        output = result.stdout + result.stderr
        expected = "Illegal axiom" if "cheat" in changed else "statement do not match"
        assert result.returncode == 1 and expected in output, output


def test_zf_developments(tmp_path):
    from tools import zf_certificate

    root = zf_certificate.project(tmp_path / "zf")
    solution = (root / "Solution.lean").read_text()
    assert len(zf_certificate.proofs) == 42
    for name in zf_certificate.proofs:
        assert f"have {name} :" in solution
    assert "axiom " not in solution
    result = check(solution + "#print axioms zfNat\n#print axioms zfFunctions\n")
    assert result.count("depends on axioms") == 2
    assert "sorryAx" not in result


def test_relation_and_lambda_equality():
    u = z.DeclareSort("Sets")
    x, y = z.Consts("x y", u)
    r = z.Array("R", u, u, z.BoolSort())
    p = z.Lambda([x, y], z.Select(r, x, y))
    source = cert.lean({"eta": kd.prove(p == r)})
    assert "↔" not in source
    check(source)


def test_analysis_core(tmp_path):
    from kdrag.contrib.analysis import cont

    names = [
        "has_lim_at_unique",
        "has_lim_at_const",
        "has_lim_at_id",
        "cont_at_comp",
        "exists_limit_radius",
        "exists_cont_within_at_radius",
        "cont_within_at_of_cont_at",
    ]
    root = cert.project(
        tmp_path / "analysis",
        {n: getattr(cont, n) for n in names},
        mode="steps",
        abstract_reals=True,
    )
    source = (root / "Solution.lean").read_text()
    assert (
        "Mathlib" not in source
        and "mathlib" not in (root / "lakefile.toml").read_text()
    )
    assert "Lean.Grind.Field" in (root / "Challenge.lean").read_text()
    result = check(source + "".join(f"#print axioms KDrag.{n}\n" for n in names))
    assert result.count("depends on axioms") == len(names)
    assert "sorryAx" not in result


def test_real_division():
    x, y = z.Reals("x y")
    false = kd.Proof(frozenset(), x / 0 == 0, ["prove"])
    check(cert.lean({"bad": false}, mode="steps", abstract_reals=True), ok=False)
    i, j = z.Ints("i j")
    for x0 in [i / 0, i % 0]:
        fake = kd.Proof(frozenset(), x0 == 0, ["prove"])
        check(cert.lean({"bad": fake}, mode="steps"), ok=False)
    check(
        cert.lean(
            {
                "div": kd.prove(z.Implies(y == 0, x / y == x / 0)),
                "idiv": kd.prove(z.Implies(j == 0, i / j == i / 0)),
                "imod": kd.prove(z.Implies(j == 0, i % j == i % 0)),
                "negative": kd.prove(
                    z.And(z.IntVal(-5) / -2 == 3, z.IntVal(-5) % -2 == 1)
                ),
                "half": kd.prove(x / 2 + x / 2 == x),
                "square": kd.prove(z.Implies(x > 0, x * x > 0)),
                "cast": kd.prove(z.ToReal(z.Int("i")) + x == x + z.ToReal(z.Int("i"))),
            },
            mode="steps",
            abstract_reals=True,
        )
    )


def test_solver_repairs(tmp_path):
    x, y = z.Reals("x y")
    f = z.Function("f", x.sort(), x.sort())
    strict = kd.axiom(z.ForAll([x, y], z.Implies(x < y, f(x) < f(y))))
    mono = kd.prove(z.ForAll([x, y], z.Implies(x <= y, f(x) <= f(y))), by=[strict])
    options = dict(
        theorems={"mono": mono},
        assumptions={"strict": strict},
        mode="steps",
        abstract_reals=True,
    )
    repair = {"kdSolve_mono_0": "intro a b hab\nhave := h0 a b\ngrind"}
    before = cert.project(tmp_path / "before", **options)
    after = cert.project(tmp_path / "after", repairs=repair, **options)
    assert (before / "Challenge.lean").read_bytes() == (
        after / "Challenge.lean"
    ).read_bytes()
    check((after / "Solution.lean").read_text())
    with pytest.raises(ValueError, match="Unknown solver repairs"):
        cert.lean(**options, repairs={"typo": "grind"})


def test_solver_step_cannot_use_unlisted_premise():
    x = z.Int("x")
    positive = kd.axiom(x > 0)
    fake = kd.Proof(frozenset(), x > 0, ["prove"])
    check(
        cert.lean({"bad": fake}, assumptions={"positive": positive}, mode="steps"),
        ok=False,
    )


def test_set_and_array_printer():
    t = z.IntSort()
    x, y = z.Ints("x y")
    a, b = z.Consts("a b", z.SetSort(t))
    f = z.Function("f", t, t)
    g = z.Array("g", t, t)
    h = z.Array("h", t, t, t)
    goals = {
        "subset": z.IsSubset(z.SetIntersect(a, b), z.SetUnion(a, b)),
        "diff": z.SetDifference(a, b)[x] == z.And(a[x], z.SetComplement(b)[x]),
        "update": z.Store(z.K(t, y), x, x)[y] == y,
        "store2": z.Select(z.Store(h, x, y, x), x, y) == x,
        "map": z.Map(f, g)[x] == f(g[x]),
    }
    check(cert.lean({n: kd.prove(g) for n, g in goals.items()}, mode="steps"))


def test_record_and_real_operations():
    t = z.RealSort()
    sort, mk, fields = z.TupleSort("CertTriple", [t, t, t])
    x, y, z0 = z.Reals("x y z0")
    p = z.Const("p", sort)
    checks = {
        "project": z.And(
            *[f(mk(x, y, z0)) == v for f, v in zip(fields, [x, y, z0], strict=True)]
        ),
        "ctor": sort.recognizer(0)(p),
        "power": x**2 == x * x,
        "floor": z.ToInt(z.RealVal("1/2")) == 0,
        "sqrt": z.RealVal(0) ** "1/2" == 0,
    }
    source = cert.lean(
        {n: kd.prove(g) for n, g in checks.items()},
        mode="steps",
        abstract_reals=True,
        repairs={
            "kdSolve_sqrt_0": """have h : ∃ r : ℝ, 0 ≤ r ∧ r * r = 0 := ⟨0, by grind⟩
dsimp only
rw [ite_eq_left h]
have he := Classical.epsilon_spec h
grind""",
            "kdSolve_floor_0": """have h : ∃ r : Int, (r : ℝ) ≤ 1/2 ∧ (1:ℝ)/2 < (r : ℝ) + 1 := ⟨0, by grind⟩
dsimp only
rw [ite_eq_left h]
have he := Classical.epsilon_spec h
generalize Classical.epsilon (fun r : Int => (r : ℝ) ≤ 1/2 ∧ (1:ℝ)/2 < (r : ℝ) + 1) = n at he ⊢
have h1 : n < 1 := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast (R := ℝ) n 1 (by grind)
have h2 : -1 < n := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast (R := ℝ) (-1) n (by grind)
omega""",
        },
    )
    assert "noSqrt" in source and "noFloor" in source
    check(source)


def test_ci_targets():
    from tools.ci_certificates import REFERENCE, proofs

    config = json.loads((REFERENCE / "comparator.json").read_text())
    challenge = (REFERENCE / "Challenge.lean").read_text()
    targets = config["theorem_names"]
    assert targets and len(targets) == len(set(targets))
    assert challenge.count("theorem «") == len(targets)
    for name in targets:
        assert f"theorem «{name.removeprefix('KDrag.')}»" in challenge
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    with pytest.raises(ValueError, match="Empty"):
        proofs([])
    with pytest.raises(ValueError, match="Invalid"):
        proofs(["KDrag.unqualified"])
    with pytest.raises(ValueError, match="duplicate"):
        proofs(["KDrag.cont__has_lim_at_id"] * 2)
    with pytest.raises(AttributeError):
        proofs(["KDrag.cont__missing_proof"])


def test_smt_roundtrip_comparison():
    from kdrag.contrib.certificate.replay import _same_formula

    x, y = z.Ints("x y")
    a, b, c = z.Bools("a b c")
    assert _same_formula(z.And(z.And(a, b), c), z.And(a, b, c))
    assert _same_formula(-z.IntVal(2), z.IntVal(-2))
    assert _same_formula(z.ForAll(x, x > 0), z.ForAll(y, y > 0))
    assert not _same_formula(z.ForAll(x, x > 0), z.Exists(y, y > 0))
    assert not _same_formula(z.ForAll(x, x > 0), z.ForAll(y, x > 0))
    assert not _same_formula(z.And(a, b), z.And(a, b, c))
    assert not _same_formula(-z.IntVal(2), z.IntVal(2))


def test_ci_solver_replay(tmp_path):
    from tools.ci_certificates import check_queries, export_queries

    x, y = z.Reals("x y")
    first = kd.prove(x + 1 > x)
    second = kd.prove(z.Implies(y != 0, x / y == x / y), by=[first])
    dest = tmp_path / "smt"
    export_queries(dest, {"first": first, "second": second})
    assert len(list((dest / "both").glob("*.smt2"))) == 1
    assert len(list((dest / "z3").glob("*.smt2"))) == 1
    if shutil.which("z3") and shutil.which("cvc5"):
        check_queries(dest)
        (dest / "both" / "false.smt2").write_text("(assert true)\n(check-sat)\n")
        with pytest.raises(RuntimeError, match="false.smt2"):
            check_queries(dest)


def test_kernel_choice_definition():
    x, y, w = z.Ints("x y w")
    ex = z.Exists([y, w], z.And(y + 1 == x, w == y * y))
    c = kd.kernel.choice([x], ex)
    first, second = c.decls
    assert all(kd.kernel.choice_defns[d] is c for d in c.decls)
    assert c.spec(x).thm.eq(
        z.Implies(ex, z.And(first(x) + 1 == x, second(x) == first(x) * first(x)))
    )
    alias = kd.define("cert.selected_square", [x], second(x))
    source = cert.lean({"spec": c.spec, "defn": alias.defn}, mode="steps")
    assert "Classical.epsilon" in source
    check(source)
    with pytest.raises(ValueError, match="Cannot redefine"):
        kd.define(str(first.name()), [x], x)
    with pytest.raises(ValueError, match="distinct constant"):
        kd.kernel.choice([x, x], ex)
