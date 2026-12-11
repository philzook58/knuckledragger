import pytest

import kdrag.smt as smt
from kdrag.contrib.sia import iaxiom, iforall, instan, iprove, isubst, iweaken, modus

R = smt.DeclareSort("R")
AR = smt.ArraySort(R, R)
lt = smt.Function("lt", R, R, smt.BoolSort())
pa = smt.Function("pa", R, smt.BoolSort())
pp = smt.Function("pp", R, R, smt.BoolSort())
h = smt.Function("h", R, R)
mul = smt.Function("mul", R, R, R)
inv = smt.Function("inv", R, R)
zero, one, c, d = smt.Consts("zero one c d", R)
x, y, z, i = smt.Consts("x y z i", R)
f, g = smt.Consts("f g", AR)


def test_iprove_horn():
    trans = iaxiom(smt.ForAll([x, y, z], lt(x, y), lt(y, z), lt(x, z)))
    irrefl = iaxiom(smt.ForAll([x], smt.Not(lt(x, x))))
    # the goal's leading ∀ and → are introduced first, leaving a Theorem 5 sequent
    pf = iprove(
        smt.ForAll([x, y, z], smt.Not(smt.And(lt(x, y), lt(y, z), lt(z, x)))),
        by=[trans, irrefl],
    )
    assert pf.reason[1] == [5]


def test_iprove_disjunctive_hypothesis():
    dich = iaxiom(smt.ForAll([x], smt.Or(lt(zero, x), lt(x, one))))
    irrefl = iaxiom(smt.ForAll([x], smt.Not(lt(x, x))))
    assert iprove(lt(zero, one), by=[dich, irrefl]).reason[1] == [6]


@pytest.mark.parametrize(
    "thm, msg",
    [
        # z3's reals are a classical field: this contradicts Kock–Lawvere
        (smt.ForAll([r := smt.Real("r")], smt.Implies(r * r == 0, r == 0)), "sort"),
        # store decides index equality
        (
            smt.Or(
                smt.Store(smt.K(R, zero), x, one)[y] == zero,
                smt.Store(smt.K(R, zero), x, one)[y] == one,
            ),
            "interpreted symbol",
        ),
        # a Bool argument smuggles in excluded middle
        (
            smt.Or(
                smt.Function("gb", smt.BoolSort(), R)(x == c)
                == smt.Function("gb", smt.BoolSort(), R)(True),
                smt.Function("gb", smt.BoolSort(), R)(x == c)
                == smt.Function("gb", smt.BoolSort(), R)(False),
            ),
            "sort",
        ),
        (
            smt.ForAll([x], smt.Or(lt(x, c), smt.Not(lt(x, c)))),
            "no intuitionistic class",
        ),
        # LPO via extensionality: arrays are only allowed under Theorem 5
        (
            smt.Implies(
                smt.ForAll([i], smt.Or(f[i] == g[i], pa(i))),
                smt.Or(f == g, smt.Exists([i], pa(i))),
            ),
            "no intuitionistic class",
        ),
        # choice: binding a function variable is not allowed
        (
            smt.Implies(
                smt.ForAll([x], smt.Exists([y], pp(x, y))),
                smt.Exists([f], smt.And(pp(c, f[c]), pp(d, f[d]))),
            ),
            "array sort",
        ),
    ],
)
def test_iprove_rejects(thm, msg):
    with pytest.raises(ValueError, match=msg):
        iprove(thm)


def test_iprove_rejects_classically_inconsistent_axioms():
    # field inverse + microcancellation prove 0 = 1 classically; neither fits a class
    field = iaxiom(smt.ForAll([x], smt.Implies(x != zero, mul(x, inv(x)) == one)))
    microcancel = iaxiom(
        smt.ForAll(
            [x, y],
            smt.Implies(
                smt.ForAll([d], smt.Implies(mul(d, d) == zero, mul(x, d) == mul(y, d))),
                x == y,
            ),
        )
    )
    with pytest.raises(ValueError, match="no intuitionistic class"):
        iprove(zero == one, by=[field, microcancel])


@pytest.mark.parametrize(
    "thm",
    [
        smt.Implies(smt.ForAll([i], f[i] == g[i]), f == g),
        smt.Implies(smt.K(R, c) == smt.K(R, d), c == d),
        smt.Implies(f == smt.Lambda([i], h(h(i))), f[c] == h(h(c))),
        smt.Implies(smt.ForAll([i], f[i] == h(i)), f == smt.Lambda([i], h(i))),
    ],
)
def test_iprove_arrays(thm):
    assert iprove(thm).reason[1] == [5]


def test_instan_modus():
    ax = iaxiom(smt.ForAll([x], smt.Implies(pa(x), pa(h(x)))))
    pf = modus(instan(ax, c), iaxiom(pa(c)))
    assert pf.thm.eq(pa(h(c)))
    with pytest.raises(ValueError, match="not an implication"):
        modus(instan(ax, c), iaxiom(pa(d)))
    with pytest.raises(ValueError, match="sort not allowed"):
        instan(iaxiom(smt.ForAll([r := smt.Real("r")], r == r)), smt.RealVal(1))


def test_schema_vars():
    ax = iaxiom(smt.ForAll([x], pa(h(x))))
    # y is not mentioned by ax, so it can be made schematic, then instantiated
    py = instan(iweaken(ax, y), y)
    assert py.fvs == frozenset({y})
    assert iforall(py, y).thm.eq(smt.ForAll([y], pa(h(y))))
    pc = isubst(py, (y, c))
    assert pc.thm.eq(pa(h(c))) and pc.fvs == frozenset()
    # without weakening, y is rigid and cannot be generalized
    with pytest.raises(ValueError, match="not a schema variable"):
        iforall(instan(ax, y), y)
    # a symbol pinned by an axiom cannot be made schematic
    with pytest.raises(ValueError, match="rigidly"):
        iweaken(iaxiom(pa(c)), c)
    # rules weaken automatically, but not over a rigid occurrence
    imp = iprove(smt.Implies(pa(h(y)), pa(h(y))), fvs=[y])
    assert modus(imp, py).fvs == frozenset({y})
    with pytest.raises(ValueError, match="rigidly"):
        modus(imp, instan(ax, y))
    # a Bool variable cannot be substituted into a term position
    pb = smt.Bool("pb")
    gb = smt.Function("gb", smt.BoolSort(), R)
    taut = iprove(smt.Implies(pb, pb), fvs=[pb])
    with pytest.raises(ValueError, match="sort not allowed"):
        isubst(taut, (pb, gb(pa(c)) == c))
