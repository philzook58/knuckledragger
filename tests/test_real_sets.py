import kdrag as kd
import kdrag.smt as smt
from kdrag.contrib.junk_drawer.theories.real import completeness
import kdrag.real as real
from kdrag.real import rset


def expand(expr):
    return smt.simplify(kd.rewrite.unfold(expr))


def test_intervals_and_balls():
    assert smt.is_true(expand(real.icc(0, 1)[0]))
    assert smt.is_false(expand(real.ioo(0, 1)[0]))
    assert smt.is_false(expand(real.icc(1, 0)[0]))
    assert smt.is_true(expand(real.ball(3, 2)[4]))
    assert smt.is_false(expand(real.ball(3, 2)[5]))
    assert smt.is_false(expand(real.ball(3, 0)[3]))
    assert smt.is_false(expand(real.ball(3, -1)[3]))


def test_indexed_set_operations():
    # Negative entries must not participate in either operation.
    family = smt.Store(smt.K(smt.IntSort(), real.empty), -1, real.univ)
    union = expand(real.iunion(family)[0])
    solver = smt.Solver()
    solver.add(union)
    assert solver.check() == smt.unsat
    family = smt.Store(smt.K(smt.IntSort(), real.univ), -1, real.empty)
    inter = expand(real.iinter(family)[0])
    solver = smt.Solver()
    solver.add(smt.Not(inter))
    assert solver.check() == smt.unsat


def test_bounds_definitions():
    singleton = smt.Lambda(real.x, real.x == 2)
    assert expand(rset.is_ub(singleton, 3)).eq(
        smt.simplify(smt.ForAll(real.x, real.x == 2, real.x <= 3)))
    assert expand(rset.is_lb(singleton, 1)).eq(
        smt.simplify(smt.ForAll(real.x, real.x == 2, 1 <= real.x)))
    kd.prove(rset.upper_bounds(rset.A)[rset.u] == rset.is_ub(rset.A, rset.u),
             by=[rset.upper_bounds.defn])
    kd.prove(rset.lower_bounds(rset.A)[rset.u] == rset.is_lb(rset.A, rset.u),
             by=[rset.lower_bounds.defn])


def test_interior_point_does_not_capture_radius():
    radius = smt.Real("eps")
    condition = real.interior_point(real.ball(0, radius), radius)
    assert radius in kd.utils.free_vars(condition)
    assert smt.is_quantifier(condition) and condition.is_exists()


def test_nested_intervals_ignore_negative_indices():
    # Nonnegative intervals are the singleton {2}; interval -1 is empty.
    a = smt.Store(smt.K(smt.IntSort(), smt.RealVal(2)), -1, 1000)
    b = smt.K(smt.IntSort(), smt.RealVal(2))
    intervals = smt.Lambda(rset.i, real.icc(a[rset.i], b[rset.i]))
    decreasing = kd.prove(
        rset.nested(intervals), by=[rset.nested.defn(intervals), real.icc.defn]
    )
    nonempty = kd.prove(
        smt.ForAll(rset.n, rset.n >= 0, a[rset.n] <= b[rset.n]),
    )
    intersection = completeness.nonempty_iinter_icc_of_nested(a, b)(decreasing, nonempty)
    kd.prove(smt.Exists(real.x, real.iinter(intervals)[real.x]), by=[intersection])
    kd.prove(real.iinter(intervals)[2], by=[real.iinter.defn, real.icc.defn])
