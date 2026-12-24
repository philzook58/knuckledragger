"""Bernstein polynomial approximation of continuous functions."""

from kdrag import Theorem, cond, define
from kdrag.smt import (
    And,
    Const,
    Exists,
    Consts,
    Datatype,
    ForAll,
    Function,
    If,
    Implies,
    IntSort,
    Ints,
    Lambda,
    RealVal,
    Reals,
    ToReal,
)
import kdrag.int as int_
import kdrag.real as real
from kdrag.real import rseq

from .compact import (
    is_compact,
    is_compact_icc,
    uniform_cont_on_of_is_compact,
)
from .cont import cont_on, uniform_cont_on
from ._approximation import (
    _abs_mix_sub_le,
    _exists_abs_bound_of_cont_on_compact,
    _exists_uniform_radius,
)

_polynomial = Datatype("Analysis.Polynomial")
_polynomial.declare("constant", ("coefficient", real.R))
_polynomial.declare("variable")
_polynomial.declare("add", ("add_lhs", _polynomial), ("add_rhs", _polynomial))
_polynomial.declare("mul", ("mul_lhs", _polynomial), ("mul_rhs", _polynomial))
Polynomial = _polynomial.create()

a = rseq.a
p, q, u = Consts("p q u", Polynomial)
n, k, i, N = Ints("n k i N")
x, t, c, d, value, scale, eps = Reals("x t c d value scale eps")

eval_polynomial = Function("analysis.eval_polynomial", Polynomial, real.R, real.R)
eval_polynomial = define(
    "analysis.eval_polynomial",
    [p, x],
    cond(
        (Polynomial.is_constant(p), Polynomial.coefficient(p)),
        (Polynomial.is_variable(p), x),
        (
            Polynomial.is_add(p),
            eval_polynomial(Polynomial.add_lhs(p), x)
            + eval_polynomial(Polynomial.add_rhs(p), x),
        ),
        default=eval_polynomial(Polynomial.mul_lhs(p), x)
        * eval_polynomial(Polynomial.mul_rhs(p), x),
    ),
)


@Theorem(ForAll([c, x], eval_polynomial(Polynomial.constant(c), x) == c))
def eval_polynomial_constant(l):
    c, x = l.fixes()
    l.auto(by=[eval_polynomial.defn(Polynomial.constant(c), x)])


@Theorem(ForAll(x, eval_polynomial(Polynomial.variable, x) == x))
def eval_polynomial_variable(l):
    x = l.fix()
    l.auto(by=[eval_polynomial.defn(Polynomial.variable, x)])


@Theorem(
    ForAll(
        [p, q, x],
        eval_polynomial(Polynomial.add(p, q), x)
        == eval_polynomial(p, x) + eval_polynomial(q, x),
    )
)
def eval_polynomial_add(l):
    p, q, x = l.fixes()
    l.auto(by=[eval_polynomial.defn(Polynomial.add(p, q), x)])


@Theorem(
    ForAll(
        [p, q, x],
        eval_polynomial(Polynomial.mul(p, q), x)
        == eval_polynomial(p, x) * eval_polynomial(q, x),
    )
)
def eval_polynomial_mul(l):
    p, q, x = l.fixes()
    l.auto(by=[eval_polynomial.defn(Polynomial.mul(p, q), x)])


def _polynomial_mix(p, q, t):
    """The polynomial (1 - t) * p + t * q."""
    one_minus_t = Polynomial.add(
        Polynomial.constant(1), Polynomial.mul(Polynomial.constant(-1), t)
    )
    return Polynomial.add(Polynomial.mul(one_minus_t, p), Polynomial.mul(t, q))


@Theorem(
    ForAll(
        [p, q, u, x],
        eval_polynomial(_polynomial_mix(p, q, u), x)
        == (1 - eval_polynomial(u, x)) * eval_polynomial(p, x)
        + eval_polynomial(u, x) * eval_polynomial(q, x),
    )
)
def _eval_polynomial_mix(l):
    p, q, t, x = l.fixes()
    one = Polynomial.constant(1)
    neg = Polynomial.mul(Polynomial.constant(-1), t)
    complement = Polynomial.add(one, neg)
    left, right = Polynomial.mul(complement, p), Polynomial.mul(t, q)
    l.auto(
        by=[
            eval_polynomial_constant(1, x),
            eval_polynomial_constant(-1, x),
            eval_polynomial_mul(Polynomial.constant(-1), t, x),
            eval_polynomial_add(one, neg, x),
            eval_polynomial_mul(complement, p, x),
            eval_polynomial_mul(t, q, x),
            eval_polynomial_add(left, right, x),
        ]
    )


# Both recurrences take one fewer averaging step. Starting at k, the result
# uses exactly the consecutive samples from k through k+n.
bernstein = Function(
    "analysis.bernstein", rseq.RSeq, Polynomial, IntSort(), IntSort(), Polynomial
)
bernstein = define(
    "analysis.bernstein",
    [a, u, n, k],
    If(
        n <= 0,
        Polynomial.constant(a[k]),
        _polynomial_mix(bernstein(a, u, n - 1, k), bernstein(a, u, n - 1, k + 1), u),
    ),
    decreases=n,
)

blend = Function(
    "analysis.bernstein_blend", rseq.RSeq, real.R, IntSort(), IntSort(), real.R
)
blend = define(
    "analysis.bernstein_blend",
    [a, t, n, k],
    If(n <= 0, a[k], (1 - t) * blend(a, t, n - 1, k) + t * blend(a, t, n - 1, k + 1)),
    decreases=n,
)


@Theorem(ForAll([a, t, k], blend(a, t, 0, k) == a[k]))
def blend_zero(l):
    a, t, k = l.fixes()
    l.auto(by=[blend.defn(a, t, 0, k)])


@Theorem(
    ForAll(
        [a, t, n, k],
        n >= 0,
        blend(a, t, n + 1, k)
        == (1 - t) * blend(a, t, n, k) + t * blend(a, t, n, k + 1),
    )
)
def blend_succ(l):
    a, t, n, k = l.fixes()
    l.intro()
    l.auto(by=[blend.defn(a, t, n + 1, k)])


@Theorem(
    ForAll(
        [a, u, x, n],
        n >= 0,
        ForAll(
            k,
            eval_polynomial(bernstein(a, u, n, k), x)
            == blend(a, eval_polynomial(u, x), n, k),
        ),
    )
)
def eval_bernstein(l):
    a, u, x, n = l.fixes()
    l.intro()
    t = eval_polynomial(u, x)
    l.induct(n, using=int_.induct_nat)
    with l:
        k = l.fix()
        l.auto(
            by=[
                bernstein.defn(a, u, 0, k),
                blend_zero(a, t, k),
                eval_polynomial_constant(a[k], x),
            ]
        )
    j = l.fix()
    _, ih = l.intros()
    k = l.fix()
    l.specialize(ih, k, keep=True)
    l.specialize(ih, k + 1)
    p, q = bernstein(a, u, j, k), bernstein(a, u, j, k + 1)
    l.auto(
        by=[
            bernstein.defn(a, u, j + 1, k),
            blend_succ(a, t, j, k),
            _eval_polynomial_mix(p, q, u, x),
        ]
    )


def _square(x):
    return x * x


def _error_budget(c, scale, mean, t, n, k):
    return c + scale * (
        _square(ToReal(k) + ToReal(n) * t - mean) + ToReal(n) * t * (1 - t)
    )


mean = Reals("mean")[0]


@Theorem(
    ForAll(
        [c, scale, mean, t, n, k],
        (1 - t) * _error_budget(c, scale, mean, t, n, k)
        + t * _error_budget(c, scale, mean, t, n, k + 1)
        == _error_budget(c, scale, mean, t, n + 1, k),
    )
)
def _error_budget_succ(l):
    l.fixes()
    l.auto()


@Theorem(
    ForAll(
        [a, t, N, value, c, scale, mean],
        t >= 0,
        t <= 1,
        ForAll(
            k,
            k >= 0,
            k <= N,
            real.abs(a[k] - value) <= c + scale * _square(ToReal(k) - mean),
        ),
        ForAll(
            n,
            n >= 0,
            ForAll(
                k,
                k >= 0,
                k + n <= N,
                real.abs(blend(a, t, n, k) - value)
                <= _error_budget(c, scale, mean, t, n, k),
            ),
        ),
    )
)
def bernstein_blend_error_le(l):
    """A quadratic bound on the samples propagates through Bernstein averaging."""
    a, t, N, value, c, scale, mean = l.fixes()
    _, _, samples = l.intros()
    depth = l.fix()
    l.intro()
    l.induct(depth, using=int_.induct_nat)
    with l:
        k = l.fix()
        l.intros()
        l.specialize(samples, k)
        l.auto(by=[blend_zero(a, t, k)])
    j = l.fix()
    _, previous = l.intros()
    k = l.fix()
    l.intros()
    l.specialize(previous, k, keep=True)
    l.specialize(previous, k + 1)
    l.auto(
        by=[
            blend_succ(a, t, j, k),
            _abs_mix_sub_le(
                t,
                blend(a, t, j, k),
                blend(a, t, j, k + 1),
                value,
                _error_budget(c, scale, mean, t, j, k),
                _error_budget(c, scale, mean, t, j, k + 1),
            ),
            _error_budget_succ(c, scale, mean, t, j, k),
        ]
    )


f = Const("f", real.RFun)
A = real.A
lo, hi, y, z, delta, M = Reals("lo hi y z delta M")


def _unit_parameter(lo, hi):
    return Polynomial.add(
        Polynomial.constant(-lo / (hi - lo)),
        Polynomial.mul(Polynomial.constant(1 / (hi - lo)), Polynomial.variable),
    )


@Theorem(
    ForAll(
        [lo, hi, x],
        lo < hi,
        eval_polynomial(_unit_parameter(lo, hi), x) == (x - lo) / (hi - lo),
    )
)
def _eval_unit_parameter(l):
    lo, hi, x = l.fixes()
    l.intro()
    a = Polynomial.constant(-lo / (hi - lo))
    b = Polynomial.constant(1 / (hi - lo))
    l.auto(
        by=[
            eval_polynomial_constant(-lo / (hi - lo), x),
            eval_polynomial_constant(1 / (hi - lo), x),
            eval_polynomial_variable(x),
            eval_polynomial_mul(b, Polynomial.variable, x),
            eval_polynomial_add(a, Polynomial.mul(b, Polynomial.variable), x),
        ]
    )


@Theorem(
    ForAll(
        [lo, hi, x, N, k],
        lo < hi,
        lo <= x,
        x <= hi,
        N > 0,
        k >= 0,
        k <= N,
        And(
            lo <= lo + (hi - lo) * ToReal(k) / ToReal(N),
            lo + (hi - lo) * ToReal(k) / ToReal(N) <= hi,
            real.abs(lo + (hi - lo) * ToReal(k) / ToReal(N) - x)
            == (hi - lo)
            * real.abs(ToReal(k) - ToReal(N) * ((x - lo) / (hi - lo)))
            / ToReal(N),
        ),
    )
)
def _grid_distance(l):
    lo, hi, x, N, k = l.fixes()
    l.intros()
    step = (hi - lo) / ToReal(N)
    offset = ToReal(k) - ToReal(N) * ((x - lo) / (hi - lo))
    node = lo + (hi - lo) * ToReal(k) / ToReal(N)
    l.have(node - x == step * offset, by=[])
    l.auto(by=[real.abs_mul(step, offset), real.abs.defn(step)])


@Theorem(
    ForAll(
        [M, delta, d, z, eps],
        M >= 0,
        delta > 0,
        d >= 0,
        z >= 0,
        eps > 0,
        d <= 2 * M,
        Implies(z < delta, d < eps / 2),
        d <= eps / 2 + (2 * M / _square(delta)) * _square(z),
    )
)
def _quadratic_error_bound(l):
    M, delta, d, z, eps = l.fixes()
    l.intros()
    l.auto()


@Theorem(
    ForAll(
        [f, lo, hi, eps],
        lo < hi,
        cont_on(f, real.icc(lo, hi)),
        eps > 0,
        Exists(
            p,
            ForAll(
                x, real.icc(lo, hi)[x], real.abs(f[x] - eval_polynomial(p, x)) < eps
            ),
        ),
    )
)
def _weierstrass_approximation_nondegenerate(l):
    f, lo, hi, eps = l.fixes()
    ordered, _, _ = l.intros()
    interval = real.icc(lo, hi)
    l.have(is_compact(interval), by=[is_compact_icc(lo, hi)])
    # Give the witness rather than leave z3 to find one for the existential.
    l.have(Exists(x, interval[x]))
    with l:
        l.exists(lo)
        l.auto(by=[real.icc.defn(lo, hi)])
    bound = l.have(
        Exists(M, M > 0, ForAll(x, interval[x], real.abs(f[x]) <= M)),
        by=[_exists_abs_bound_of_cont_on_compact(f, interval)],
    )
    mass, facts = l.obtain(bound)
    _, bounded = l.andE(facts)
    uniform = l.have(
        uniform_cont_on(f, interval), by=[uniform_cont_on_of_is_compact(f, interval)]
    )
    half = l.have(eps / 2 > 0, by=[])
    delta, near = l.obtain(
        l.specialize(_exists_uniform_radius, f, interval, eps / 2, uniform, half)
    )
    _, near = l.andE(near)

    width = hi - lo
    # The quadratic bound pays for samples farther away than delta.
    C = 2 * mass * _square(width / delta)
    l.have(C > 0, by=[])
    degree = l.have(
        Exists(N, C < (eps / 2) * ToReal(N)), by=[real.archimedes(eps / 2, C)]
    )
    count, _ = l.obtain(degree)
    l.have(count > 0, by=[])
    samples = Lambda(k, f[lo + width * ToReal(k) / ToReal(count)])
    parameter = _unit_parameter(lo, hi)
    l.exists(bernstein(samples, parameter, count, 0))
    point = l.fix()
    l.intro()
    t = (point - lo) / width
    parameter_range = l.have(And(t >= 0, t <= 1), by=[real.icc.defn(lo, hi)])
    bottom, top = l.andE(parameter_range)
    scale = C / _square(ToReal(count))
    mean = ToReal(count) * t
    sample_bounds = l.have(
        ForAll(
            k,
            k >= 0,
            k <= count,
            real.abs(samples[k] - f[point])
            <= eps / 2 + scale * _square(ToReal(k) - mean),
        )
    )
    with l:
        index = l.fix()
        l.intros()
        node = lo + width * ToReal(index) / ToReal(count)
        l.have(
            interval[node],
            by=[_grid_distance(lo, hi, point, count, index), real.icc.defn(lo, hi)],
        )
        l.specialize(bounded, point, keep=True)
        l.specialize(bounded, node)
        l.specialize(near, node, point)
        distance = real.abs(node - point)
        error = real.abs(f[node] - f[point])
        l.have(
            error <= 2 * mass,
            by=[
                real.abs_triangle(f[node], f[point], RealVal(0)),
                real.abs_neg(f[point]),
            ],
        )
        l.have(
            distance == width * real.abs(ToReal(index) - mean) / ToReal(count),
            by=[_grid_distance(lo, hi, point, count, index)],
        )
        l.have(
            _square(distance) * (2 * mass / _square(delta))
            == scale * _square(ToReal(index) - mean),
            by=[real.abs.defn(ToReal(index) - mean)],
        )
        l.auto(
            by=[
                _quadratic_error_bound(mass, delta, error, distance, eps),
                real.abs_pos(node - point),
            ]
        )
    budget = l.specialize(
        bernstein_blend_error_le,
        samples,
        t,
        count,
        f[point],
        eps / 2,
        scale,
        mean,
        bottom,
        top,
        sample_bounds,
    )
    nonnegative = l.have(count >= 0, by=[])
    final_level = l.specialize(budget, count, nonnegative)
    l.specialize(final_level, 0)
    l.have(
        real.abs(blend(samples, t, count, 0) - f[point]) <= eps / 2 + C / ToReal(count),
        by=[],
    )
    l.have(C / ToReal(count) < eps / 2, by=[])
    evaluated = l.specialize(
        eval_bernstein, samples, parameter, point, count, nonnegative
    )
    # Identify the polynomial value with the blend before applying its error bound.
    l.rw(l.specialize(evaluated, 0))
    l.rw(l.specialize(_eval_unit_parameter, lo, hi, point, ordered))
    l.auto(by=[real.abs_neg(blend(samples, t, count, 0) - f[point])])


@Theorem(
    ForAll(
        [f, lo, hi, eps],
        cont_on(f, real.icc(lo, hi)),
        eps > 0,
        Exists(
            p,
            ForAll(
                x, real.icc(lo, hi)[x], real.abs(f[x] - eval_polynomial(p, x)) < eps
            ),
        ),
    )
)
def weierstrass_approximation(l):
    """Abbott 6.7.1. A continuous function on a closed interval is uniformly approximable."""
    f, lo, hi, eps = l.fixes()
    l.intros()
    l.cases(lo < hi, hi <= lo)
    with l.case(lo < hi):
        l.auto(by=[_weierstrass_approximation_nondegenerate(f, lo, hi, eps)])
    with l.case(hi <= lo):
        l.exists(Polynomial.constant(f[lo]))
        point = l.fix()
        l.intro()
        l.auto(
            by=[
                real.icc.defn(lo, hi),
                eval_polynomial_constant(f[lo], point),
                real.abs.defn(0),
            ]
        )
