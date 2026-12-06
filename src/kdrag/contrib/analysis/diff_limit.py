"""Differentiation of pointwise limits with uniformly convergent derivatives."""

from kdrag import Theorem
from kdrag.smt import (
    And,
    Array,
    Consts,
    Exists,
    ForAll,
    If,
    IntSort,
    IntVal,
    Ints,
    Lambda,
    Reals,
)
import kdrag.contrib.junk_drawer.real as real
from kdrag.contrib.junk_drawer.real import rseq

from .cauchy import exists_cauchy_cutoff, is_cauchy_of_has_lim
from .cont import cont_on, cont_within_at_sub
from .deriv import has_deriv_at, has_deriv_at_iff_remainder, has_deriv_at_sub
from .funseq import (
    exists_uniform_cauchy_cutoff,
    exists_uniform_lim_cutoff,
    has_pointwise_lim_on,
    has_pointwise_lim_on_of_has_uniform_lim_on,
    has_uniform_lim_on,
    uniform_cauchy_on,
    uniform_cauchy_on_iff_exists_has_uniform_lim_on,
    uniform_cauchy_on_of_has_uniform_lim_on,
)
from .mvt import abs_increment_le_of_abs_deriv_le
from .rseq import abs_sub_le_of_has_lim

F = Array("F", IntSort(), real.RFun)
D = Array("D", IntSort(), real.RFun)
f, g, df, dg = Consts("f g df dg", real.RFun)
A = real.A
n, N, k = Ints("n N k")
c, eps, delta, y = Reals("c eps delta y")
error_bound, a, b = Reals("error_bound a b")
x, p, q, lo, hi, center, bound = Reals("x p q lo hi center bound")


def _increment(f, p, q):
    return f[q] - f[p]


def _derivatives(f, df, lo, hi):
    return ForAll(x, lo < x, x < hi, has_deriv_at(f, df[x], x))


@Theorem(
    ForAll(
        [f, g, df, dg, lo, hi, bound, p, q],
        cont_on(f, real.icc(lo, hi)),
        cont_on(g, real.icc(lo, hi)),
        _derivatives(f, df, lo, hi),
        _derivatives(g, dg, lo, hi),
        ForAll(x, lo < x, x < hi, real.abs(df[x] - dg[x]) <= bound),
        real.icc(lo, hi)[p],
        real.icc(lo, hi)[q],
        real.abs(_increment(f, p, q) - _increment(g, p, q)) <= bound * real.abs(q - p),
    )
)
def _abs_increment_sub_le(l):
    f, g, df, dg, lo, hi, bound, p, q = l.fixes()
    _, _, hf, hg, *_ = l.intros()
    domain = real.icc(lo, hi)
    diff = Lambda(x, f[x] - g[x])
    ddiff = Lambda(x, df[x] - dg[x])
    l.have(cont_on(diff, domain))
    l.unfold(cont_on)
    c = l.fix()
    l.intro()
    l.auto(
        by=[
            cont_on.defn(f, domain),
            cont_on.defn(g, domain),
            cont_within_at_sub(f, g, domain, c),
        ]
    )
    l.have(_derivatives(diff, ddiff, lo, hi))
    c = l.fix()
    l.intros()
    l.specialize(hf, c)
    l.specialize(hg, c)
    l.beta()
    l.auto(by=[has_deriv_at_sub(f, g, c, df[c], dg[c])])
    l.auto(
        by=[
            real.icc.defn(lo, hi),
            abs_increment_le_of_abs_deriv_le(diff, ddiff, lo, hi, bound, p, q),
        ]
    )


@Theorem(
    ForAll(
        [F, f, A, p, q, center, bound, N],
        has_pointwise_lim_on(F, f, A),
        A[p],
        A[q],
        ForAll(n, n >= N, real.abs(_increment(F[n], p, q) - center) <= bound),
        real.abs(_increment(f, p, q) - center) <= bound,
    )
)
def _abs_increment_limit_le(l):
    F, f, A, p, q, center, bound, N = l.fixes()
    l.unfold(has_pointwise_lim_on)
    limits, left, right, tail = l.intros()
    l.specialize(limits, p, left, keep=True)
    l.specialize(limits, q, right)
    left_values = Lambda(n, F[n][p])
    right_values = Lambda(n, F[n][q])
    increments = right_values - left_values
    l.have(
        rseq.has_lim(increments, _increment(f, p, q)),
        by=[rseq.has_lim_sub(right_values, left_values, f[q], f[p])],
    )
    l.have(ForAll(n, n >= N, real.abs(increments[n] - center) <= bound))
    index = l.fix()
    late = l.intro()
    l.specialize(tail, index, late)
    l.auto(by=[rseq.sub.defn(right_values, left_values)])
    l.auto(
        by=[abs_sub_le_of_has_lim(increments, _increment(f, p, q), center, bound, N)]
    )


def _approximants(F, D, lo, hi):
    return ForAll(
        n,
        n >= 0,
        And(cont_on(F[n], real.icc(lo, hi)), _derivatives(F[n], D[n], lo, hi)),
    )


@Theorem(
    ForAll(
        [F, D, f, g, lo, hi, error_bound, c, y, N, k],
        _approximants(F, D, lo, hi),
        has_pointwise_lim_on(F, f, real.icc(lo, hi)),
        ForAll(
            n,
            n > N,
            ForAll(x, real.icc(lo, hi)[x], real.abs(D[n][x] - g[x]) < error_bound / 2),
        ),
        k > N,
        k >= 0,
        real.icc(lo, hi)[c],
        real.icc(lo, hi)[y],
        real.abs(_increment(f, c, y) - _increment(F[k], c, y))
        <= error_bound * real.abs(y - c),
    )
)
def _abs_limit_increment_error_le(l):
    F, D, f, g, lo, hi, error, c, y, cutoff, index = l.fixes()
    approximants, pointwise, close, late, nonnegative, member_c, member_y = l.intros()
    domain = real.icc(lo, hi)
    near = l.specialize(close, index, late, keep=True)
    l.specialize(approximants, index, nonnegative, keep=True)

    # Bound the increment difference uniformly in the late index, then pass to
    # the pointwise limit at y and c.
    increment = _increment(F[index], c, y)
    budget = error * real.abs(y - c)
    tail = l.have(
        ForAll(n, n >= index, real.abs(_increment(F[n], c, y) - increment) <= budget)
    )
    other = l.fix()
    l.intro()
    late_other = l.have(other > cutoff, by=[])
    nonnegative_other = l.have(other >= 0, by=[])
    near_other = l.specialize(close, other, late_other)
    l.specialize(approximants, other, nonnegative_other)
    l.have(ForAll(x, lo < x, x < hi, real.abs(D[other][x] - D[index][x]) <= error))
    z = l.fix()
    l.intros()
    member = l.have(domain[z], by=[real.icc.defn(lo, hi)])
    l.specialize(near_other, z, member)
    l.specialize(near, z, member)
    l.auto(
        by=[
            real.abs_triangle(D[other][z], D[index][z], g[z]),
            real.abs_neg(D[index][z] - g[z]),
        ]
    )
    l.auto(
        by=[
            _abs_increment_sub_le(
                F[other], F[index], D[other], D[index], lo, hi, error, c, y
            )
        ]
    )

    l.specialize(
        _abs_increment_limit_le,
        F,
        f,
        domain,
        c,
        y,
        increment,
        budget,
        index,
        pointwise,
        member_c,
        member_y,
        tail,
    )
    l.assumption()


def _remainder_radius(f, b, c, eps):
    return Exists(
        delta,
        delta > 0,
        ForAll(
            y,
            real.abs(y - c) < delta,
            real.abs(_increment(f, c, y) - b * (y - c)) <= eps * real.abs(y - c),
        ),
    )


@Theorem(
    ForAll(
        [f, g, a, b, c, eps, lo, hi],
        lo < c,
        c < hi,
        eps > 0,
        has_deriv_at(g, a, c),
        real.abs(a - b) <= eps / 3,
        ForAll(
            y,
            real.icc(lo, hi)[y],
            real.abs(_increment(f, c, y) - _increment(g, c, y))
            <= eps / 3 * real.abs(y - c),
        ),
        _remainder_radius(f, b, c, eps),
    )
)
def _remainder_radius_of_approximation(l):
    f, g, a, b, c, eps, lo, hi = l.fixes()
    _, _, _, derivative, _, increments = l.intros()
    error = eps / 3
    rule = has_deriv_at_iff_remainder(g, a, c)
    l.rw(rule, at=derivative)
    positive = l.have(error > 0, by=[])
    radius, local = l.obtain(l.specialize(rule.thm.arg(1), error, positive))
    _, estimate = l.andE(local)
    margin = real.min(c - lo, hi - c)
    l.exists(real.min(radius, margin))
    l.split()
    l.auto(by=[real.min.defn(c - lo, hi - c), real.min.defn(radius, margin)])
    y = l.fix()
    l.intro()
    member = l.have(
        real.icc(lo, hi)[y],
        by=[
            real.icc.defn(lo, hi),
            real.min.defn(c - lo, hi - c),
            real.min.defn(radius, margin),
            real.abs.defn(y - c),
        ],
    )
    l.specialize(estimate, y)
    l.specialize(increments, y, member)
    dy = y - c
    target, approximant = _increment(f, c, y), _increment(g, c, y)
    l.auto(
        by=[
            real.min.defn(radius, margin),
            real.abs_triangle(target, b * dy, approximant),
            real.abs_triangle(approximant, b * dy, a * dy),
            real.abs_mul(a - b, dy),
            real.abs_pos(dy),
        ]
    )


@Theorem(
    ForAll(
        [F, D, f, g, lo, hi, c, eps],
        _approximants(F, D, lo, hi),
        has_pointwise_lim_on(F, f, real.icc(lo, hi)),
        has_uniform_lim_on(D, g, real.icc(lo, hi)),
        lo < c,
        c < hi,
        eps > 0,
        _remainder_radius(f, g[c], c, eps),
    )
)
def _exists_limit_remainder_radius(l):
    F, D, f, g, lo, hi, c, eps = l.fixes()
    approximants, pointwise, uniform, *_ = l.intros()
    domain = real.icc(lo, hi)
    error = eps / 3
    positive = l.have(error / 2 > 0, by=[])
    cutoff, close = l.obtain(
        l.specialize(
            exists_uniform_lim_cutoff, D, g, domain, error / 2, uniform, positive
        )
    )
    index = If(cutoff < 0, IntVal(0), cutoff + 1)
    late = l.have(index > cutoff, by=[])
    nonnegative = l.have(index >= 0, by=[])
    near = l.specialize(close, index, late, keep=True)
    member_c = l.have(domain[c], by=[real.icc.defn(lo, hi)])
    l.specialize(near, c, member_c)
    _, derivatives = l.andE(l.specialize(approximants, index, nonnegative, keep=True))
    l.specialize(derivatives, c)
    l.have(
        ForAll(
            y,
            domain[y],
            real.abs(_increment(f, c, y) - _increment(F[index], c, y))
            <= error * real.abs(y - c),
        )
    )
    point = l.fix()
    member_y = l.intro()
    l.specialize(
        _abs_limit_increment_error_le,
        F,
        D,
        f,
        g,
        lo,
        hi,
        error,
        c,
        point,
        cutoff,
        index,
        approximants,
        pointwise,
        close,
        late,
        nonnegative,
        member_c,
        member_y,
    )
    l.assumption()
    l.auto(
        by=[
            _remainder_radius_of_approximation(
                f, F[index], D[index][c], g[c], c, eps, lo, hi
            )
        ]
    )


@Theorem(
    ForAll(
        [F, D, f, g, lo, hi],
        _approximants(F, D, lo, hi),
        has_pointwise_lim_on(F, f, real.icc(lo, hi)),
        has_uniform_lim_on(D, g, real.icc(lo, hi)),
        _derivatives(f, g, lo, hi),
    )
)
def differentiable_limit_theorem(l):
    """Abbott 6.3.1. The limit has derivative g at each interior point."""
    F, D, f, g, lo, hi = l.fixes()
    l.intros()
    c = l.fix()
    l.intros()
    l.rw(has_deriv_at_iff_remainder(f, g[c], c))
    eps = l.fix()
    l.intro()
    l.auto(by=[_exists_limit_remainder_radius(F, D, f, g, lo, hi, c, eps)])


@Theorem(
    ForAll(
        [f, g, df, dg, lo, hi, bound, p, q],
        cont_on(f, real.icc(lo, hi)),
        cont_on(g, real.icc(lo, hi)),
        _derivatives(f, df, lo, hi),
        _derivatives(g, dg, lo, hi),
        ForAll(x, lo < x, x < hi, real.abs(df[x] - dg[x]) <= bound),
        real.icc(lo, hi)[p],
        real.icc(lo, hi)[q],
        real.abs(f[q] - g[q]) <= real.abs(f[p] - g[p]) + bound * real.abs(q - p),
    )
)
def _abs_sub_le_of_abs_deriv_sub_le(l):
    """Control the difference of two functions from its value at one point."""
    f, g, df, dg, lo, hi, bound, p, q = l.fixes()
    l.intros()
    l.auto(
        by=[
            _abs_increment_sub_le(f, g, df, dg, lo, hi, bound, p, q),
            real.abs_triangle(f[q] - g[q], 0, f[p] - g[p]),
        ]
    )


@Theorem(
    ForAll(
        [F, D, lo, hi, c],
        _approximants(F, D, lo, hi),
        uniform_cauchy_on(D, real.icc(lo, hi)),
        real.icc(lo, hi)[c],
        rseq.is_cauchy(Lambda(n, F[n][c])),
        uniform_cauchy_on(F, real.icc(lo, hi)),
    )
)
def uniform_cauchy_on_of_derivatives_and_point(l):
    """A Cauchy anchor and uniformly Cauchy derivatives control the whole interval."""
    F, D, lo, hi, c = l.fixes()
    approximants, derivatives, _, anchor = l.intros()
    domain = real.icc(lo, hi)
    values = Lambda(n, F[n][c])
    l.unfold(uniform_cauchy_on)
    eps = l.fix()
    l.intro()
    width = hi - lo + 1
    slope = eps / (2 * width)
    l.have(width > 0, by=[real.icc.defn(lo, hi)])
    half_positive = l.have(eps / 2 > 0, by=[])
    slope_positive = l.have(slope > 0, by=[])

    anchor_cutoff, anchor_tail = l.obtain(
        l.specialize(exists_cauchy_cutoff, values, eps / 2, anchor, half_positive)
    )
    deriv_cutoff, deriv_tail = l.obtain(
        l.specialize(
            exists_uniform_cauchy_cutoff, D, domain, slope, derivatives, slope_positive
        )
    )
    cutoff = If(anchor_cutoff >= deriv_cutoff, anchor_cutoff, deriv_cutoff)
    l.exists(If(cutoff >= 0, cutoff, IntVal(0)))
    i, j = l.fixes()
    l.intros()
    l.specialize(approximants, i, l.have(i >= 0, by=[]), keep=True)
    l.specialize(approximants, j, l.have(j >= 0, by=[]))
    l.specialize(anchor_tail, i, j)
    near = l.specialize(
        deriv_tail,
        i,
        j,
        l.have(i > deriv_cutoff, by=[]),
        l.have(j > deriv_cutoff, by=[]),
    )

    # The mean-value estimate only needs the derivative bound in the interior.
    l.have(ForAll(x, lo < x, x < hi, real.abs(D[i][x] - D[j][x]) <= slope))
    with l:
        point = l.fix()
        l.intros()
        member = l.have(domain[point], by=[real.icc.defn(lo, hi)])
        l.specialize(near, point, member)
        l.auto()

    point = l.fix()
    l.intro()
    dist = real.abs(point - c)
    l.have(dist <= width, by=[real.icc.defn(lo, hi), real.abs.defn(point - c)])
    l.have(slope * dist <= eps / 2, by=[])
    l.auto(
        by=[
            _abs_sub_le_of_abs_deriv_sub_le(
                F[i], F[j], D[i], D[j], lo, hi, slope, c, point
            )
        ]
    )


@Theorem(
    ForAll(
        [F, D, g, lo, hi, c, a],
        _approximants(F, D, lo, hi),
        has_uniform_lim_on(D, g, real.icc(lo, hi)),
        real.icc(lo, hi)[c],
        rseq.has_lim(Lambda(n, F[n][c]), a),
        Exists(f, has_uniform_lim_on(F, f, real.icc(lo, hi))),
    )
)
def exists_uniform_lim_of_derivatives_and_point(l):
    """Abbott 6.3.2. Uniform derivative convergence and one point give a uniform limit."""
    F, D, g, lo, hi, c, value = l.fixes()
    l.intros()
    domain = real.icc(lo, hi)
    values = Lambda(n, F[n][c])
    l.auto(
        by=[
            is_cauchy_of_has_lim(values, value),
            uniform_cauchy_on_of_has_uniform_lim_on(D, g, domain),
            uniform_cauchy_on_of_derivatives_and_point(F, D, lo, hi, c),
            uniform_cauchy_on_iff_exists_has_uniform_lim_on(F, domain),
        ]
    )


@Theorem(
    ForAll(
        [F, D, g, lo, hi, c, a],
        _approximants(F, D, lo, hi),
        has_uniform_lim_on(D, g, real.icc(lo, hi)),
        real.icc(lo, hi)[c],
        rseq.has_lim(Lambda(n, F[n][c]), a),
        Exists(
            f,
            And(has_uniform_lim_on(F, f, real.icc(lo, hi)), _derivatives(f, g, lo, hi)),
        ),
    )
)
def differentiable_uniform_limit_theorem(l):
    """Abbott 6.3.3. The uniform limit has derivative g at each interior point."""
    F, D, g, lo, hi, c, value = l.fixes()
    approximants, derivatives, member, anchor = l.intros()
    domain = real.icc(lo, hi)
    exists_limit = exists_uniform_lim_of_derivatives_and_point(
        F, D, g, lo, hi, c, value
    )
    limit, uniform = l.obtain(
        l.specialize(exists_limit, approximants, derivatives, member, anchor)
    )
    l.exists(limit)
    pointwise = l.specialize(
        has_pointwise_lim_on_of_has_uniform_lim_on, F, limit, domain, uniform
    )
    differentiate = differentiable_limit_theorem(F, D, limit, g, lo, hi)
    l.specialize(differentiate, approximants, pointwise, derivatives)
    l.auto()
