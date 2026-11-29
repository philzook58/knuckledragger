"""Uniform convergence of series of real-valued functions."""

from kdrag import Theorem, define
from kdrag.smt import (
    And,
    Const,
    Eq,
    Exists,
    ForAll,
    If,
    Ints,
    IntVal,
    Lambda,
    RealVal,
    Reals,
)
import kdrag.theories.int as int_
import kdrag.theories.real as real
from kdrag.theories.real import rseq

from .cauchy import exists_cauchy_cutoff
from .cont import cont_on, cont_within_at
from .deriv import has_deriv_at, has_deriv_at_add, has_deriv_at_const
from .diff_limit import (
    _approximants,
    _derivatives,
    differentiable_uniform_limit_theorem,
)
from .finsum import abs_cumsum_sub_le
from .funseq import (
    A,
    F,
    f,
    cont_on_of_has_uniform_lim_on,
    has_pointwise_lim_on,
    has_uniform_lim_on,
    uniform_cauchy_on,
    uniform_cauchy_on_iff_exists_has_uniform_lim_on,
    x,
)
from .series import is_summable_iff_is_cauchy_cumsum

i, m, n = Ints("i m n")
M = Const("M", rseq.RSeq)
D = Const("D", F.sort())
g = Const("g", real.RFun)
p, lo, hi, c, value = Reals("p lo hi c value")
eps = real.eps


# The nth partial sum contains terms 0 through n - 1 for n >= 0.
partial_sums = define(
    "analysis.partial_sums",
    [F],
    Lambda(n, Lambda(x, rseq.cumsum(Lambda(i, F[i][x]))[n])),
)


# Abbott 6.4.1. Convergence of a function series is convergence of its partial sums.
has_pointwise_sum_on = define(
    "analysis.has_pointwise_sum_on",
    [F, f, A],
    has_pointwise_lim_on(partial_sums(F), f, A),
)

has_uniform_sum_on = define(
    "analysis.has_uniform_sum_on",
    [F, f, A],
    has_uniform_lim_on(partial_sums(F), f, A),
)


@Theorem(
    ForAll([F, x], Lambda(n, partial_sums(F)[n][x]) == rseq.cumsum(Lambda(i, F[i][x])))
)
def partial_sums_at(l):
    F, x = l.fixes()
    l.ext()
    l.fix()
    l.unfold(partial_sums)
    l.beta()
    l.auto()


@Theorem(ForAll(F, partial_sums(F)[0] == Lambda(x, RealVal(0))))
def partial_sum_zero(l):
    F = l.fix()
    l.ext()
    point = l.fix()
    l.unfold(partial_sums)
    l.beta()
    l.auto(by=[rseq.cumsum.defn(Lambda(i, F[i][point]))])


@Theorem(ForAll([F, n], partial_sums(F)[n + 1] == partial_sums(F)[n] + F[n]))
def partial_sum_succ(l):
    F, n = l.fixes()
    l.ext()
    point = l.fix()
    l.unfold(partial_sums)
    l.beta()
    l.auto(by=[rseq.cumsum_succ(Lambda(i, F[i][point]), n)])


@Theorem(ForAll([c, A], cont_on(Lambda(x, c), A)))
def cont_on_const(l):
    l.fixes()
    l.unfold(cont_on)
    l.fix()
    l.intro()
    l.unfold(cont_within_at)
    eps = l.fix()
    l.intro()
    l.exists(eps)
    l.beta()
    l.auto(by=[real.abs.defn(0)])


@Theorem(ForAll([f, g, A], cont_on(f, A), cont_on(g, A), cont_on(f + g, A)))
def cont_on_add(l):
    f, g, A = l.fixes()
    l.unfold(cont_on)
    continuous_f, continuous_g = l.intros()
    p = l.fix()
    member = l.intro()
    l.specialize(continuous_f, p, member)
    l.specialize(continuous_g, p, member)
    l.unfold(cont_within_at)
    eps = l.fix()
    l.intro()
    half = l.have(eps / 2 > 0, by=[])
    cutoff = cont_within_at.defn(f, A, p)
    l.rw(cutoff, at=cont_within_at(f, A, p))
    r1, near_f = l.obtain(l.specialize(cutoff.thm.arg(1), eps / 2, half))
    cutoff = cont_within_at.defn(g, A, p)
    l.rw(cutoff, at=cont_within_at(g, A, p))
    r2, near_g = l.obtain(l.specialize(cutoff.thm.arg(1), eps / 2, half))
    _, near_f = l.andE(near_f)
    _, near_g = l.andE(near_g)
    l.exists(real.min(r1, r2))
    l.split()
    l.auto(by=[real.min.defn(r1, r2)])
    q = l.fix()
    member, _ = l.intros()
    l.specialize(near_f, q, member)
    l.specialize(near_g, q, member)
    df, dg = f[p] - f[q], g[p] - g[q]
    l.auto(
        by=[
            real.min.defn(r1, r2),
            real.abs.defn(df),
            real.abs.defn(dg),
            real.abs.defn(df + dg),
        ]
    )


@Theorem(
    ForAll(
        [F, A, n],
        ForAll(i, i >= 0, cont_on(F[i], A)),
        n >= 0,
        cont_on(partial_sums(F)[n], A),
    )
)
def cont_on_partial_sum(l):
    F, A, n = l.fixes()
    continuous, _ = l.intros()
    l.induct(n, using=int_.induct_nat)
    l.auto(by=[partial_sum_zero(F), cont_on_const(0, A)])
    with l:
        k = l.fix()
        nonnegative, _ = l.intros()
        l.specialize(continuous, k, nonnegative)
        l.rw(partial_sum_succ(F, k))
        l.auto(by=[cont_on_add(partial_sums(F)[k], F[k], A)])


@Theorem(
    ForAll(
        [F, f, A],
        ForAll(n, n >= 0, cont_on(F[n], A)),
        has_uniform_sum_on(F, f, A),
        cont_on(f, A),
    )
)
def cont_on_of_has_uniform_sum_on(l):
    """Abbott 6.4.2. Term-by-term continuity of a uniformly convergent series."""
    F, f, A = l.fixes()
    l.unfold(has_uniform_sum_on)
    l.intros()
    l.have(ForAll(n, n >= 0, cont_on(partial_sums(F)[n], A)))
    k = l.fix()
    l.intro()
    l.auto(by=[cont_on_partial_sum(F, A, k)])
    l.auto(by=[cont_on_of_has_uniform_lim_on(partial_sums(F), f, A)])


@Theorem(
    ForAll(
        [F, D, p, n],
        ForAll(i, i >= 0, has_deriv_at(F[i], D[i][p], p)),
        n >= 0,
        has_deriv_at(partial_sums(F)[n], partial_sums(D)[n][p], p),
    )
)
def has_deriv_at_partial_sum(l):
    F, D, p, n = l.fixes()
    terms, _ = l.intros()
    l.induct(n, using=int_.induct_nat)
    with l:
        l.rw(partial_sum_zero(F))
        l.rw(partial_sum_zero(D))
        l.beta()
        l.auto(by=[has_deriv_at_const(0, p)])
    with l:
        k = l.fix()
        nonnegative, _ = l.intros()
        l.specialize(terms, k, nonnegative)
        l.rw(partial_sum_succ(F, k))
        l.rw(partial_sum_succ(D, k))
        l.auto(
            by=[
                has_deriv_at_add(
                    partial_sums(F)[k], F[k], p, partial_sums(D)[k][p], D[k][p]
                )
            ]
        )


@Theorem(
    ForAll(
        [F, D, g, lo, hi, c, value],
        _approximants(F, D, lo, hi),
        has_uniform_sum_on(D, g, real.icc(lo, hi)),
        real.icc(lo, hi)[c],
        rseq.has_sum(Lambda(i, F[i][c]), value),
        Exists(
            f,
            And(has_uniform_sum_on(F, f, real.icc(lo, hi)), _derivatives(f, g, lo, hi)),
        ),
    )
)
def differentiable_uniform_sum_theorem(l):
    """Abbott 6.4.3. Differentiate a function series term by term."""
    F, D, g, lo, hi, c, value = l.fixes()
    l.unfold(has_uniform_sum_on, rseq.has_sum)
    terms, *_ = l.intros()
    sums, deriv_sums = partial_sums(F), partial_sums(D)
    interval = real.icc(lo, hi)
    l.have(_approximants(sums, deriv_sums, lo, hi))
    with l:
        k = l.fix()
        l.intro()
        l.split()
        l.have(ForAll(i, i >= 0, cont_on(F[i], interval)), by=[])
        l.auto(by=[cont_on_partial_sum(F, interval, k)])
        p = l.fix()
        l.intros()
        l.have(ForAll(i, i >= 0, has_deriv_at(F[i], D[i][p], p)), by=[])
        l.auto(by=[has_deriv_at_partial_sum(F, D, p, k)])
    l.auto(
        by=[
            partial_sums_at(F, c),
            differentiable_uniform_limit_theorem(sums, deriv_sums, g, lo, hi, c, value),
        ]
    )


@Theorem(
    ForAll(
        [F, A],
        Eq(
            uniform_cauchy_on(partial_sums(F), A),
            Exists(f, has_uniform_sum_on(F, f, A)),
        ),
    )
)
def uniform_cauchy_iff_exists_has_uniform_sum_on(l):
    """Abbott 6.4.4. The uniform Cauchy criterion for a function series."""
    F, A = l.fixes()
    l.unfold(has_uniform_sum_on)
    l.auto(by=[uniform_cauchy_on_iff_exists_has_uniform_lim_on(partial_sums(F), A)])


@Theorem(
    ForAll(
        [F, M, x, m, n],
        m >= 0,
        m <= n,
        ForAll(i, i >= 0, real.abs(F[i][x]) <= M[i]),
        real.abs(partial_sums(F)[n][x] - partial_sums(F)[m][x])
        <= rseq.cumsum(M)[n] - rseq.cumsum(M)[m],
    )
)
def abs_partial_sum_sub_le(l):
    """Bounds on individual terms control the absolute value of a finite tail."""
    F, M, x, m, n = l.fixes()
    _, _, dominates = l.intros()
    terms = Lambda(i, F[i][x])
    length = l.have(n - m >= 0, by=[])
    within = l.have(ForAll(i, m <= i, i < m + (n - m), real.abs(terms[i]) <= M[i]))
    with l:
        j = l.fix()
        l.intros()
        l.specialize(dominates, j)
        l.beta()
        l.auto()
    l.specialize(abs_cumsum_sub_le, terms, M, m, n - m, length, within)
    l.unfold(partial_sums)
    l.beta()
    l.auto()


@Theorem(
    ForAll(
        [F, M, A],
        rseq.is_summable(M),
        ForAll(x, A[x], ForAll(i, i >= 0, real.abs(F[i][x]) <= M[i])),
        Exists(f, has_uniform_sum_on(F, f, A)),
    )
)
def weierstrass_m_test(l):
    """Abbott 6.4.5. Summable real majorants give a uniform sum."""
    F, M, A = l.fixes()
    _, dominates = l.intros()
    sums = rseq.cumsum(M)
    cauchy = l.have(rseq.is_cauchy(sums), by=[is_summable_iff_is_cauchy_cumsum(M)])
    l.rw(uniform_cauchy_iff_exists_has_uniform_sum_on(F, A), rev=True)
    l.unfold(uniform_cauchy_on)
    eps = l.fix()
    positive = l.intro()
    cutoff, small = l.obtain(
        l.specialize(exists_cauchy_cutoff, sums, eps, cauchy, positive)
    )
    l.exists(If(cutoff >= 0, cutoff, IntVal(0)))
    m, n = l.fixes()
    l.intros()
    x = l.fix()
    member = l.intro()
    l.specialize(dominates, x, member)
    l.specialize(small, m, n)
    l.cases(m <= n, n < m)
    with l.case(m <= n):
        l.auto(
            by=[
                abs_partial_sum_sub_le(F, M, x, m, n),
                real.abs_neg(sums[m] - sums[n]),
                real.abs.defn(sums[n] - sums[m]),
                real.abs_neg(partial_sums(F)[m][x] - partial_sums(F)[n][x]),
            ]
        )
    with l.case(n < m):
        l.auto(
            by=[abs_partial_sum_sub_le(F, M, x, n, m), real.abs.defn(sums[m] - sums[n])]
        )
