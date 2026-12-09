"""The Weierstrass M-test for complex-valued functions (Bak & Newman §1.4)."""

from kdrag import Theorem, define
from kdrag.smt import Const, Exists, ForAll, Int, Lambda
import kdrag.theories.int as int_
import kdrag.theories.real as real
import kdrag.theories.real.rseq as rseq
from kdrag.contrib.analysis.series import uniform_cauchy_tail_of_summable_majorant
from kdrag.contrib.complex import cseq, cseries
from kdrag.contrib.complex.basic import (
    abs_im_le_norm,
    abs_re_le_norm,
    norm,
    norm_le_abs_re_add_abs_im,
    sub,
)
from kdrag.contrib.complex.cont import cont_on, cont_on_add, cont_on_const
from kdrag.contrib.complex.funseq import (
    F,
    f,
    n,
    has_uniform_lim_on,
    uniform_cauchy_on,
    exists_uniform_lim_of_uniform_cauchy,
    cont_on_of_has_uniform_lim_on,
)
from kdrag.contrib.complex.topology import A, dist, x, zero
from kdrag.theories.real.rseq import eventually

i = Int("i")
M = Const("M", rseq.RSeq)


partial_sums = define(
    "CFunSeq.partial_sums",
    [F],
    Lambda(n, Lambda(x, cseries.cumsum(Lambda(i, F[i][x]))[n])),
)
has_uniform_sum_on = define(
    "CFunSeq.has_uniform_sum_on",
    [F, f, A],
    has_uniform_lim_on(partial_sums(F), f, A),
)


@Theorem(
    ForAll(
        [F, f, A, x],
        has_uniform_sum_on(F, f, A),
        A[x],
        cseries.has_sum(Lambda(i, F[i][x]), f[x]),
    )
)
def has_sum_at_of_has_uniform_sum_on(l):
    F, f, A, x = l.fixes()
    l.unfold(has_uniform_sum_on).unfold(has_uniform_lim_on)
    uniform, member = l.intros()
    l.unfold(cseries.has_sum).unfold(cseq.has_lim)
    eps = l.fix()
    positive = l.intro()
    cutoff, close = l.obtain(l.specialize(uniform, eps, positive))
    l.unfold(eventually)
    l.exists(cutoff)
    n = l.fix()
    late = l.intro()
    l.specialize(close, n, late, x, member)
    l.auto(by=[partial_sums.defn(F), dist.defn(partial_sums(F)[n][x], f[x])])


@Theorem(
    ForAll(
        [F, M, A],
        rseq.is_summable(M),
        ForAll(x, A[x], ForAll(i, i >= 0, norm(F[i][x]) <= M[i])),
        Exists(f, has_uniform_sum_on(F, f, A)),
    )
)
def weierstrass_m_test(l):
    """Apply the shared real majorant cutoff to both coordinate series."""
    F, M, A = l.fixes()
    summable, dominates = l.intros()
    partial = partial_sums(F)
    l.have(uniform_cauchy_on(partial, A))
    with l:
        l.unfold(uniform_cauchy_on)
        eps = l.fix()
        l.intro()
        half = l.have(eps / 2 > 0, by=[])
        cutoff, small = l.obtain(
            l.specialize(
                uniform_cauchy_tail_of_summable_majorant, M, eps / 2, summable, half
            )
        )
        l.exists(cutoff)
        n, m = l.fixes()
        l.intros()
        x = l.fix()
        member = l.intro()
        termwise = l.specialize(dominates, x, member)
        terms = Lambda(i, F[i][x])
        for part, coord_bound in ((cseq.re, abs_re_le_norm), (cseq.im, abs_im_le_norm)):
            coordinates = part(terms)
            bound = l.have(
                ForAll(rseq.i, rseq.i >= 0, real.abs(coordinates[rseq.i]) <= M[rseq.i])
            )
            with l:
                j = l.fix()
                l.intro()
                l.specialize(termwise, j, keep=True)
                l.auto(by=[coord_bound(F[j][x])])
            l.specialize(small, coordinates, bound, m, n, keep=True)
        difference = partial[n][x] - partial[m][x]
        l.auto(
            by=[
                partial_sums.defn(F),
                cseries.cumsum.defn(terms),
                dist.defn(partial[n][x], partial[m][x]),
                sub.defn(partial[n][x], partial[m][x]),
                norm_le_abs_re_add_abs_im(difference),
            ],
        )
    l.unfold(has_uniform_sum_on)
    l.auto(by=[exists_uniform_lim_of_uniform_cauchy(partial, A)])


@Theorem(ForAll(F, partial_sums(F)[0] == Lambda(x, zero)))
def partial_sums_zero(l):
    F = l.fix()
    l.ext()
    x = l.fix()
    l.unfold(partial_sums)
    l.auto(by=[cseries.cumsum_zero(Lambda(i, F[i][x]))])


@Theorem(
    ForAll([F, n], partial_sums(F)[n + 1] == Lambda(x, partial_sums(F)[n][x] + F[n][x]))
)
def partial_sums_succ(l):
    F, n = l.fixes()
    l.ext()
    x = l.fix()
    l.unfold(partial_sums)
    l.auto(by=[cseries.cumsum_succ(Lambda(i, F[i][x]), n)])


@Theorem(
    ForAll(
        [F, A],
        ForAll(n, n >= 0, cont_on(F[n], A)),
        ForAll(n, n >= 0, cont_on(partial_sums(F)[n], A)),
    )
)
def cont_on_partial_sums(l):
    F, A = l.fixes()
    continuous = l.intro()
    n = l.fix()
    l.intro()
    l.induct(n, using=int_.induct_nat)
    l.rw(partial_sums_zero(F))
    l.auto(by=[cont_on_const(A, zero)])
    k = l.fix()
    l.intros()
    l.specialize(continuous, k)
    l.rw(partial_sums_succ(F, k))
    l.auto(by=[cont_on_add(partial_sums(F)[k], F[k], A)])


@Theorem(
    ForAll(
        [F, M, A],
        rseq.is_summable(M),
        ForAll(x, A[x], ForAll(i, i >= 0, norm(F[i][x]) <= M[i])),
        ForAll(n, n >= 0, cont_on(F[n], A)),
        Exists(f, has_uniform_sum_on(F, f, A), cont_on(f, A)),
    )
)
def continuous_uniform_sum_of_majorant(l):
    """Bak & Newman Theorem 1.9, including continuity of the uniform sum."""
    F, M, A = l.fixes()
    summable, dominates, continuous = l.intros()
    f, _ = l.obtain(l.specialize(weierstrass_m_test, F, M, A, summable, dominates))
    l.specialize(cont_on_partial_sums, F, A, continuous)
    l.exists(f)
    l.auto(
        by=[
            has_uniform_sum_on.defn(F, f, A),
            cont_on_of_has_uniform_lim_on(partial_sums(F), f, A),
        ]
    )
